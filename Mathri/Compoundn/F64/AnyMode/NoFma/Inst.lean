/-
`Mathri.Compoundn.F64.AnyMode.Inst` without FMA: what every FMA-free `_pN` of `compoundn` tries outside
round-to-nearest, and what `_cr` tries first (`compoundnDir`).
-/
module

public import Mathri.Compoundn.F64.AnyMode.Inst
public import Mathri.Compoundn.F64.NoFma
public import Mathri.Compoundn.F64.AnyMode.NoFma.Wide
import Mathri.Compoundn.Patch
import Mathri.Pow.F64.CR.FastFns

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Compoundn.F64.AnyMode.Inst

/-- The rounded program, and `(1 + x)^0 = 1`, `(1 + x)^1` by one sum. -/
def compoundnCr : Fn2ND :=
  compoundnCrOf ⟨"mathri_compoundn_cr_nofma_any", Mathri.Compoundn.F64.AnyMode.NoFma.nfIR true⟩

/-- `mathri_compoundn_cr` in the directed modes. -/
def compoundnDir : TryDir where
  k := .f64n
  func := "compoundn"
  F := .mk fun d => (1 + d.1) ^ d.2
  dom := fun d => -1 < d.1 ∧ d.1 ≠ 0
  alt := compoundnCr
  anyMode := fun m _ d => by
    obtain ⟨x, n⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (compoundnCr.runM m x n) = true ∨
      (Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧ IsRound m ((1 + val x) ^ n.toInt) (compoundnCr.runM m x n))
    have dom : ∀ {r}, Mathri.Compoundn.F64.AnyMode.Inst.cnX.evalM m (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
        (.cons r (.cons n (.cons x .nil))) = true → -1 < val x ∧ val x ≠ 0 := fun g => by
      obtain ⟨-, x1, x2, -⟩ := cnX_spec g
      refine ⟨by linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity], fun h => ?_⟩
      rw [h, abs_zero] at x2; norm_num at x2
    unfold compoundnCr compoundnCrOf
    refine onN_dir (P := fun r => Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧ IsRound m ((1 + val x) ^ n.toInt) r)
      (onN_dir (P := fun r => Fin64 x ∧ (-1 < val x ∧ val x ≠ 0) ∧ IsRound m ((1 + val x) ^ n.toInt) r)
        (Mathri.Compoundn.F64.AnyMode.NoFma.nf_dir m x n _) fun h r g => ?_) fun h r g => ?_
    · refine ⟨(cnX_spec g).1, dom g, ?_⟩
      rw [h, show (0#64).toInt = 0 from rfl, zpow_zero]
      exact isRound_one m
    · obtain ⟨fx, x1, -, x3⟩ := cnX_spec g
      refine ⟨fx, dom g, ?_⟩
      rw [h, show (1#64).toInt = 1 from rfl, zpow_one]
      exact isRound_succ m fx x1 x3
  theorem_ := "Mathri.Compoundn.F64.AnyMode.NoFma.Inst.compoundnDir"

/-- The faithful program, and `(1 + x)^0 = 1`. -/
def compoundnFix : Fn2ND :=
  onN 0#64 Mathri.Compoundn.F64.AnyMode.Inst.cnX oneE ⟨"mathri_compoundn_nofma_any", Mathri.Compoundn.F64.AnyMode.NoFma.nfIR false⟩

/-- **What `mathri_compoundn_pN` keeps** when it tries `compoundnFix` outside round-to-nearest. -/
theorem nf_spec (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    CompoundnSpec64 (fun x n => Kind.runTry .f64n c.fn compoundnFix m (x, n)) c.p := by
  set prog : Fn2ND := ⟨"mathri_compoundn_nofma_any", Mathri.Compoundn.F64.AnyMode.NoFma.nfIR false⟩ with hprog
  have cases0 : ∀ x n, Kind.runTry .f64n c.fn prog m (x, n) = c.fn.run x n ∨
      (Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
        Close64 (Kind.runTry .f64n c.fn prog m (x, n)) ((1 + val x) ^ n.toInt) c.p) := by
    intro x n
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      exact Mathri.Compoundn.F64.AnyMode.NoFma.nf_alt hp hm' x n _ h.2
    · exact .inl rfl
  have cases : ∀ x n, Kind.runTry .f64n c.fn compoundnFix m (x, n) = c.fn.run x n ∨
      (Fin64 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
        Close64 (Kind.runTry .f64n c.fn compoundnFix m (x, n)) ((1 + val x) ^ n.toInt) c.p) := by
    intro x n
    have hs := onN_try (k := 0#64) (g := Mathri.Compoundn.F64.AnyMode.Inst.cnX) (e := oneE) (f := prog) (m := m) (x := x) (n := n)
      (c := c.fn) fun h r g => by
        obtain ⟨fx, x1, -⟩ := cnX_spec g
        rw [h]
        refine (c.sound.2.1 x ?_).symm
        rintro (⟨-, a⟩ | ⟨⟨a, -⟩, -⟩)
        · linarith only [a, x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
        · rw [show ExecFloat.Binary.isFinite x = true from fx] at a; cases a
    change Kind.runTry .f64n c.fn compoundnFix m (x, n) = _ ∨
      Kind.runTry .f64n c.fn compoundnFix m (x, n) = _ at hs
    rcases hs with h | h
    · exact .inl h
    · rw [h]; exact cases0 x n
  refine ⟨fun x n hd => ?_, ?_⟩
  · beta_reduce
    rcases cases x n with e | ⟨-, -, -, -, e⟩
    · rw [e]; exact c.sound.1 x n hd
    · exact e
  · exact CompoundnEnds.patch c.sound.2 Mathri.Pow.F64.Fs.nan_fin64 fun x n => (cases x n).imp_right
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `c` after `NoFma.compoundnFix` outside round-to-nearest. -/
def tryCompoundn (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := compoundn
  onRun f g a := match a with
    | .cr => CompoundnSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => CompoundnSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCompoundn c
  alt := compoundnFix
  anyMode m hm := by
    have h := nf_spec c hp m hm
    exact ⟨fun x n hd _ => h.1 x n hd, h.2, fun x n _ => c.noFail x n⟩
  theorem_ := thm

def compoundn_p0 : TryMode := tryCompoundn Mathri.Compoundn.F64.NoFma.compoundn_p0 (by decide)
  "Mathri.Compoundn.F64.AnyMode.NoFma.Inst.compoundn_p0"

def compoundn_p12 : TryMode := tryCompoundn Mathri.Compoundn.F64.NoFma.compoundn_p12 (by decide)
  "Mathri.Compoundn.F64.AnyMode.NoFma.Inst.compoundn_p12"

def compoundn_p25 : TryMode := tryCompoundn Mathri.Compoundn.F64.NoFma.compoundn_p25 (by decide)
  "Mathri.Compoundn.F64.AnyMode.NoFma.Inst.compoundn_p25"

end Mathri.Compoundn.F64.AnyMode.NoFma.Inst
