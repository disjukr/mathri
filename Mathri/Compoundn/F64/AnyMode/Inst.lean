/-
The certified programs of every rounding mode of the binary64 `compoundn`: `fix_spec`, what every
`mathri_compoundn_pN` keeps with the faithful program tried first, and `compoundnDir`, what
`mathri_compoundn_cr` tries first.
-/
module

public import Mathri.Compoundn.Promise
public import Mathri.Compoundn.F64.FsInst
public import Mathri.Compoundn.F64.P12.LiteInst
public import Mathri.Compoundn.F64.P25.Inst
public import Mathri.Promise.Try
public import Mathri.Compoundn.F64.AnyMode.Fn
public import Mathri.Pow.F64.AnyMode.Inst
public import Mathri.Compoundn.Spec
import Mathri.Compoundn.Patch
import Mathri.Pow.F64.CR.FastFns
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Compoundn.F64.AnyMode.Inst

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Compoundn.F64 (cnG_dom)

set_option exponentiation.threshold 2000

def compoundnFix : Fn2ND := compoundnFixFn T0 E256 "mathri_compoundn_any"
def compoundnCr : Fn2ND := compoundnCrFn T0 E256 "mathri_compoundn_cr_any"

private theorem nan_isNaN : ExecFloat.Binary.isNaN nanD = true := by decide +kernel
private theorem nan_isNaN' :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
      true := by
  decide +kernel

/-- The kernel of `compoundn`. -/
private theorem cn_ker (md : Mode) {x : Binary64} {n : BitVec 64} (h : cnDom x n = true)
    (hr : kRange (kTh md (cvt64M md n) (rC md T0 x) (s0M md T0 (xM md x)))
      (kTl md (cvt64M md n) (rC md T0 x) (s0M md T0 (xM md x)) (llC md T0 x))) :
    ∃ X : ℝ, (2 : ℝ) ^ X = (1 + val x) ^ n.toInt ∧
      KerOK X (kH E256 md (cvt64M md n) (rC md T0 x) (s0M md T0 (xM md x)) (llC md T0 x))
        (kL E256 md (cvt64M md n) (rC md T0 x) (s0M md T0 (xM md x)) (llC md T0 x))
        (kTl md (cvt64M md n) (rC md T0 x) (s0M md T0 (xM md x)) (llC md T0 x)) := by
  obtain ⟨-, xm, -, -, fy, vy, y1, y2, H⟩ := compoundn_red md h
  have p : 0 < 1 + val x := by linarith only [xm]
  have eX : (2 : ℝ) ^ (val (cvt64M md n) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
    rw [vy, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) p,
      Real.rpow_intCast]
  refine ⟨_, eX, ker_spec md H fy y1 y2 ?_ hr⟩
  rw [sub_self, abs_zero]; positivity

private theorem fix_of {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    {n : BitVec 64} (h : ExecFloat.Binary.isNaN (compoundnFix.runM m x n) = false) :
    cnDom x n = true ∧ Fin64 (compoundnFix.runM m x n) ∧
      |val (compoundnFix.runM m x n) - (1 + val x) ^ n.toInt| ≤ ulp ((1 + val x) ^ n.toInt) := by
  unfold compoundnFix at *
  rw [compoundnFixFn_runM] at h ⊢
  by_cases hd : cnDom x n = true
  swap
  · rw [ite_eq_right hd, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hd] at h ⊢
  unfold kRun at h ⊢
  by_cases hr : kRange (kTh m (cvt64M m n) (rC m T0 x) (s0M m T0 (xM m x)))
    (kTl m (cvt64M m n) (rC m T0 x) (s0M m T0 (xM m x)) (llC m T0 x))
  swap
  · rw [ite_eq_right hr, nan_isNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hr]
  obtain ⟨X, eX, K⟩ := cn_ker m hd hr
  exact ⟨hd, fix_of_ker hm K eX⟩

/-- Within an ulp is within `2^p` ulp for `p ≥ 0`. -/
private theorem close_of_ulp {z : Binary64} {v : ℝ} {p : ℤ} (hp : 0 ≤ p) (f : Fin64 z)
    (e : |val z - v| ≤ ulp v) : Close64 z v p := by
  have hu : 0 ≤ ulp v := by
    obtain ⟨k, -, hk, -⟩ := ulp_spec v
    exact hk ▸ (zpow_pos (by norm_num) k).le
  exact .inl ⟨f, e.trans (le_mul_of_one_le_left hu (one_le_zpow₀ (by norm_num) hp))⟩

/-- **What `mathri_compoundn_pN` keeps** when it tries `compoundnFix` outside round-to-nearest. -/
theorem fix_spec (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    CompoundnSpec64 (fun x n => Kind.runTry .f64n c.fn compoundnFix m (x, n)) c.p := by
  have cases : ∀ x n, Kind.runTry .f64n c.fn compoundnFix m (x, n) = c.fn.run x n ∨
      (cnDom x n = true ∧ Fin64 (Kind.runTry .f64n c.fn compoundnFix m (x, n)) ∧
        |val (Kind.runTry .f64n c.fn compoundnFix m (x, n)) - (1 + val x) ^ n.toInt| ≤
          ulp ((1 + val x) ^ n.toInt)) := by
    intro x n
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      exact fix_of hm' h.2
    · exact .inl rfl
  refine ⟨fun x n hd => ?_, ?_⟩
  · beta_reduce
    rcases cases x n with e | ⟨-, f, e⟩
    · rw [e]; exact c.sound.1 x n hd
    · exact close_of_ulp hp f e
  · refine CompoundnEnds.patch c.sound.2 Mathri.Pow.F64.Fs.nan_fin64 fun x n => (cases x
      n).imp_right fun h => ?_
    have hg : Mathri.Compoundn.F64.cnG.evalP Mathri.Pow.F64.Fs.P0 (.cons n (.cons x .nil)) =
      true := h.1
    obtain ⟨fx, x1, x2, -, hn0, -⟩ := cnG_dom hg
    refine ⟨fx, ?_, fun h => ?_, hn0⟩
    · linarith only [x1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
    · rw [h, abs_zero] at x2; norm_num at x2

/-- `mathri_compoundn_cr` in the directed modes. -/
def compoundnDir : TryDir where
  k := .f64n
  func := "compoundn"
  F := .mk fun d => (1 + d.1) ^ d.2
  dom := fun d => -1 < d.1 ∧ d.1 ≠ 0 ∧ d.2 ≠ 0
  alt := compoundnCr
  anyMode := fun m _ d => by
    obtain ⟨x, n⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (compoundnCr.runM m x n) = true ∨ (Fin64 x ∧
      (-1 < val x ∧ val x ≠ 0 ∧ n.toInt ≠ 0) ∧
        IsRound m ((1 + val x) ^ n.toInt) (compoundnCr.runM m x n))
    unfold compoundnCr
    rw [compoundnCrFn_runM]
    by_cases hd : cnDom x n = true
    swap
    · rw [ite_eq_right hd]; exact .inl nan_isNaN
    rw [ite_eq_left hd]
    unfold kRun
    by_cases hr : kRange (kTh m (cvt64M m n) (rC m T0 x) (s0M m T0 (xM m x)))
      (kTl m (cvt64M m n) (rC m T0 x) (s0M m T0 (xM m x)) (llC m T0 x))
    swap
    · rw [ite_eq_right hr]; exact .inl nan_isNaN
    rw [ite_eq_left hr]
    obtain ⟨fx, xm, x0, hn0, -⟩ := compoundn_red m hd
    obtain ⟨X, eX, K⟩ := cn_ker m hd hr
    rcases cr_of_ker m K eX with e | e
    · left; rw [e]; exact nan_isNaN'
    · refine .inr ⟨fx, ⟨xm, x0, fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))⟩, e⟩
  theorem_ := "Mathri.Compoundn.F64.AnyMode.Inst.compoundnDir"

/-! ## The `_pN` -/

/-- `c` after `compoundnFix` outside round-to-nearest. -/
def tryCompoundn (c : CertifiedCompoundn) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := compoundn
  onRun f g a := match a with
    | .cr => CompoundnSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => CompoundnSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCompoundn c
  alt := compoundnFix
  anyMode m hm := by
    have h := fix_spec c hp m hm
    exact ⟨fun x n hd _ => h.1 x n hd, h.2, fun x n _ => c.noFail x n⟩
  theorem_ := thm

def compoundn_p0 : TryMode := tryCompoundn Mathri.Compoundn.F64.FsInst.compoundn_p0 (by decide)
  "Mathri.Compoundn.F64.AnyMode.Inst.compoundn_p0"

def compoundn_p12 : TryMode := tryCompoundn Mathri.Compoundn.F64.P12.LiteInst.compoundn_p12 (by decide)
  "Mathri.Compoundn.F64.AnyMode.Inst.compoundn_p12"

def compoundn_p25 : TryMode := tryCompoundn Mathri.Compoundn.F64.P25.Inst.compoundn_p25 (by decide)
  "Mathri.Compoundn.F64.AnyMode.Inst.compoundn_p25"

end Mathri.Compoundn.F64.AnyMode.Inst
