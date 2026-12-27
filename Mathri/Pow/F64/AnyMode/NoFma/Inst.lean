/-
`Mathri.Pow.F64.AnyMode.Inst` without FMA: what every FMA-free `_pN` of `pow`, `powr` and `pown`
tries outside round-to-nearest, and what the `_cr` try first (`powDir`, `powrDir`, `pownDir`).
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.Spec
public import Mathri.Pow.F64.AnyMode.NoFma.Pown

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.AnyMode.Inst

/-- `mathri_pow_cr` in the directed modes. -/
def powDir : TryDir where
  k := .f64x2
  func := "pow"
  F := .mk fun d => powR d.1 d.2
  dom := fun d => d.1 ≠ 0 ∧ (0 < d.1 ∨ IsInt d.2)
  alt := NoFma.powCr
  anyMode := fun m _ d => by
    obtain ⟨x, y⟩ := d
    rw [Erased.out_mk]
    rcases cr_dir true "mathri_pow_cr_nofma_any" m x y with h | ⟨fx, fy, x0, x1, -, h⟩
    · exact .inl h
    · exact .inr ⟨⟨fx, fy⟩, ⟨x0, x1⟩, h⟩
  theorem_ := "Mathri.Pow.F64.AnyMode.NoFma.Inst.powDir"

/-- `mathri_powr_cr` in the directed modes. -/
def powrDir : TryDir where
  k := .f64x2
  func := "powr"
  F := .mk fun d => powR d.1 d.2
  dom := fun d => 0 < d.1
  alt := NoFma.powrCr
  anyMode := fun m _ d => by
    obtain ⟨x, y⟩ := d
    rw [Erased.out_mk]
    rcases cr_dir false "mathri_powr_cr_nofma_any" m x y with h | ⟨fx, fy, -, -, x0, h⟩
    · exact .inl h
    · exact .inr ⟨⟨fx, fy⟩, x0 rfl, h⟩
  theorem_ := "Mathri.Pow.F64.AnyMode.NoFma.Inst.powrDir"

/-- `mathri_pown_cr` in the directed modes. -/
def pownDir : TryDir where
  k := .f64n
  func := "pown"
  F := .mk fun d => d.1 ^ d.2
  dom := fun d => d.1 ≠ 0
  alt := NoFma.nfCr
  anyMode := fun m _ d => by
    obtain ⟨x, n⟩ := d
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (NoFma.nfCr.runM m x n) = true ∨ (Fin64 x ∧
      val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) (NoFma.nfCr.runM m x n))
    unfold NoFma.nfCr
    refine onN_dir (P := fun r => Fin64 x ∧ val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) r)
      (onN_dir (P := fun r => Fin64 x ∧ val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) r)
        (nf_dir m x n _) fun h r g => ?_) fun h r g => ?_
    · obtain ⟨fx, x0⟩ := xNorm_spec g
      refine ⟨fx, x0, ?_⟩
      rw [h, show (0#64).toInt = 0 from rfl, zpow_zero]
      exact isRound_one m
    · obtain ⟨fx, x0⟩ := xNorm_spec g
      refine ⟨fx, x0, ?_⟩
      rw [h, show (1#64).toInt = 1 from rfl, zpow_one]
      exact isRound_self m fx x0
  theorem_ := "Mathri.Pow.F64.AnyMode.NoFma.Inst.pownDir"

/-- `c` after `NoFma.powFix` outside round-to-nearest. -/
def tryPow (c : CertifiedPow) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := pow
  onRun f g a := match a with
    | .cr => PowSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PowSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPow c
  alt := NoFma.powFix
  anyMode m hm := try_spec c NoFma.powFix m hm fun x y hm' h =>
    (wide_alt true "mathri_pow_nofma_any" hp hm' x y h).1
  theorem_ := thm

def pow_p0 : TryMode := tryPow Mathri.Pow.F64.SelP0Inst.NoFma.pow_p0 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.pow_p0"

def pow_p12 : TryMode := tryPow Mathri.Pow.F64.SelInst.NoFma.pow_p12 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.pow_p12"

def pow_p25 : TryMode := tryPow Mathri.Pow.F64.SelInst.NoFma.pow_p25 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.pow_p25"

/-- `c` after `NoFma.powrFix` outside round-to-nearest. -/
def tryPowr (c : CertifiedPowr) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := powr
  onRun f g a := match a with
    | .cr => PowrSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PowrSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowr c
  alt := NoFma.powrFix
  anyMode m hm := powr_try_spec c NoFma.powrFix m hm fun x y hm' h =>
    have a := wide_alt false "mathri_powr_nofma_any" hp hm' x y h
    ⟨a.1, a.2 rfl⟩
  theorem_ := thm

def powr_p0 : TryMode := tryPowr Mathri.Pow.F64.SelP0Inst.NoFma.powr_p0 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.powr_p0"

def powr_p12 : TryMode := tryPowr Mathri.Pow.F64.SelInst.NoFma.powr_p12 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.powr_p12"

def powr_p25 : TryMode := tryPowr Mathri.Pow.F64.SelInst.NoFma.powr_p25 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.powr_p25"

/-- The faithful program of `pown`, and `x^0 = 1`. -/
def pownFix : Fn2ND := NoFma.nfFix

/-- The ends of `pown`, of a function that differs only on finite `x ≠ 0` with `n ≠ 0`. -/
private theorem ends_patch {f f' : Binary64 → BitVec 64 → Binary64} (h : PownEnds64 f)
    (H : ∀ x n, f' x n = f x n ∨ (Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64)) : PownEnds64 f' := by
  have off : ∀ x n, (Fin64 x → val x ≠ 0 → n ≠ 0#64 → False) → f' x n = f x n :=
    fun x n g => (H x n).resolve_right fun ⟨a, b, c⟩ => g a b c
  unfold PownEnds64 at h ⊢
  dsimp only [PownEnds, PZero, PInf] at h ⊢
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨fun x => ?_, fun x n ha hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · rw [show f' x 0 = f x 0 from off x 0 fun _ _ h0 => h0 rfl]; exact g1 x
  · rw [off _ _ fun fx _ _ => absurd ((Mathri.Pow.F64.Fs.nan_fin64 x ha).symm.trans fx) (by simp)]
    exact g2 x n ha hn0
  · rw [off _ _ fun _ x0 _ => x0 hx.2]; exact g3 x n hx hn0
  · rw [off _ _ fun fx _ _ => absurd (hx.1.symm.trans fx) (by simp)]; exact g4 x n hx hn0

/-- **What `mathri_pown_pN` keeps** when it tries `pownFix` outside round-to-nearest. -/
theorem pown_nf_spec (c : CertifiedPown) (hp : 0 ≤ c.p) (m : Mode) (hm : m.InC) :
    PownSpec64F (fun x n => Kind.runTry .f64n c.fn pownFix m (x, n)) c.fn.fails c.p := by
  set prog : Fn2ND := ⟨"mathri_pown_nofma_any", NoFma.nfIR false⟩ with hprog
  have cases0 : ∀ x n, Kind.runTry .f64n c.fn prog m (x, n) = c.fn.run x n ∨
      (Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
        Close64 (Kind.runTry .f64n c.fn prog m (x, n)) (val x ^ n.toInt) c.p) := by
    intro x n
    unfold Kind.runTry
    split_ifs with h
    · right
      have hm' : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h0 | h0
        · exact absurd h0 h.1
        · exact h0
      exact nf_alt hp hm' x n _ h.2
    · exact .inl rfl
  have cases : ∀ x n, Kind.runTry .f64n c.fn pownFix m (x, n) = c.fn.run x n ∨
      (Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
        Close64 (Kind.runTry .f64n c.fn pownFix m (x, n)) (val x ^ n.toInt) c.p) := by
    intro x n
    have hs := onN_try (k := 0#64) (g := xNorm) (e := oneE) (f := prog) (m := m) (x := x) (n := n)
      (c := c.fn) fun h r _ => by rw [h]; exact (c.sound.2.1 x).symm
    change Kind.runTry .f64n c.fn pownFix m (x, n) = _ ∨ Kind.runTry .f64n c.fn pownFix m (x, n) = _ at hs
    rcases hs with h | h
    · exact .inl h
    · rw [h]; exact cases0 x n
  refine ⟨fun x n fx x0 _ => ?_, ?_, fun x n _ => c.noFail x n⟩
  · beta_reduce
    rcases cases x n with e | ⟨-, -, -, e⟩
    · rw [e]; exact c.sound.1 x n fx x0
    · exact e
  · exact ends_patch c.sound.2 fun x n => (cases x n).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- `c` after `NoFma.pownFix` outside round-to-nearest. -/
def tryPown (c : CertifiedPown) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := pown
  onRun f g a := match a with
    | .cr => PownSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => PownSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPown c
  alt := pownFix
  anyMode m hm := pown_nf_spec c hp m hm
  theorem_ := thm

def pown_p0 : TryMode := tryPown Mathri.Pow.F64.SelP0Inst.NoFma.pown_p0 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.pown_p0"

def pown_p12 : TryMode := tryPown Mathri.Pow.F64.SelInst.NoFma.pown_p12 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.pown_p12"

def pown_p25 : TryMode := tryPown Mathri.Pow.F64.SelInst.NoFma.pown_p25 (by decide)
  "Mathri.Pow.F64.AnyMode.NoFma.Inst.pown_p25"

end Mathri.Pow.F64.AnyMode.NoFma.Inst
