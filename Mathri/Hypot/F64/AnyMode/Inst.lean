/-
The binary64 `hypot` outside round-to-nearest, in the caller's mode: every `mathri_hypot_pN` with
FMA
first tries `anFn` (`Mathri.TryMode`), and `mathri_hypot_cr` first tries `anCRFn` (`Mathri.TryDir`).
-/
module

public import Mathri.Hypot.F64.AnyMode.Fn
public import Mathri.Hypot.Promise
public import Mathri.Hypot.F64.P1.Gen
public import Mathri.Hypot.F64.P45.Gen
public import Mathri.Hypot.F64.P49.Gen
public import Mathri.Hypot.F64.QuickInst
public import Mathri.Promise.Try
import Mathri.Hypot.F64.AnyMode.Spec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.Inst

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A program of `hypot` within `2^p` ulp, `p ≥ 0`, after trying `anFn` outside round-to-nearest. -/
theorem try_spec {f : Fn2D} {p : ℤ} (hp : 0 ≤ p) (hf : HypotSpec64 f.run p) (m : Mode) (hm : m.InC)
    :
    HypotSpec64 (fun x y => Kind.runTry .f64x2 f anFn m (x, y)) p := by
  have key : ∀ x y, Kind.runTry .f64x2 f anFn m (x, y) = f.run x y ∨
      (Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ Fin64 (Kind.runTry .f64x2 f anFn m (x, y)) ∧
        |val (Kind.runTry .f64x2 f anFn m (x, y)) - norm (val x) (val y)| ≤
          ulp (norm (val x) (val y))) := by
    intro x y
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anFn.runM m x y) = false
      then anFn.runM m x y else f.run x y) = f.run x y ∨ (_ ∧ _ ∧ _ ∧
        Fin64 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anFn.runM m x y) = false
          then anFn.runM m x y else f.run x y) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anFn.runM m x y) = false
          then anFn.runM m x y else f.run x y) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rw [anFn_runM] at hnan ⊢
    rcases anF_spec (hm.resolve_left hn) x y with c | c
    · rw [c] at hnan; cases hnan
    · exact .inr c
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have special : ∀ x y, ¬ (Fin64 x ∧ Fin64 y) → Kind.runTry .f64x2 f anFn m (x, y) = f.run x y :=
    fun x y h => (key x y).resolve_right fun c => h ⟨c.1, c.2.1⟩
  have inf_nf : ∀ x, IsInf64 x → ¬ Fin64 x := by
    rintro x (rfl | rfl) <;> unfold Fin64 <;> decide +kernel
  refine ⟨fun x y hx hy => ?_, fun x y hxy => ?_, fun x y hn hni => ?_, fun x y hx hy x0 y0 => ?_⟩
  · rcases key x y with h | ⟨-, -, -, fr, er⟩
    · simp only [h]; exact h1 x y hx hy
    · refine .inl ⟨fr, er.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans er
  · simp only
    rw [special x y (fun c => hxy.elim (fun i => inf_nf x i c.1) (fun i => inf_nf y i c.2))]
    exact h2 x y hxy
  · have nf : ∀ z : Binary64, ExecFloat.Binary.isNaN z = true → ¬ Fin64 z := fun z hz hf => by
      have e := Model.isNaN_eq_false_of_isFinite_eq_true (ExecFloat.Binary.toModel z) hf
      change (ExecFloat.Binary.toModel z).isNaN = true at hz
      rw [hz] at e
      cases e
    simp only
    rw [special x y (fun c => hn.elim (fun n => nf x n c.1) (fun n => nf y n c.2))]
    exact h3 x y hn hni
  · rcases key x y with h | ⟨-, -, N0, -⟩
    · simp only [h]; exact h4 x y hx hy x0 y0
    · rw [x0, y0] at N0
      simp [norm] at N0

/-- `c` after `anFn` outside round-to-nearest. -/
def alt (c : CertifiedHypot) (hp : 0 ≤ c.p) (thm : String) : TryMode :=
  ⟨hypot, fun g _ => fun
      | .cr => HypotSpec64CR (fun x y => g (x, y))
      | .p n => HypotSpec64 (fun x y => g (x, y)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofHypot c, anFn,
    fun m hm => try_spec hp c.sound m hm, thm⟩

def p0 : TryMode := alt QuickInst.p0V (by decide) "Mathri.Hypot.F64.AnyMode.Inst.p0"
def p0Scalar : TryMode := alt QuickInst.p0 (by decide) "Mathri.Hypot.F64.AnyMode.Inst.p0Scalar"
def p1 : TryMode := alt P1.Gen.certified (by decide) "Mathri.Hypot.F64.AnyMode.Inst.p1"
def p1Scalar : TryMode := alt QuickInst.p1 (by decide) "Mathri.Hypot.F64.AnyMode.Inst.p1Scalar"
def p45 : TryMode := alt P45.Gen.certified (by decide) "Mathri.Hypot.F64.AnyMode.Inst.p45"
def p49 : TryMode := alt P49.Gen.certified (by decide) "Mathri.Hypot.F64.AnyMode.Inst.p49"

/-- `mathri_hypot_cr` in the directed modes. -/
def altDir : TryDir where
  k := .f64x2
  func := "hypot"
  F := .mk fun d => norm d.1 d.2
  dom := fun _ => True
  alt := anCRFn
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (anCRFn.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (norm (val d.1) (val d.2)) (anCRFn.runM m d.1 d.2)
    rw [anCRFn_runM]
    rcases anCR_spec hm d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩
  theorem_ := "Mathri.Hypot.F64.AnyMode.Inst.altDir"

end Mathri.Hypot.F64.AnyMode.Inst
