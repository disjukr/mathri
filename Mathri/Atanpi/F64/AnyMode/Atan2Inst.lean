/-
The binary64 `atan2pi` outside round-to-nearest, in the caller's mode: every `mathri_atan2pi_pN`
with FMA first tries `a2Fn` (`Mathri.TryMode`), and `mathri_atan2pi_cr` first tries `a2CRFn`
(`Mathri.TryDir`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2Fn
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.P0.Atan2Row
public import Mathri.Atanpi.F64.P4.Atan2Row
public import Mathri.Atanpi.F64.P6.Atan2Row
public import Mathri.Atanpi.F64.P13.Atan2Gen
public import Mathri.Promise.Try
import Mathri.Atanpi.F64.AnyMode.Atan2Spec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.Atan2Inst

open Mathri.IR Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- A program of `atan2pi` within `2^p` ulp, `p ≥ 0`, after trying `a2Fn` outside
round-to-nearest. -/
theorem try_spec {f : Fn2D} {p : ℤ} (hp : 0 ≤ p) (hf : Atan2piSpec64 f.run p) (m : Mode)
    (hm : m.InC) : Atan2piSpec64 (fun y x => Kind.runTry .f64x2 f a2Fn m (y, x)) p := by
  have key : ∀ y x, Kind.runTry .f64x2 f a2Fn m (y, x) = f.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (Kind.runTry .f64x2 f a2Fn m (y, x)) ∧
        |val (Kind.runTry .f64x2 f a2Fn m (y, x)) - atan2piR (val y) (val x)| ≤
          ulp (atan2piR (val y) (val x))) := by
    intro y x
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (a2Fn.runM m y x) = false
      then a2Fn.runM m y x else f.run y x) = f.run y x ∨ (_ ∧ _ ∧ _ ∧ _ ∧
        Fin64 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (a2Fn.runM m y x) = false
          then a2Fn.runM m y x else f.run y x) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (a2Fn.runM m y x) = false
          then a2Fn.runM m y x else f.run y x) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rw [a2Fn_runM] at hnan ⊢
    rcases a2F_spec (hm.resolve_left hn) y x with c | c
    · rw [c] at hnan; cases hnan
    · exact .inr c
  obtain ⟨h1, e1, e2, e3, e4, e5⟩ := hf
  have special : ∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) →
      Kind.runTry .f64x2 f a2Fn m (y, x) = f.run y x :=
    fun y x h => (key y x).resolve_right fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  refine ⟨fun y x hy hx y0 x0 => ?_, fun y x h => ?_, fun y x hy y0 hx => ?_,
    fun y x hy y0 hx x0 => ?_, fun y x hy y0 hx => ?_, fun y x hy hx => ?_⟩
  · rcases key y x with h | ⟨-, -, -, -, fr, er⟩
    · simp only [h]; exact h1 y x hy hx y0 x0
    · refine ⟨fr, er.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans er
  · simp only
    rw [special y x (fun c => h.elim (fun n => sp64_nan_not_fin n c.1)
      (fun n => sp64_nan_not_fin n c.2.1))]
    exact e1 y x h
  · simp only
    rw [special y x (fun c => c.2.2.1 y0)]
    exact e2 y x hy y0 hx
  · simp only
    rw [special y x (fun c => c.2.2.2 x0)]
    exact e3 y x hy y0 hx x0
  · simp only
    rw [special y x (fun c => nf x hx.1 c.2.1)]
    exact e4 y x hy y0 hx
  · simp only
    rw [special y x (fun c => nf y hy.1 c.1)]
    exact e5 y x hy hx

/-- `c` after `a2Fn` outside round-to-nearest. -/
def alt (c : CertifiedAtan2pi) (hp : 0 ≤ c.p) (thm : String) : TryMode :=
  ⟨atan2pi, fun g _ => fun
      | .cr => Atan2piSpec64CR (fun y x => g (y, x))
      | .p n => Atan2piSpec64 (fun y x => g (y, x)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtan2pi c, a2Fn,
    fun m hm => try_spec hp c.sound m hm, thm⟩

def p0 : TryMode := alt F64.P0.Atan2Row.p0 (by decide) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p0"
def p4 : TryMode :=
  alt F64.P4.Atan2Row.atan2pi_p4 (by decide) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p4"
def p6 : TryMode :=
  alt F64.P6.Atan2Row.atan2pi_p6 (by decide) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p6"
def p13 : TryMode :=
  alt F64.P13.Atan2Gen.p13 (by decide) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p13"

/-- `mathri_atan2pi_cr` in the directed modes. -/
def altDir : TryDir where
  k := .f64x2
  func := "atan2pi"
  F := .mk fun d => atan2piR d.1 d.2
  dom := fun _ => True
  alt := a2CRFn
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (a2CRFn.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (atan2piR (val d.1) (val d.2)) (a2CRFn.runM m d.1 d.2)
    rw [a2CRFn_runM]
    rcases a2CR_spec hm d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩
  theorem_ := "Mathri.Atanpi.F64.AnyMode.Atan2Inst.altDir"

end Mathri.Atanpi.F64.AnyMode.Atan2Inst
