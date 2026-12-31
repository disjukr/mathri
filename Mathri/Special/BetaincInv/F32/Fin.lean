/-
The step and the result of the fast path (`fin_ok`): the root within an ulp, of the variable of `Z` or of `W`.
-/
module

public import Mathri.Special.BetaincInv.F32.HotF
import Mathri.Special.BetaincInv.F32.Pt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32
open St

/-- `y` is within an ulp of the `X` with `I_X(a, b) = p`. -/
def Sol (a b p : ℝ) (y : Binary32) : Prop := ∃ X, Root a b p X ∧ Ulp1 y X

/-- The same for `1 - X` (`s`), a root for `b`, `a`, `1 - p`. -/
def SolS (s : Bool) (a b p : ℝ) (y : Binary32) : Prop := if s then Sol b a (1 - p) y else Sol a b p y

theorem solS_xor (r s : Bool) {a b p : ℝ} {y : Binary32} :
    SolS (xor r s) (if r then b else a) (if r then a else b) (if r then 1 - p else p) y ↔ SolS s a b p y := by
  cases r <;> cases s <;> simp [SolS]

theorem Both.solS {a b p : ℝ} {y y' : Binary32} (ha : 0 < a) (hb : 0 < b) (h : Both a b p y y') (s : Bool) : SolS s a b p (if s then y' else y) := by
  cases s
  · obtain ⟨X, r, h1, -⟩ := h; exact ⟨X, r, h1⟩
  · obtain ⟨X, r, h1, -⟩ := h.symm ha hb; exact ⟨X, r, h1⟩

theorem orb_iff {p q : Bool} : orb p q = true ↔ p = true ∨ q = true := by cases p <;> cases q <;> simp [orb]
theorem andb_iff {p q : Bool} : andb p q = true ↔ p = true ∧ q = true := by cases p <;> cases q <;> simp [andb]

theorem chkG_ok {U G H M Sg : Binary64} (h : chkG U G H M (stp U G H M Sg).2 (stp U G H M Sg).1 = true) : StepChk U G H M Sg := by
  unfold chkG at h
  simp only [andb_iff, orb_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  refine ⟨⟨le_of_lt64 h1, le_of_lt64 h2, le_of_lt64 h3, le_of_lt64 h4⟩, ?_, le_of_lt64 h6⟩
  rcases h5 with ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩
  · exact .inl ⟨le_of_lt64 k1, le_of_lt64 k2, le_of_lt64 k3, le_of_lt64 k4⟩
  · exact .inr ⟨le_of_lt64 k1, le_of_lt64 k2, le_of_lt64 k3, le_of_lt64 k4⟩

section
variable {U G Z W D R : Binary64} {a b p x : ℝ} {C : Binary32}

/-- **The step and the result.** -/
theorem fin_ok (ha : 0 < a) (hb : 0 < b) (s up tiny ok : Bool) (hC : SolS s a b p C) (hE : ok = true → Ep U G Z W D R a b p x)
    (ht : tiny = true → Both a b p (rndF (if up then cN 1 else cN 0)) (rndF (if up then cN 0 else cN 1))) :
    SolS s a b p (finF s up tiny ok Z W D R U G C) := by
  unfold finF
  simp only
  cases tiny
  · by_cases c : orb false (andb ok (chkG U G (hhF G D) (R * Z * W) (stp U G (hhF G D) (R * Z * W) (W - Z)).2 (stp U G (hhF G D) (R * Z * W) (W - Z)).1)) = true
    · rw [ite_eq_left c]
      simp only [orb_iff, andb_iff, Bool.false_eq_true, false_or] at c
      have := (ep_step (hE c.1) (chkG_ok c.2)).solS ha hb s
      cases s <;> exact this
    · rw [ite_eq_right c]; exact hC
  · rw [ite_eq_left (by simp [orb])]
    have := (ht rfl).solS ha hb s
    cases s <;> cases up <;> exact this
end

end Mathri.Special.BetaincInv.F32
