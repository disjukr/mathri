/-
A polynomial as a straight-line program (`Mathri.IR.SL`) with a checked bound of its rounding error (`polyOK`,
`poly_run`): the inputs are within `e·2^-256` of ideals up to `m·2^-256` (`avB`).
-/
module

public import Mathri.IR.SL.Bound
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- No scale. -/
def polyCfg : SL.Cfg := ⟨2 ^ 256, 0⟩

/-- An input's bounds. -/
def avB (m e : ℕ) : SL.AV := ⟨m, 0, e, 0, 1074⟩

theorem avB_good {m e : ℕ} {x : Binary64} {X : ℝ} (f : Fin64 x) (hm : |X| ≤ m / 2 ^ 256) (he : |val x - X| ≤ e / 2 ^ 256) : (avB m e).Good 1 x X := by
  rw [le_div_iff₀ (by positivity)] at hm he
  refine ⟨f, ?_, by simp [avB, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
  · rw [SL.S_eq]; simpa [avB] using hm
  · rw [SL.S_eq]; simpa [avB] using he

/-- The check: the last value is within `E·2^-256` of its ideal. -/
def polyOK (ops : List SL.Op) (as : List SL.AV) (E : ℕ) : Bool :=
  match SL.absRun polyCfg ops as with
  | some (t :: _) => decide (t.p = 0 ∧ t.e ≤ E)
  | _ => false

/-- The value. -/
def polyF (ops : List SL.Op) (xs : List Binary64) : Binary64 := (SL.run ops xs).getD 0 (SL.word 0)

private theorem polyCfg_ok : polyCfg.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold polyCfg; push_cast; norm_num, .inr (by simp [polyCfg])⟩

theorem poly_run {ops : List SL.Op} {as : List SL.AV} {E : ℕ} (h : polyOK ops as E = true) {xs : List Binary64} {Xs : List ℝ}
    (g : SL.Goods 1 as xs Xs) : Fin64 (polyF ops xs) ∧ |val (polyF ops xs) - (SL.irun ops xs Xs).getD 0 0| ≤ E / 2 ^ 256 := by
  unfold polyOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i t rs hr
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  have g := SL.absRun_last polyCfg_ok g hr
  refine ⟨g.1, ?_⟩
  have := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at this
  rw [le_div_iff₀ (by positivity)]
  exact this.trans (by exact_mod_cast he)

end Mathri.Special.F64
