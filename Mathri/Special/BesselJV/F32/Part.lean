/-
What a region of the binary32 `jv` and `yv` gives for the order `a = |v|`: `PartOK a x j y`, for `j` and `y` near `J_a x` and `Y_a x`.
-/
module

public import Mathri.Special.BesselJV.Refl
public import Mathri.Special.BesselV.F32.Fn

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The factors with which `J_a` and `Y_a` are taken: `c·J_a - s·Y_a` is `J_v` or `Y_v` for `v = -a` or `v = a`. -/
def Cs (a c s : ℝ) : Prop :=
  (c = Real.cos (Real.pi * a) ∧ s = Real.sin (Real.pi * a)) ∨ (c = 1 ∧ s = 0) ∨ (c = Real.sin (Real.pi * a) ∧ s = -Real.cos (Real.pi * a)) ∨ (c = 0 ∧ s = -1)

/-- What the rounding allows (`aL`) for `f = c·J_a - s·Y_a`. -/
noncomputable def CV (a x c s : ℝ) : ℝ := aL (c * jV a x - s * yV a x) (c * jD a x - s * yD a x)

theorem CV_nonneg (a x c s : ℝ) : 0 ≤ CV a x c s := aL_nonneg _ _

/-- `J_a` and `-Y_a` so small and so large that the binary32 result is a zero or an infinity, computed and exact. -/
def Extreme (a x j y : ℝ) : Prop := 1 ≤ a ∧ |j| ≤ 1 / 2 ^ 210 ∧ |jV a x| ≤ 1 / 2 ^ 210 ∧ 2 ^ 170 ≤ -y ∧ 2 ^ 170 ≤ -yV a x

/-- `j` and `y` are near enough, with a share for errors of `c` and `s`. -/
def PartOK (a x : ℝ) (j y : Binary64) : Prop :=
  (Fin64 j ∧ |val j| ≤ 2 ^ 700) ∧ (Fin64 y ∧ |val y| ≤ 2 ^ 700) ∧
    ((∀ c s, Cs a c s → |c * (val j - jV a x) - s * (val y - yV a x)| + 5 / 10 ^ 11 * (|c * val j| + |s * val y|) ≤ 985 / 1000 / 2 ^ 25 * CV a x c s) ∨
      Extreme a x (val j) (val y))

/-- Two terms with the signs that make them add. -/
theorem abs_add_two (p q : ℝ) : ∃ σ τ : ℝ, |σ| = 1 ∧ |τ| = 1 ∧ |p| + |q| = |σ * p - τ * q| := by
  rcases abs_cases p with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases abs_cases q with ⟨k, k'⟩ | ⟨k, k'⟩
  · exact ⟨1, -1, by simp, by simp, by rw [h, k, abs_of_nonneg (by linarith only [h', k'])]; ring⟩
  · exact ⟨1, 1, by simp, by simp, by rw [h, k, abs_of_nonneg (by linarith only [h', k'])]; ring⟩
  · exact ⟨-1, -1, by simp, by simp, by rw [h, k, abs_of_nonneg (by linarith only [h', k'])]; ring⟩
  · exact ⟨-1, 1, by simp, by simp, by rw [h, k, abs_of_nonneg (by linarith only [h', k'])]; ring⟩

end Mathri.Special.BesselJV.F32
