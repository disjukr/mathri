/-
The incomplete elliptic integrals of a tiny angle: `F(φ)` and `E(φ)` are within `φ³/4` of `φ` (`incF_tiny`, `incE_tiny`).
-/
module

public import Mathri.Special.Real.EllInc
import Mathri.Special.Real.EllRed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {m φ : ℝ}

/-- `φ ≤ F ≤ φ + φ³/4`. -/
theorem incF_tiny (m0 : 0 ≤ m) (m1 : m ≤ 1) (p0 : 0 ≤ φ) (p1 : φ ≤ 1 / 100) : φ ≤ incF m φ ∧ incF m φ ≤ φ + φ ^ 3 / 4 := by
  have hs : ∀ θ : ℝ, 0 ≤ θ → m * sin θ ^ 2 ≤ θ ^ 2 := fun θ h => by
    have a := sq_le_sq' (by linarith only [neg_abs_le (sin θ), abs_sin_le_one θ, abs_le.1 (abs_sin_le_abs (x := θ)), abs_of_nonneg h]) (sin_le h)
    exact (mul_le_of_le_one_left (sq_nonneg _) m1).trans a
  have h : Ang m φ := by
    refine ⟨m0, m1, p0, by linarith only [p1, pi_gt_three], ?_⟩
    have := hs φ p0
    have := pow_le_pow_left₀ p0 p1 2
    linarith only [hs φ p0, this]
  refine ⟨le_incF h, ?_⟩
  have := integral_mono_on (a := 0) (b := φ) p0 (incF_integrable h) (g := fun θ => 1 + 3 / 4 * θ ^ 2) ((by fun_prop : Continuous fun θ : ℝ => 1 + 3 / 4 * θ ^ 2).intervalIntegrable _ _) fun θ hθ => by
    have t2 := pow_le_pow_left₀ hθ.1 (hθ.2.trans p1) 2
    have q := hs θ hθ.1
    have t0 := sq_nonneg θ
    refine inv_le_of_inv_le₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
    rw [inv_pow, inv_le_comm₀ (by positivity) (by linarith only [q, t2]), inv_le_iff_one_le_mul₀ (by linarith only [q, t2])]
    generalize θ ^ 2 = t at *
    have a := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 - m * sin θ ^ 2 by linarith only [q]) (sq_nonneg (1 + 3 / 4 * t))
    nlinarith only [a, t0, t2, mul_nonneg t0 t0, mul_nonneg t0 (sub_nonneg.2 t2), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t2)]
  unfold incF
  refine this.trans (le_of_eq ?_)
  rw [integral_add (by simp) ((by fun_prop : Continuous fun θ : ℝ => 3 / 4 * θ ^ 2).intervalIntegrable _ _), integral_const_mul, integral_pow]
  simp; ring

/-- `φ - φ³/4 ≤ E ≤ φ`. -/
theorem incE_tiny (m0 : 0 ≤ m) (m1 : m ≤ 1) (p0 : 0 < φ) : φ - φ ^ 3 / 4 ≤ incE m φ ∧ incE m φ ≤ φ := by
  refine ⟨by have a := sin_gt_sub_cube p0; have c := sin_le_incE m1 p0.le; have := pow_pos p0 3; linarith only [a, c, this], ?_⟩
  have c : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop
  have := integral_mono_on (a := 0) (b := φ) p0.le (c.intervalIntegrable (μ := MeasureTheory.volume) _ _) (g := fun _ => (1 : ℝ)) (by simp) fun θ _ =>
    Real.sqrt_le_one.2 (by have := mul_nonneg m0 (sq_nonneg (sin θ)); linarith only [this])
  unfold incE; simpa using this

end Mathri.Real
