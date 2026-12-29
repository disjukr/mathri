/-
`F(1, φ) = log((1 + sin φ)/cos φ)` for `0 ≤ φ < π/2` (`incF_one`).
-/
module

public import Mathri.Special.Real.EllInc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

/-- **`F` at `k = 1`.** -/
theorem incF_one {r : ℝ} (r0 : 0 ≤ r) (r1 : r < π / 2) : incF 1 r = log ((1 + sin r) / cos r) := by
  have co : ∀ θ ∈ uIcc 0 r, 0 < cos θ := fun θ hθ => by
    rw [uIcc_of_le r0] at hθ
    exact cos_pos_of_mem_Ioo ⟨by linarith only [hθ.1, pi_pos], by linarith only [hθ.2, r1]⟩
  have si : ∀ θ ∈ uIcc 0 r, 0 < 1 + sin θ := fun θ hθ => by
    rw [uIcc_of_le r0] at hθ
    have := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2, r1, pi_pos]); linarith only [this]
  have e : incF 1 r = ∫ θ in (0 : ℝ)..r, (cos θ)⁻¹ := by
    unfold incF
    refine integral_congr fun θ hθ => ?_
    have := co θ hθ
    change (√(1 - 1 * sin θ ^ 2))⁻¹ = (cos θ)⁻¹
    rw [one_mul, ← cos_sq', sqrt_sq this.le]
  have d : ∀ θ ∈ uIcc 0 r, HasDerivAt (fun t => log ((1 + sin t) / cos t)) (cos θ)⁻¹ θ := fun θ hθ => by
    have c0 := co θ hθ
    have s0 := si θ hθ
    have q : HasDerivAt (fun t => (1 + sin t) / cos t) ((cos θ * cos θ - (1 + sin θ) * -sin θ) / cos θ ^ 2) θ :=
      ((hasDerivAt_sin θ).const_add 1).div (hasDerivAt_cos θ) c0.ne'
    refine (q.log (div_pos s0 c0).ne').congr_deriv ?_
    have := sin_sq_add_cos_sq θ
    field_simp
    linear_combination this
  rw [e, integral_eq_sub_of_hasDerivAt d (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuous_cos.continuousOn fun θ hθ => (co θ hθ).ne'))]
  simp

end Mathri.Real
