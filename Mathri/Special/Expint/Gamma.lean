/-
`E₁(x) + ln x + ∫₀^(-x) (e^t - 1)/t dt = -γ` (`cR_eq_gamma`): the constant `cR` of the exponential integrals
(`Mathri.Special.Expint.cR`) is minus the Euler–Mascheroni constant.
-/
module

public import Mathri.Special.Expint.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Mathri.Special.Expint

open MeasureTheory Filter Topology
open Mathri.Special.ExpintE1 (expintE1R hasDerivAt_e1 expintE1R_le expintE1R_nonneg)

private theorem int_log : ∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]

/-- An integral that is not `0` exists. -/
private theorem integrable_log : IntegrableOn (fun t => Real.log t * Real.exp (-t)) (Set.Ioi 0) := by
  by_contra h
  have h0 := int_log
  rw [integral_undef h] at h0
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith only [h0, this]

private theorem log_exp_tendsto : Tendsto (fun t : ℝ => Real.exp (-t) * Real.log t) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with t ht using mul_nonneg (Real.exp_pos _).le (Real.log_nonneg ht)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos (by linarith only [ht])).trans (by linarith only [ht]))
      (Real.exp_pos _).le

/-- `∫ₓ^∞ e^(-t)·ln t dt = E₁(x) + e^(-x)·ln x`. -/
private theorem tail {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, Real.log t * Real.exp (-t) = expintE1R x + Real.exp (-x) * Real.log x := by
  have hd : ∀ t ∈ Set.Ici x, HasDerivAt (fun t => -(expintE1R t + Real.exp (-t) * Real.log t)) (Real.log t * Real.exp (-t)) t := by
    intro t ht
    have h0 : 0 < t := hx.trans_le ht
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine ((hasDerivAt_e1 h0).add (he.mul (Real.hasDerivAt_log h0.ne'))).neg.congr_deriv ?_
    field_simp; ring
  have hl : Tendsto (fun t => -(expintE1R t + Real.exp (-t) * Real.log t)) atTop (𝓝 0) := by
    have h1 : Tendsto expintE1R atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun t => Real.exp (-t)) ?_ ?_ (Real.tendsto_exp_neg_atTop_nhds_zero)
      · filter_upwards [eventually_gt_atTop 0] with t ht using expintE1R_nonneg ht
      · filter_upwards [eventually_ge_atTop 1] with t ht
        exact (expintE1R_le (by linarith only [ht])).trans (div_le_self (Real.exp_pos _).le ht)
    simpa using (h1.add log_exp_tendsto).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_log.mono_set (Set.Ioi_subset_Ioi hx.le)) hl]
  ring

/-- **The constant is `-γ`.** -/
theorem cR_eq_gamma : cR = -Real.eulerMascheroniConstant := by
  -- both sides are limits as `x → 0⁺`
  have l1 : Tendsto (fun x : ℝ => ∫ t in Set.Ioi x, Real.log t * Real.exp (-t)) (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
    rw [← int_log]
    have hc : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] 0) fun x : ℝ => Set.Ioi x :=
      aecover_Ioi_of_Ioi (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine (hc.integral_tendsto_of_countably_generated integrable_log).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (le_of_lt hx))]
  have l2 : Tendsto (fun x : ℝ => cR - (binR (-x) + (1 - Real.exp (-x)) * Real.log x)) (𝓝[>] 0) (𝓝 cR) := by
    have h1 : Tendsto (fun x : ℝ => binR (-x)) (𝓝[>] 0) (𝓝 0) := by
      have := ((hasDerivAt_binR (-0)).continuousAt.comp (x := 0) (f := fun x : ℝ => -x) continuous_neg.continuousAt).tendsto
      simp only [Function.comp_def, neg_zero, binR_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have h3 := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
      refine squeeze_zero_norm' ?_ (by simpa using h3.norm)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : (0 : ℝ) < x := hx
      rw [Real.norm_eq_abs, abs_mul, mul_comm |Real.log x|, abs_of_pos hx0]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have e1 := Real.add_one_le_exp (-x)
      have e2 := Real.exp_le_one_iff.2 (show -x ≤ 0 by linarith only [hx0])
      rw [abs_of_nonneg (by linarith only [e2])]; linarith only [e1]
    simpa using (tendsto_const_nhds (x := cR)).sub (h1.add h2)
  refine tendsto_nhds_unique (l2.congr' ?_) l1
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [tail hx, ← cR_eq hx]; ring

end Mathri.Special.Expint
