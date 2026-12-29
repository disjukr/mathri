/-
The constant of the series of `K₀` (`Mathri.Special.BesselK.gK`) is `log 2` less the Euler–Mascheroni constant (`gK_eq`): with
`E₁(x) = ∫₀^∞ tanh t·e^(-x cosh t) dt`, `K₀(x) - E₁(x) = ∫₀^∞ (1 - tanh t)·e^(-x cosh t) dt` tends to `log 2` as `x → 0`.
-/
module

public import Mathri.Special.BesselK.Ser
public import Mathri.Special.Expint.Gamma
import Mathri.Special.BesselI.Anchor
import Mathri.Special.ExpintE1.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace Mathri.Special.BesselJ

open MeasureTheory Set Filter Topology Mathri.Special.BesselI Mathri.Special.BesselK Mathri.Special.Expint
open Mathri.Special.ExpintE1 (expintE1R)

private theorem ch_le (t : ℝ) (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]; have := Real.exp_le_exp.2 (by linarith only [ht] : -t ≤ t); linarith only [this]

private theorem k0_int {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  refine ((lapK_ok0 hx).int.const_mul (Real.exp (-x))).congr (.of_forall fun t => ?_)
  simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, one_mul]
  rw [← Real.exp_add]; congr 1; ring

private theorem th_bd (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.sinh t / Real.cosh t ∧ Real.sinh t / Real.cosh t ≤ 1 := by
  have hc := Real.cosh_pos t
  exact ⟨div_nonneg (Real.sinh_nonneg_iff.2 ht) hc.le, (div_le_one hc).2 (Real.sinh_lt_cosh t).le⟩

private theorem th_int {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.sinh t / Real.cosh t * Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  refine (k0_int hx).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_sinh.div Real.continuous_cosh fun t => (Real.cosh_pos t).ne').mul (by fun_prop)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    obtain ⟨h1, h2⟩ := th_bd t (le_of_lt ht)
    rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h2

/-- `E₁` in the variable of `K₀`. -/
private theorem e1_eq {x : ℝ} (hx : 0 < x) :
    expintE1R x = ∫ t in Ioi (0 : ℝ), Real.sinh t / Real.cosh t * Real.exp (-x * Real.cosh t) := by
  have hf : ∀ t, HasDerivAt (fun t => x * Real.cosh t) (x * Real.sinh t) t := fun t => (Real.hasDerivAt_cosh t).const_mul x
  have hft : Tendsto (fun t => x * Real.cosh t) atTop atTop := by
    refine Tendsto.const_mul_atTop hx (tendsto_atTop_mono' atTop (f₁ := fun t => t) ?_ tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (Real.self_le_sinh_iff.2 ht).trans (Real.sinh_lt_cosh t).le
  have e : ∀ t, ((fun u : ℝ => Real.exp (-u) / u) ∘ fun t => x * Real.cosh t) t * (x * Real.sinh t) =
      Real.sinh t / Real.cosh t * Real.exp (-x * Real.cosh t) := fun t => by
    have := (Real.cosh_pos t).ne'
    simp only [Function.comp]
    rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring]; field_simp
  have hsub : (fun t => x * Real.cosh t) '' Ici 0 ⊆ Ici x := by
    rintro _ ⟨t, -, rfl⟩
    exact le_mul_of_one_le_right hx.le (Real.one_le_cosh t)
  have hg : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Ici x) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_exp_neg_Ioi x).const_mul (1 / x)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_; fun_prop
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu : x < u := hu
      have hu0 := hx.trans hu
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx hu.le) (Real.exp_pos _).le
  have h := integral_comp_mul_deriv_Ioi (f := fun t => x * Real.cosh t) (f' := fun t => x * Real.sinh t)
    (g := fun u : ℝ => Real.exp (-u) / u) (a := 0) (by fun_prop) hft
    (fun t _ => (hf t).hasDerivWithinAt)
    (by
      refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
      rintro _ ⟨t, -, rfl⟩
      exact (mul_pos hx (Real.cosh_pos t)).ne')
    (hg.mono_set hsub)
    (by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (th_int hx).congr (.of_forall fun t => (e t).symm))
  rw [Real.cosh_zero, mul_one, setIntegral_congr_fun measurableSet_Ioi (fun t _ => e t)] at h
  rw [h]; rfl

/-- `∫₀^∞ (1 - tanh t) dt = log 2`. -/
private theorem int_th : IntegrableOn (fun t => 1 - Real.sinh t / Real.cosh t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (1 - Real.sinh t / Real.cosh t) = Real.log 2 := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => t - Real.log (Real.cosh t)) (1 - Real.sinh t / Real.cosh t) t := fun t _ =>
    (hasDerivAt_id t).sub ((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne')
  have hl : Tendsto (fun t => t - Real.log (Real.cosh t)) atTop (𝓝 (Real.log 2)) := by
    have e : ∀ t, t - Real.log (Real.cosh t) = Real.log 2 - Real.log (1 + Real.exp (-t) * Real.exp (-t)) := fun t => by
      have h1 : Real.cosh t = Real.exp t * (1 + Real.exp (-t) * Real.exp (-t)) / 2 := by
        rw [Real.cosh_eq, mul_add, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h1, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity), Real.log_exp]; ring
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 : Tendsto (fun t : ℝ => 1 + Real.exp (-t) * Real.exp (-t)) atTop (𝓝 1) := by
      simpa using (h2.mul h2).const_add 1
    have h4 := (h3.log one_ne_zero).const_sub (Real.log 2)
    rw [Real.log_one, sub_zero] at h4
    exact h4.congr fun t => (e t).symm
  have hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - Real.sinh t / Real.cosh t := fun t ht => by
    linarith only [(th_bd t (le_of_lt ht)).2]
  have i := integrableOn_Ioi_deriv_of_nonneg' hd hn hl
  refine ⟨i, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd i hl]; simp

private theorem diff_near {x : ℝ} (hx : 0 < x) : |kR 0 x - expintE1R x - Real.log 2| ≤ 2 * x := by
  have h1 : kR 0 x = ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) := by
    rw [kR]; exact integral_congr_ae (.of_forall fun t => by simp)
  have i1 : IntegrableOn (fun t => Real.exp (-x * Real.cosh t) - Real.sinh t / Real.cosh t * Real.exp (-x * Real.cosh t)) (Ioi 0) :=
    (k0_int hx).sub (th_int hx)
  rw [h1, e1_eq hx, ← int_th.2, ← integral_sub (k0_int hx) (th_int hx), ← integral_sub i1 int_th.1]
  have h2 : ∫ t in Ioi (0 : ℝ), 2 * x * Real.exp (-t) = 2 * x := by
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [← h2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht : 0 ≤ t := le_of_lt ht
  have hc := Real.cosh_pos t
  obtain ⟨-, b2⟩ := th_bd t ht
  have k1 := Real.add_one_le_exp (-x * Real.cosh t)
  have k2 : Real.exp (-x * Real.cosh t) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hx hc; linarith only [this])
  have e : (1 - Real.sinh t / Real.cosh t) * Real.cosh t = Real.exp (-t) := by
    rw [← Real.cosh_sub_sinh]; field_simp
  have h3 : 0 ≤ 1 - Real.sinh t / Real.cosh t := by linarith only [b2]
  have h4 := mul_le_mul_of_nonneg_left (by linarith only [k1] : 1 - Real.exp (-x * Real.cosh t) ≤ x * Real.cosh t) h3
  have h5 := mul_nonneg h3 (by linarith only [k2] : 0 ≤ 1 - Real.exp (-x * Real.cosh t))
  have h6 := mul_nonneg hx.le (Real.exp_pos (-t)).le
  have h7 : (1 - Real.sinh t / Real.cosh t) * (x * Real.cosh t) = x * Real.exp (-t) := by rw [← e]; ring
  rw [Real.norm_eq_abs, show Real.exp (-x * Real.cosh t) - Real.sinh t / Real.cosh t * Real.exp (-x * Real.cosh t) -
    (1 - Real.sinh t / Real.cosh t) = -((1 - Real.sinh t / Real.cosh t) * (1 - Real.exp (-x * Real.cosh t))) by ring, abs_neg,
    abs_of_nonneg h5]
  linarith only [h4, h6, h7]

/-- **The constant.** -/
theorem gK_eq : gK = Real.log 2 - Real.eulerMascheroniConstant := by
  have to0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l1 : Tendsto (fun x => kR 0 x - expintE1R x) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun x => 2 * x) ?_ (by simpa using to0.const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with x hx using diff_near hx
  have l2 : Tendsto (fun x : ℝ => expintE1R x + Real.log x) (𝓝[>] 0) (𝓝 cR) := by
    have h1 : Tendsto (fun x : ℝ => binR (-x)) (𝓝[>] 0) (𝓝 0) := by
      have := ((hasDerivAt_binR (-0)).continuousAt.comp (x := 0) (f := fun x : ℝ => -x) continuous_neg.continuousAt).tendsto
      simp only [Function.comp_def, neg_zero, binR_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := h1.const_sub cR
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← cR_eq hx]; ring
  have l3 : Tendsto (fun x : ℝ => kR 0 x + Real.log x) (𝓝[>] 0) (𝓝 gK) := by
    have cE : ∀ {a : ℕ → ℝ}, Small a → Continuous fun x : ℝ => E a (x ^ 2 / 4) := fun h =>
      continuous_iff_continuousAt.2 fun x => (hasDerivAt_E_sq h x).continuousAt
    have E0 : ∀ a : ℕ → ℝ, E a 0 = a 0 := fun a => by rw [E, tsum_eq_single 0 (fun k hk => by simp [hk])]; simp
    have c0 := cE (ic_small 0)
    have c1 := cE (ic_small 1)
    have ct := cE tc_small
    -- `(E₀ - 1)·log x → 0`
    have h0 : Tendsto (fun x : ℝ => (E (ic 0) (x ^ 2 / 4) - 1) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have hb : ∀ x : ℝ, |x| ≤ 1 → |E (ic 0) (x ^ 2 / 4) - 1| ≤ 2 * x ^ 2 := fun x hx => by
        have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
        have := E_ic_tail (s := x ^ 2 / 4) (by positivity) (N := 1) (by norm_num; linarith only [hx2]) 0
        have e1 : ic 0 0 = 1 := by simp [ic]
        have e2 : ic 0 1 = 1 := by simp [ic]
        rw [Finset.sum_range_one, pow_zero, mul_one, pow_one, e1, e2] at this
        have h0 := sq_nonneg x
        linarith only [this, h0]
      have hl : Tendsto (fun x : ℝ => 2 * (|x| * |x * Real.log x|)) (𝓝[>] 0) (𝓝 0) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        have := Real.continuous_mul_log
        exact Continuous.tendsto' (by fun_prop) 0 0 (by simp)
      refine squeeze_zero_norm' ?_ hl
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with x hx
      have hax : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul x]
      have := mul_le_mul_of_nonneg_right (hb x hax) (abs_nonneg (Real.log x))
      refine this.trans (le_of_eq ?_)
      rw [← sq_abs]; ring
    have h1 : Tendsto (fun x : ℝ => gK * E (ic 0) (x ^ 2 / 4) + E tc (x ^ 2 / 4)) (𝓝[>] 0) (𝓝 gK) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) 0 _ (by simp [E0, ic, tc, hsum])
    have h2 := h1.sub h0
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [kR_zero_eq hx]; ring
  have h := tendsto_nhds_unique l3 ((l1.add l2).congr fun x => by ring)
  rw [h, cR_eq_gamma, sub_eq_add_neg]

end Mathri.Special.BesselJ
