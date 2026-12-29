/-
The integral behind the Hankel function of real order `v = p + 1/2 > -1/2`:

    gP p w = ∫₀^∞ (1 + w·t)^p·t^p·e^(-t) dt,

for a complex `w` off the negative axis.

* `gP_diff`: it is differentiable there;
* `gP_lim`: it goes to `Γ(p + 1)` as `w → 0` in the half plane `Re w ≥ 0`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.Special.BesselJ.Cpow
import Mathri.Special.Real.Laplace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace Mathri.Special.BesselJV

open Complex MeasureTheory Set Filter Topology

/-- `(1 + Mt)^q ≤ C·e^(ηt)`. -/
theorem growth (q : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (1 + M * t) ^ q ≤ C * Real.exp (η * t) := by
  obtain ⟨n, hn⟩ := exists_nat_ge q
  have h1 : 0 < η / (M + 1) := by positivity
  refine ⟨n.factorial / (η / (M + 1)) ^ n * Real.exp (η / (M + 1)), by positivity, fun t ht => ?_⟩
  have h0 : 0 ≤ M * t := mul_nonneg hM ht
  have a := Real.rpow_le_rpow_of_exponent_le (by linarith only [h0] : 1 ≤ 1 + M * t) hn
  rw [Real.rpow_natCast] at a
  refine (a.trans (Laplace.pow_le_exp h1 (by linarith only [h0]) n)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have e : η / (M + 1) * (1 + M * t) = η / (M + 1) + η * t * (M / (M + 1)) := by field_simp
  have := mul_le_of_le_one_right (mul_nonneg hη.le ht) ((div_le_one (by positivity)).2 (by linarith only [] : M ≤ M + 1))
  rw [e]; linarith only [this]

/-- `t^q·e^(-bt)` is integrable. -/
theorem pe_int {q b : ℝ} (hq : -1 < q) (hb : 0 < b) : IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-b * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hb

/-- A bound of `(1 + wt)^q` from bounds of `1 + wt`. -/
private theorem cb (q : ℝ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ ∀ (w : ℂ) (t : ℝ), 0 ≤ t → ‖w‖ ≤ M →
    δ ≤ ‖1 + w * (t : ℂ)‖ → ‖(1 + w * (t : ℂ)) ^ (q : ℂ)‖ ≤ C * Real.exp (1 / 2 * t) := by
  obtain ⟨C, hC, h⟩ := growth q hM (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ ^ q + C, by positivity, fun w t ht hw hd => ?_⟩
  have e1 : 1 ≤ Real.exp (1 / 2 * t) := Real.one_le_exp (by positivity)
  have p1 : 0 < δ ^ q := by positivity
  rw [norm_cpow_real, add_mul]
  rcases le_total q 0 with hq | hq
  · have := Real.rpow_le_rpow_of_nonpos hδ hd hq
    have a := le_mul_of_one_le_right p1.le e1
    have b : 0 ≤ C * Real.exp (1 / 2 * t) := by positivity
    linarith only [this, a, b]
  · have n1 : ‖1 + w * (t : ℂ)‖ ≤ 1 + M * t := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg ht]
      have := mul_le_mul_of_nonneg_right hw ht
      linarith only [this]
    have a := (Real.rpow_le_rpow (norm_nonneg _) n1 hq).trans (h t ht)
    have b : 0 ≤ δ ^ q * Real.exp (1 / 2 * t) := by positivity
    linarith only [a, b]

/-- `1 + wt` stays away from 0, for `w` near `w₀` and all `t`. -/
private theorem away {w₀ : ℂ} (hw : w₀ ∈ slitPlane) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 w₀, w ∈ slitPlane ∧ ‖w‖ ≤ ‖w₀‖ + 1 ∧ ∀ t : ℝ, 0 ≤ t → δ ≤ ‖1 + w * (t : ℂ)‖ := by
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℂ, 0 < s.re ∧ s * s = w₀ := by
    refine ⟨w₀ ^ (1 / 2 : ℂ), ?_, ?_⟩
    · have h0 := slitPlane_ne_zero hw
      rw [cpow_def_of_ne_zero h0, exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have e : (log w₀ * (1 / 2)).im = arg w₀ / 2 := by simp [log_im]; ring
      have a1 := neg_pi_lt_arg w₀
      have a2 := (arg_le_pi w₀).lt_of_ne (mem_slitPlane_iff_arg.1 hw).1
      rw [e]; constructor <;> linarith only [a1, a2]
    · rw [← cpow_add _ _ (slitPlane_ne_zero hw)]; norm_num
  have s0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have ns : 0 < ‖s‖ := norm_pos_iff.2 s0
  have h1 : 0 < (1 / s).re := by
    rw [one_div, inv_re]; exact div_pos hs (normSq_pos.2 s0)
  have hc : ∀ᶠ w in 𝓝 w₀, 0 < (w / s).re := by
    have : ContinuousAt (fun w : ℂ => (w / s).re) w₀ := by fun_prop
    refine this.eventually (lt_mem_nhds ?_)
    change 0 < (w₀ / s).re
    rw [← hsw, mul_div_assoc, div_self s0, mul_one]; exact hs
  have hn : ∀ᶠ w in 𝓝 w₀, ‖w‖ ≤ ‖w₀‖ + 1 :=
    (continuous_norm.tendsto w₀).eventually (Iic_mem_nhds (by linarith only []))
  refine ⟨(1 / s).re * ‖s‖, by positivity, ?_⟩
  filter_upwards [hc, isOpen_slitPlane.mem_nhds hw, hn] with w h2 h3 h4
  refine ⟨h3, h4, fun t ht => ?_⟩
  have e : 1 + w * (t : ℂ) = (1 / s + w / s * t) * s := by field_simp
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (re_le_norm _)) ns.le
  have := mul_nonneg h2.le ht
  rw [add_re, re_mul_ofReal]; linarith only [this]

/-- `∫₀^∞ (1 + wt)^p·t^p·e^(-t) dt`. -/
noncomputable def gP (p : ℝ) (w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (1 + w * (t : ℂ)) ^ (p : ℂ) * ((t ^ p * Real.exp (-t) : ℝ) : ℂ)

private theorem meas (w : ℂ) (q r : ℝ) : AEStronglyMeasurable
    (fun t : ℝ => (1 + w * (t : ℂ)) ^ (q : ℂ) * ((t ^ r * Real.exp (-t) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := by
  refine Measurable.aestronglyMeasurable ?_
  fun_prop

private theorem half_exp (t : ℝ) : Real.exp (1 / 2 * t) * Real.exp (-t) = Real.exp (-(1 / 2) * t) := by
  rw [← Real.exp_add]; congr 1; ring

/-- The bound of the integrands. -/
private theorem bd {q r C : ℝ} {w : ℂ} {t : ℝ} (ht : 0 < t) (h : ‖(1 + w * (t : ℂ)) ^ (q : ℂ)‖ ≤ C * Real.exp (1 / 2 * t)) :
    ‖(1 + w * (t : ℂ)) ^ (q : ℂ) * ((t ^ r * Real.exp (-t) : ℝ) : ℂ)‖ ≤ C * (t ^ r * Real.exp (-(1 / 2) * t)) := by
  have hu : 0 ≤ t ^ r * Real.exp (-t) := by positivity
  rw [norm_mul, norm_real, Real.norm_of_nonneg hu, ← half_exp]
  refine (mul_le_mul_of_nonneg_right h hu).trans (le_of_eq ?_)
  ring

theorem gP_int {p : ℝ} (hp : -1 < p) {w : ℂ} (hw : w ∈ slitPlane) : IntegrableOn
    (fun t : ℝ => (1 + w * (t : ℂ)) ^ (p : ℂ) * ((t ^ p * Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
  obtain ⟨δ, hδ, h⟩ := away hw
  obtain ⟨C, -, hC⟩ := cb p hδ (by positivity : 0 ≤ ‖w‖ + 1)
  have h := h.self_of_nhds.2
  refine ((pe_int hp (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono' (meas w p p) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact bd ht (hC w t (le_of_lt ht) h.1 (h.2 t (le_of_lt ht)))

theorem gP_diff {p : ℝ} (hp : -1 < p) : DifferentiableOn ℂ (gP p) slitPlane := by
  intro w₀ hw
  obtain ⟨δ, hδ, h⟩ := away hw
  obtain ⟨C, hC0, hC⟩ := cb (p - 1) hδ (by positivity : 0 ≤ ‖w₀‖ + 1)
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℂ)
    (F := fun w (t : ℝ) => (1 + w * (t : ℂ)) ^ (p : ℂ) * ((t ^ p * Real.exp (-t) : ℝ) : ℂ))
    (F' := fun w (t : ℝ) => (p : ℂ) * ((1 + w * (t : ℂ)) ^ ((p - 1 : ℝ) : ℂ) * ((t ^ (p + 1) * Real.exp (-t) : ℝ) : ℂ)))
    (bound := fun t : ℝ => |p| * (C * (t ^ (p + 1) * Real.exp (-(1 / 2) * t))))
    (x₀ := w₀) h (.of_forall fun w => meas w _ _) (gP_int hp hw) ((meas w₀ _ _).const_mul _)
    ?_ (((pe_int (by linarith only [hp]) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).const_mul _) ?_
  · exact k.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw'
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bd ht (hC w t (le_of_lt ht) hw'.2.1 (hw'.2.2 t (le_of_lt ht)))) (abs_nonneg p)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw'
    have h1 : HasDerivAt (fun w : ℂ => 1 + w * (t : ℂ)) (t : ℂ) w := by
      have := ((hasDerivAt_id w).mul_const (t : ℂ)).const_add 1
      rw [one_mul] at this; exact this
    refine ((h1.cpow_const (c := (p : ℂ)) (BesselJ.mem_slit hw'.1 (le_of_lt ht))).mul_const _).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt ht)]; push_cast; ring

/-- **The limit.** -/
theorem gP_lim {p : ℝ} (hp : -1 < p) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → ℂ} (hf : Tendsto f l (𝓝 0))
    (h0 : ∀ᶠ i in l, 0 ≤ (f i).re) : Tendsto (fun i => gP p (f i)) l (𝓝 (Real.Gamma (p + 1) : ℂ)) := by
  obtain ⟨C, -, hC⟩ := cb p one_pos one_pos.le
  have e : (Real.Gamma (p + 1) : ℂ) = ∫ t in Ioi (0 : ℝ), ((t ^ p * Real.exp (-t) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, Real.Gamma_eq_integral (by linarith only [hp]), add_sub_cancel_right]
    simp only [mul_comm]
  rw [e]
  have hn : ∀ᶠ i in l, ‖f i‖ ≤ 1 := by
    have := (continuous_norm.tendsto (0 : ℂ)).comp hf
    rw [norm_zero] at this
    exact this.eventually (Iic_mem_nhds one_pos)
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => C * (t ^ p * Real.exp (-(1 / 2) * t)))
    (.of_forall fun i => meas (f i) p p) ?_ ((pe_int hp (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C) ?_
  · filter_upwards [h0, hn] with i h1 h2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine bd ht (hC _ t (le_of_lt ht) h2 (le_trans ?_ (re_le_norm _)))
    have := mul_nonneg h1 (le_of_lt ht)
    rw [add_re, one_re, re_mul_ofReal]; linarith only [this]
  · refine .of_forall fun t => ?_
    have h1 : ContinuousAt (fun w : ℂ => (1 + w * (t : ℂ)) ^ (p : ℂ)) 0 :=
      ContinuousAt.cpow (by fun_prop) (by fun_prop) (by simp)
    have h2 := (h1.tendsto.comp hf).mul_const ((t ^ p * Real.exp (-t) : ℝ) : ℂ)
    simpa using h2

end Mathri.Special.BesselJV
