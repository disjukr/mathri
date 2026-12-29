/-
The sine and cosine integrals (DLMF 6.2.9, 6.2.13) and their auxiliary functions (DLMF 6.7.13, 6.7.14):

    Si(x) = ∫₀ˣ sin t/t dt                          Ci(x) = γ + ln x + ∫₀ˣ (cos t - 1)/t dt
    f(x) = ∫₀^∞ e^(-xt)/(1 + t²) dt                 g(x) = ∫₀^∞ t·e^(-xt)/(1 + t²) dt

* `siR_eq_aux`, `ciR_eq_aux`: `Si(x) = π/2 - f(x) cos x - g(x) sin x` and `Ci(x) = f(x) sin x - g(x) cos x` for `x > 0`;
* `tr_series`: the power series, with a bound of the rest;
* `aux_approx`: a pair of functions that satisfies `f' = -g`, `g' = f - 1/x` up to `R/x²` and vanishes at infinity is within
  `R/x` of `(f, g)`.
-/
module

public import Mathri.Special.Expint.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathri.Special.Expint.Gamma
import Mathri.Special.Shi.Real
import Mathri.Real.ErfcxTay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Mathri.Special.SinInt

open MeasureTheory Filter Topology Set
open Mathri.Special.Expint (cR cR_eq cR_eq_gamma binR hasDerivAt_binR binR_zero)
open Mathri.Special.ExpintE1 (expintE1R hasDerivAt_e1 expintE1R_le expintE1R_nonneg)

/-- The sine integral. -/
noncomputable def siR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin t / t

/-- The cosine integral of `x > 0`. -/
noncomputable def ciR (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log x + ∫ t in (0 : ℝ)..x, (Real.cos t - 1) / t

/-- `∫₀^∞ h(t)·e^(-xt) dt`. -/
noncomputable def lap (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), h t * Real.exp (-(x * t))

/-- The auxiliary function `f`. -/
noncomputable def fR (x : ℝ) : ℝ := lap (fun t => 1 / (1 + t ^ 2)) x

/-- The auxiliary function `g`. -/
noncomputable def gR (x : ℝ) : ℝ := lap (fun t => t / (1 + t ^ 2)) x

/-! ## The Laplace integrals -/

/-- What `lap` asks. -/
private def Bd (h : ℝ → ℝ) : Prop := ContinuousOn h (Ioi 0) ∧ ∀ t, 0 < t → |h t| ≤ 1

private theorem exp_int {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t => Real.exp (-(x * t))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (neg_lt_zero.2 hx) 0
  simpa only [neg_mul] using this

private theorem exp_val {x : ℝ} (hx : 0 < x) : ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) = 1 / x := by
  have := integral_exp_mul_Ioi (neg_lt_zero.2 hx) 0
  simpa only [neg_mul, mul_zero, neg_zero, Real.exp_zero, neg_div_neg_eq] using this

private theorem lap_meas {h : ℝ → ℝ} (hh : ContinuousOn h (Ioi 0)) (x : ℝ) :
    AEStronglyMeasurable (fun t => h t * Real.exp (-(x * t))) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (hh.mul ?_) measurableSet_Ioi
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn

private theorem lap_int {h : ℝ → ℝ} (hh : Bd h) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => h t * Real.exp (-(x * t))) (Ioi 0) := by
  refine Integrable.mono' (exp_int hx) (lap_meas hh.1 x) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hh.2 t ht)

private theorem lap_le {h : ℝ → ℝ} (hh : Bd h) {x : ℝ} (hx : 0 < x) : |lap h x| ≤ 1 / x := by
  rw [← exp_val hx, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (exp_int hx) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hh.2 t ht)

private theorem lap_zero {h : ℝ → ℝ} (hh : Bd h) : Tendsto (lap h) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with x hx using lap_le hh hx

private theorem lap_deriv {h : ℝ → ℝ} (hh : Bd h) (hh' : Bd fun t => t * h t) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lap h) (-lap (fun t => t * h t) x) x := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := x)
    (F := fun x t => h t * Real.exp (-(x * t))) (F' := fun x t => -(t * h t * Real.exp (-(x * t))))
    (bound := fun t => Real.exp (-(x / 2 * t))) (s := Ioi (x / 2)) (Ioi_mem_nhds (by linarith only [hx]))
    (Eventually.of_forall fun y => lap_meas hh.1 y) (lap_int hh hx) (lap_meas hh'.1 x).neg ?_ (exp_int (by linarith only [hx])) ?_
  · have := key.2
    rwa [integral_neg] at this
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y hy => ?_)
    have ht : 0 < t := ht
    have hy : x / 2 < y := hy
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (hh'.2 t ht)).trans (Real.exp_le_exp.2 ?_)
    have := mul_lt_mul_of_pos_right hy ht
    linarith only [this]
  · refine Eventually.of_forall fun t y _ => ?_
    have h1 : HasDerivAt (fun y : ℝ => -(y * t)) (-t) y := ((hasDerivAt_id' y).mul_const t).fun_neg.congr_deriv (by ring)
    exact (h1.exp.const_mul (h t)).congr_deriv (by ring)

private theorem den_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private theorem b0 : Bd fun t => 1 / (1 + t ^ 2) := by
  refine ⟨(continuous_const.div (by fun_prop) fun t => (den_pos t).ne').continuousOn, fun t _ => ?_⟩
  rw [abs_of_pos (by have := den_pos t; positivity), div_le_one (den_pos t)]
  linarith only [sq_nonneg t]

private theorem b1 : Bd fun t => t / (1 + t ^ 2) := by
  refine ⟨(continuous_id.div (by fun_prop) fun t => (den_pos t).ne').continuousOn, fun t ht => ?_⟩
  have := den_pos t
  rw [abs_of_pos (by positivity), div_le_one this]
  linarith only [sq_nonneg (t - 1), sq_nonneg t]

private theorem b2 : Bd fun t => t * (t / (1 + t ^ 2)) := by
  refine ⟨continuousOn_id.mul b1.1, fun t ht => ?_⟩
  have := den_pos t
  dsimp only
  rw [abs_of_pos (by positivity), ← mul_div_assoc, div_le_one this]
  linarith only [show t * t = t ^ 2 by ring]

private theorem bE : Bd fun t => 1 / (1 + t) := by
  refine ⟨continuousOn_const.div (by fun_prop) fun t ht => ?_, fun t ht => ?_⟩
  · have ht : 0 < t := ht
    positivity
  · rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith only [ht]

private theorem bE' : Bd fun t => t * (1 / (1 + t)) := by
  refine ⟨continuousOn_id.mul bE.1, fun t ht => ?_⟩
  dsimp only
  rw [abs_of_pos (by positivity), mul_one_div, div_le_one (by positivity)]; linarith only [ht]

theorem hasDerivAt_fR {x : ℝ} (hx : 0 < x) : HasDerivAt fR (-gR x) x := by
  refine (lap_deriv b0 (by simpa only [mul_one_div] using b1) hx).congr_deriv ?_
  unfold gR; simp only [mul_one_div]

theorem hasDerivAt_gR {x : ℝ} (hx : 0 < x) : HasDerivAt gR (fR x - 1 / x) x := by
  refine (lap_deriv b1 b2 hx).congr_deriv ?_
  have e : lap (fun t => t * (t / (1 + t ^ 2))) x = 1 / x - fR x := by
    unfold lap fR lap
    rw [← exp_val hx, ← integral_sub (exp_int hx) (lap_int b0 hx)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have := (den_pos t).ne'
    dsimp only; field_simp; ring
  rw [e]; ring

theorem fR_tendsto : Tendsto fR atTop (𝓝 0) := lap_zero b0
theorem gR_tendsto : Tendsto gR atTop (𝓝 0) := lap_zero b1

/-- A function on `(0, ∞)` with derivative `0`. -/
private theorem const_of {D : ℝ → ℝ} (hD : ∀ t, 0 < t → HasDerivAt D 0 t) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : D a = D b := by
  have key : ∀ a b : ℝ, 0 < a → a ≤ b → D a = D b := by
    intro a b ha hab
    have h := Mathri.Special.Shi.barrier hab (D := fun t => D t - D a) (D' := fun _ => 0) (B := fun _ => 0) (B' := fun _ => 0)
      (fun t ht => (hD t (ha.trans_le ht.1)).sub_const _) (fun t _ => hasDerivAt_const t _) (fun t _ => by simp) (by simp)
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 h)).symm
  rcases le_total a b with h | h
  · exact key a b ha h
  · exact (key b a hb h).symm

/-! ## The limits at `0` -/

/-- `∫₀^∞ e^(-xt)/(1 + t) dt = e^x·E₁(x)`. -/
private theorem lap_e1 {x : ℝ} (hx : 0 < x) : lap (fun t => 1 / (1 + t)) x = Real.exp x * expintE1R x := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => Real.exp (-t) * lap (fun t => 1 / (1 + t)) t - expintE1R t) 0 t := by
    intro t ht
    have e : lap (fun s => s * (1 / (1 + s))) t = 1 / t - lap (fun s => 1 / (1 + s)) t := by
      unfold lap
      rw [← exp_val ht, ← integral_sub (exp_int ht) (lap_int bE ht)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs : 0 < s := hs
      dsimp only; field_simp; ring
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_neg t).exp
    refine ((h1.mul (lap_deriv bE bE' ht)).sub (hasDerivAt_e1 ht)).congr_deriv ?_
    rw [e]; ring
  have hl : Tendsto (fun t => Real.exp (-t) * lap (fun t => 1 / (1 + t)) t - expintE1R t) atTop (𝓝 0) := by
    have a1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have a2 : Tendsto expintE1R atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ a1
      · filter_upwards [eventually_gt_atTop 0] with t ht using expintE1R_nonneg ht
      · filter_upwards [eventually_ge_atTop 1] with t ht
        exact (expintE1R_le (by linarith only [ht])).trans (div_le_self (Real.exp_pos _).le ht)
    simpa using (a1.mul (lap_zero bE)).sub a2
  have h0 : Real.exp (-x) * lap (fun t => 1 / (1 + t)) x - expintE1R x = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
    filter_upwards [eventually_gt_atTop 0] with t ht using const_of hd hx ht
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc lap (fun t => 1 / (1 + t)) x = Real.exp x * Real.exp (-x) * lap (fun t => 1 / (1 + t)) x := by rw [h1, one_mul]
    _ = Real.exp x * expintE1R x := by rw [mul_assoc, sub_eq_zero.1 h0]

/-- `x·ln x → 0`. -/
private theorem log_small {φ : ℝ → ℝ} {c : ℝ} (hφ : ∀ x, 0 < x → x ≤ 1 → |φ x| ≤ c * x) :
    Tendsto (fun x => φ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have h3 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).norm.const_mul c
  rw [norm_zero, mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx.1]
  calc |φ x| * |Real.log x| ≤ c * x * |Real.log x| := mul_le_mul_of_nonneg_right (hφ x hx.1 hx.2.le) (abs_nonneg _)
    _ = c * (|Real.log x| * x) := by ring

private theorem to0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

private theorem inv_int : IntegrableOn (fun t : ℝ => 1 / (1 + t ^ 2)) (Ioi 0) := by
  simpa only [one_div] using integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))

/-- A Laplace integral at `0` under an integrable bound. -/
private theorem lap_at0 {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0)) (hb : ∀ t, 0 < t → |h t| ≤ 1 / (1 + t ^ 2)) :
    Tendsto (lap h) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), h t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => 1 / (1 + t ^ 2)) (Eventually.of_forall fun x => lap_meas hc x)
    ?_ inv_int ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans (hb t ht)
  · refine Eventually.of_forall fun t => ?_
    have : Tendsto (fun x : ℝ => h t * Real.exp (-(x * t))) (𝓝 0) (𝓝 (h t * Real.exp (-(0 * t)))) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds

private theorem f_at0 : Tendsto fR (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have := lap_at0 b0.1 (fun t _ => (abs_of_pos (by have := den_pos t; positivity)).le)
  have e : ∫ t in Ioi (0 : ℝ), 1 / (1 + t ^ 2) = Real.pi / 2 := by
    simp only [one_div]; rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rwa [e] at this

/-- `t/(1 + t²) - 1/(1 + t)`. -/
private theorem diff_bd {t : ℝ} (ht : 0 < t) : |t / (1 + t ^ 2) - 1 / (1 + t)| ≤ 1 / (1 + t ^ 2) := by
  have := den_pos t
  have e : t / (1 + t ^ 2) - 1 / (1 + t) = 1 / (1 + t ^ 2) * ((t - 1) / (1 + t)) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + t ^ 2))]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [abs_div, abs_of_pos (by linarith only [ht] : 0 < 1 + t), div_le_one (by linarith only [ht]), abs_le]
  constructor <;> linarith only [ht]

private theorem diff_int : ∫ t in Ioi (0 : ℝ), (t / (1 + t ^ 2) - 1 / (1 + t)) = 0 := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2) / 2 - Real.log (1 + t)) (t / (1 + t ^ 2) - 1 / (1 + t)) t := by
    intro t ht
    have ht : 0 ≤ t := ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    refine (((h1.log (den_pos t).ne').div_const 2).sub (h2.log (by positivity))).congr_deriv ?_
    have := (den_pos t).ne'
    field_simp
  have hi : IntegrableOn (fun t : ℝ => t / (1 + t ^ 2) - 1 / (1 + t)) (Ioi 0) := by
    refine Integrable.mono' inv_int ((b1.1.sub bE.1).aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => diff_bd ht)
  have hl : Tendsto (fun t : ℝ => Real.log (1 + t ^ 2) / 2 - Real.log (1 + t)) atTop (𝓝 0) := by
    have e : ∀ᶠ t : ℝ in atTop, Real.log ((1 + (1 / t) ^ 2) / (1 + 1 / t) ^ 2) / 2 = Real.log (1 + t ^ 2) / 2 - Real.log (1 + t) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have : (1 + (1 / t) ^ 2) / (1 + 1 / t) ^ 2 = (1 + t ^ 2) / (1 + t) ^ 2 := by field_simp; ring
      rw [this, Real.log_div (den_pos t).ne' (by positivity), Real.log_pow]; push_cast; ring
    refine Tendsto.congr' e ?_
    have h1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.log ((1 + s ^ 2) / (1 + s) ^ 2) / 2) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => Real.log ((1 + s ^ 2) / (1 + s) ^ 2) / 2) 0 := by
        refine ContinuousAt.div_const (ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num)) 2
      simpa using this.tendsto
    exact h2.comp h1
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
  simpa using this

/-- `g(x) + ln x → -γ`. -/
private theorem g_at0 : Tendsto (fun x => gR x + Real.log x) (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h1 : Tendsto (lap fun t => t / (1 + t ^ 2) - 1 / (1 + t)) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), (t / (1 + t ^ 2) - 1 / (1 + t)))) :=
    lap_at0 (b1.1.sub bE.1) (fun t ht => diff_bd ht)
  rw [diff_int] at h1
  have hbin : Tendsto (fun x : ℝ => binR (-x)) (𝓝[>] 0) (𝓝 0) := by
    have := ((hasDerivAt_binR (-0)).continuousAt.comp (x := 0) (f := fun x : ℝ => -x) continuous_neg.continuousAt).tendsto
    simp only [Function.comp_def, neg_zero, binR_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun x : ℝ => Real.exp x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlog := log_small (φ := fun x => 1 - Real.exp x) (c := 2) (fun x h0 h1 => by
    have k := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_pos h0])
    rwa [abs_sub_comm, abs_of_pos h0] at k)
  have h2 : Tendsto (fun x => lap (fun t => t / (1 + t ^ 2) - 1 / (1 + t)) x + (Real.exp x * (cR - binR (-x)) + (1 - Real.exp x) * Real.log x))
      (𝓝[>] 0) (𝓝 (0 + (1 * (cR - 0) + 0))) := h1.add ((hexp.mul (tendsto_const_nhds.sub hbin)).add hlog)
  rw [zero_add, one_mul, sub_zero, add_zero, cR_eq_gamma] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  have e1 : lap (fun t => t / (1 + t ^ 2) - 1 / (1 + t)) x = gR x - lap (fun t => 1 / (1 + t)) x := by
    unfold gR lap
    rw [← integral_sub (lap_int b1 hx) (lap_int bE hx)]
    exact integral_congr_ae (Eventually.of_forall fun t => sub_mul _ _ _)
  have e2 := cR_eq hx
  rw [← cR_eq_gamma] at *
  rw [e1, lap_e1 hx, ← e2]; ring

/-! ## `Si` and `Ci` by `f` and `g` -/

private theorem ds_cont {φ : ℝ → ℝ} (h : Differentiable ℝ φ) : Continuous (dslope φ 0) := by
  rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
  exact ⟨h.continuous.continuousOn, h 0⟩

private theorem ds_int {φ ψ : ℝ → ℝ} (hψ : ∀ t, t ≠ 0 → ψ t = dslope φ 0 t) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, ψ t = ∫ t in (0 : ℝ)..x, dslope φ 0 t := by
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [this] with t ht _ using hψ t ht

private theorem ds_deriv {φ : ℝ → ℝ} (h : Differentiable ℝ φ) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, dslope φ 0 t) (dslope φ 0 x) x :=
  intervalIntegral.integral_hasDerivAt_right ((ds_cont h).intervalIntegrable 0 x)
    ((ds_cont h).stronglyMeasurableAtFilter _ _) (ds_cont h).continuousAt

private theorem ds_at0 {φ : ℝ → ℝ} (h : Differentiable ℝ φ) :
    Tendsto (fun x => ∫ t in (0 : ℝ)..x, dslope φ 0 t) (𝓝[>] 0) (𝓝 0) := by
  have := (ds_deriv h 0).continuousAt.tendsto
  rw [intervalIntegral.integral_same] at this
  exact this.mono_left nhdsWithin_le_nhds

private theorem ds_sin {t : ℝ} (ht : t ≠ 0) : Real.sin t / t = dslope Real.sin 0 t := by
  rw [dslope_of_ne _ ht, slope_def_field, Real.sin_zero, sub_zero, sub_zero]

private theorem ds_cos {t : ℝ} (ht : t ≠ 0) : (Real.cos t - 1) / t = dslope Real.cos 0 t := by
  rw [dslope_of_ne _ ht, slope_def_field, Real.cos_zero, sub_zero]

theorem hasDerivAt_siR {x : ℝ} (hx : 0 < x) : HasDerivAt siR (Real.sin x / x) x := by
  have e : siR = fun x => ∫ t in (0 : ℝ)..x, dslope Real.sin 0 t := funext fun x => ds_int (fun t ht => ds_sin ht) x
  rw [e, ds_sin hx.ne']; exact ds_deriv Real.differentiable_sin x

theorem hasDerivAt_ciR {x : ℝ} (hx : 0 < x) : HasDerivAt ciR (Real.cos x / x) x := by
  have e : ciR = fun x => Real.eulerMascheroniConstant + Real.log x + ∫ t in (0 : ℝ)..x, dslope Real.cos 0 t :=
    funext fun x => by unfold ciR; rw [ds_int fun _ ht => ds_cos ht]
  rw [e]
  refine (((Real.hasDerivAt_log hx.ne').const_add _).add (ds_deriv Real.differentiable_cos x)).congr_deriv ?_
  rw [← ds_cos hx.ne']; field_simp; ring

theorem siR_at0 : Tendsto siR (𝓝[>] 0) (𝓝 0) :=
  (ds_at0 Real.differentiable_sin).congr fun x => (ds_int (fun _ ht => ds_sin ht) x).symm

/-- `Ci(x) - ln x → γ`. -/
theorem ciR_at0 : Tendsto (fun x => ciR x - Real.log x) (𝓝[>] 0) (𝓝 Real.eulerMascheroniConstant) := by
  have := (ds_at0 Real.differentiable_cos).const_add Real.eulerMascheroniConstant
  rw [add_zero] at this
  refine this.congr fun x => ?_
  unfold ciR; rw [ds_int fun _ ht => ds_cos ht]; ring

private theorem sin_at0 : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
  simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
private theorem cos_at0 : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
  simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **`Si` by the auxiliary functions.** -/
theorem siR_eq_aux {x : ℝ} (hx : 0 < x) : siR x = Real.pi / 2 - fR x * Real.cos x - gR x * Real.sin x := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => siR t - (Real.pi / 2 - fR t * Real.cos t - gR t * Real.sin t)) 0 t := by
    intro t ht
    refine ((hasDerivAt_siR ht).sub ((((hasDerivAt_fR ht).mul (Real.hasDerivAt_cos t)).const_sub _).sub
      ((hasDerivAt_gR ht).mul (Real.hasDerivAt_sin t)))).congr_deriv ?_
    ring
  have hl : Tendsto (fun t => siR t - (Real.pi / 2 - fR t * Real.cos t - ((gR t + Real.log t) * Real.sin t - Real.sin t * Real.log t)))
      (𝓝[>] 0) (𝓝 (0 - (Real.pi / 2 - Real.pi / 2 * 1 - (-Real.eulerMascheroniConstant * 0 - 0)))) :=
    siR_at0.sub ((tendsto_const_nhds.sub (f_at0.mul cos_at0)).sub ((g_at0.mul sin_at0).sub
      (log_small (c := 1) fun x h0 _ => by rw [one_mul]; exact (Real.abs_sin_le_abs).trans (abs_of_pos h0).le)))
  rw [show (0 - (Real.pi / 2 - Real.pi / 2 * 1 - (-Real.eulerMascheroniConstant * 0 - 0)) : ℝ) = 0 by ring] at hl
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [const_of hd hx ht]; ring

/-- **`Ci` by the auxiliary functions.** -/
theorem ciR_eq_aux {x : ℝ} (hx : 0 < x) : ciR x = fR x * Real.sin x - gR x * Real.cos x := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => ciR t - (fR t * Real.sin t - gR t * Real.cos t)) 0 t := by
    intro t ht
    refine ((hasDerivAt_ciR ht).sub (((hasDerivAt_fR ht).mul (Real.hasDerivAt_sin t)).sub
      ((hasDerivAt_gR ht).mul (Real.hasDerivAt_cos t)))).congr_deriv ?_
    ring
  have hc : Tendsto (fun x => (1 - Real.cos x) * Real.log x) (𝓝[>] 0) (𝓝 0) := log_small (c := 1) fun x h0 h1 => by
    have k1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have k2 := Real.cos_le_one x
    rw [abs_of_nonneg (by linarith only [k2])]
    have : x ^ 2 ≤ x := by rw [sq]; exact mul_le_of_le_one_left h0.le h1
    linarith only [k1, this, h0]
  have hl : Tendsto (fun t => (ciR t - Real.log t) - (fR t * Real.sin t - (gR t + Real.log t) * Real.cos t) + (1 - Real.cos t) * Real.log t)
      (𝓝[>] 0) (𝓝 (Real.eulerMascheroniConstant - (Real.pi / 2 * 0 - -Real.eulerMascheroniConstant * 1) + 0)) :=
    (ciR_at0.sub ((f_at0.mul sin_at0).sub (g_at0.mul cos_at0))).add hc
  rw [show (Real.eulerMascheroniConstant - (Real.pi / 2 * 0 - -Real.eulerMascheroniConstant * 1) + 0 : ℝ) = 0 by ring] at hl
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [const_of hd hx ht]; ring

/-! ## The series -/

/-- The coefficient of `t^m/m!` in `cos t` (`e`) or `sin t`. -/
def trC (e : Bool) (m : ℕ) : ℤ :=
  if m % 4 = (if e then 0 else 1) then 1 else if m % 4 = (if e then 2 else 3) then -1 else 0

/-- `Ci` (`e`) or `Si`. -/
noncomputable def trR (e : Bool) (x : ℝ) : ℝ := if e then ciR x else siR x

private noncomputable def trF (e : Bool) (t : ℝ) : ℝ := if e then Real.cos t else Real.sin t

private theorem I_pow (m : ℕ) : Complex.I ^ m = (trC true m : ℂ) + trC false m * Complex.I := by
  have h : Complex.I ^ m = Complex.I ^ (m % 4) := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [h]
  unfold trC
  interval_cases m % 4 <;> simp [pow_succ]

/-- Taylor's sums of the sine and the cosine. -/
private theorem taylor (e : Bool) (t : ℝ) (n : ℕ) :
    |trF e t - ∑ m ∈ Finset.range n, (trC e m : ℝ) * (t ^ m / m.factorial)| ≤ |t| ^ n / n.factorial * Real.exp |t| := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (t * Complex.I) n
  have h2 := Mathri.Real.abs_exp_sub_sum_le |t| n
  have hn : ‖(t : ℂ) * Complex.I‖ = |t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hn] at h
  rw [abs_abs] at h2
  have h3 := h.trans ((le_abs_self _).trans h2)
  have key : Complex.exp (t * Complex.I) - ∑ m ∈ Finset.range n, (t * Complex.I) ^ m / (m.factorial : ℂ) =
      ((trF true t - ∑ m ∈ Finset.range n, (trC true m : ℝ) * (t ^ m / m.factorial) : ℝ) : ℂ) +
        ((trF false t - ∑ m ∈ Finset.range n, (trC false m : ℝ) * (t ^ m / m.factorial) : ℝ) : ℂ) * Complex.I := by
    have e1 : ∑ m ∈ Finset.range n, (t * Complex.I) ^ m / (m.factorial : ℂ) =
        ∑ m ∈ Finset.range n, ((trC true m : ℂ) * (t ^ m / m.factorial)) + (∑ m ∈ Finset.range n, ((trC false m : ℂ) * (t ^ m / m.factorial))) * Complex.I := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, I_pow]; ring
    rw [e1, Complex.exp_mul_I]
    unfold trF
    push_cast
    simp only [ite_true]
    push_cast; ring
  rw [key] at h3
  cases e
  · refine le_trans ?_ h3
    have := Complex.abs_im_le_norm (((trF true t - ∑ m ∈ Finset.range n, (trC true m : ℝ) * (t ^ m / m.factorial) : ℝ) : ℂ) +
        ((trF false t - ∑ m ∈ Finset.range n, (trC false m : ℝ) * (t ^ m / m.factorial) : ℝ) : ℂ) * Complex.I)
    rwa [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at this
  · refine le_trans ?_ h3
    have := Complex.abs_re_le_norm (((trF true t - ∑ m ∈ Finset.range n, (trC true m : ℝ) * (t ^ m / m.factorial) : ℝ) : ℂ) +
        ((trF false t - ∑ m ∈ Finset.range n, (trC false m : ℝ) * (t ^ m / m.factorial) : ℝ) : ℂ) * Complex.I)
    rwa [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at this

private theorem trF_diff (e : Bool) : Differentiable ℝ (trF e) := by
  cases e
  · exact Real.differentiable_sin
  · exact Real.differentiable_cos

/-- `Si` and `Ci` but for the logarithm. -/
private theorem trR_eq (e : Bool) (x : ℝ) : trR e x - (if e then Real.eulerMascheroniConstant + Real.log x else 0) =
    ∫ t in (0 : ℝ)..x, dslope (trF e) 0 t := by
  cases e
  · exact (sub_zero _).trans (ds_int (φ := Real.sin) (fun _ ht => ds_sin ht) x)
  · have := ds_int (φ := Real.cos) (fun _ ht => ds_cos ht) x
    exact (add_sub_cancel_left _ _).trans this

open Mathri.Special.Expint (binC) in
/-- **The series.** -/
theorem tr_series (e : Bool) {n : ℕ} {X ε : ℝ} (hε : X ^ n / (n + 1).factorial * Real.exp X ≤ ε) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) :
    |trR e x - (if e then Real.eulerMascheroniConstant + Real.log x else 0) -
      ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (binC k * x ^ (k + 1))| ≤ ε * x := by
  rw [trR_eq]
  have hd2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * ((binC k : ℝ) * s ^ (k + 1)))
      (∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (s ^ k / ((k + 1).factorial : ℝ))) s := by
    intro s
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine (((hasDerivAt_pow (k + 1) s).const_mul (binC k : ℝ)).const_mul (trC e (k + 1) : ℝ)).congr_deriv ?_
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    unfold binC; push_cast; field_simp
  refine Mathri.Special.Shi.barrier
    (D := fun x => (∫ t in (0 : ℝ)..x, dslope (trF e) 0 t) - ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * ((binC k : ℝ) * x ^ (k + 1)))
    (D' := fun t => dslope (trF e) 0 t - ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (t ^ k / ((k + 1).factorial : ℝ)))
    (B := fun t => ε * t) (B' := fun _ => ε) h0
    (fun t _ => (ds_deriv (trF_diff e) t).sub (hd2 t))
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul ε) (fun t ht => ?_)
    (by simp)
  have ht0 : 0 < t := ht.1
  have habs : |t| = t := abs_of_pos ht0
  have h := taylor e t (n + 1)
  have z0 : trF e 0 = trC e 0 := by cases e <;> simp [trF, trC]
  rw [habs, Finset.sum_range_succ'] at h
  rw [dslope_of_ne _ ht0.ne', slope_def_field, sub_zero, z0]
  have e : (trF e t - trC e 0) / t - ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (t ^ k / ((k + 1).factorial : ℝ)) =
      (trF e t - (∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        (trC e 0 : ℝ) * (t ^ 0 / (Nat.factorial 0 : ℝ)))) / t := by
    have e1 : ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        t * ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (t ^ k / ((k + 1).factorial : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [e1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp; ring
  rw [e, abs_div, habs]
  refine le_trans ?_ hε
  have htX : t ≤ X := ht.2.le.trans hx
  rw [div_le_iff₀ ht0]
  refine h.trans ?_
  rw [pow_succ, mul_div_right_comm, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.2 htX) (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (ht0.le.trans htX) _) (by positivity))) ht0.le
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0.le htX _) (by positivity)

/-! ## Approximations of `f` and `g` -/

/-- A function that vanishes at infinity with a derivative below `R/x²`. -/
private theorem tail_le {U U' : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (hU : ∀ x, a ≤ x → HasDerivAt U (U' x) x)
    (hR : ∀ x, a ≤ x → |U' x| ≤ R / x ^ 2) (hl : Tendsto U atTop (𝓝 0)) : |U a| ≤ R / a := by
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ R / a + s * U a := by
    intro s hs
    have hd : ∀ x, a ≤ x → HasDerivAt (fun x => R / x + s * U x) (-R / x ^ 2 + s * U' x) x := by
      intro x hx
      have hx0 := ha.trans_le hx
      exact (((hasDerivAt_inv hx0.ne').const_mul R).congr_deriv (by rw [neg_div, mul_neg, ← div_eq_mul_inv])).add ((hU x hx).const_mul s)
    have hm : AntitoneOn (fun x => R / x + s * U x) (Ici a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx := interior_subset hx
      rw [(hd x hx).deriv]
      have h1 : s * U' x ≤ R / x ^ 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hs, one_mul]; exact hR x hx
      rw [neg_div]; linarith only [h1]
    have h2 : Tendsto (fun x => R / x + s * U x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := R).div_atTop tendsto_id).add (hl.const_mul s)
    refine le_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop a] with x hx using hm (self_mem_Ici) hx hx
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  rw [abs_le]; constructor <;> linarith only [h1, h2]

private theorem bdd_mul {D T : ℝ → ℝ} (hD : Tendsto D atTop (𝓝 0)) (hT : ∀ x, |T x| ≤ 1) :
    Tendsto (fun x => D x * T x) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_) (by simpa using hD.norm)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hT x)

/-- **Functions that nearly satisfy the equations of `f` and `g`.** -/
theorem aux_approx {A B r1 r2 : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (hA : ∀ x, a ≤ x → HasDerivAt A (-B x + r1 x) x)
    (hB : ∀ x, a ≤ x → HasDerivAt B (A x - 1 / x + r2 x) x) (hr : ∀ x, a ≤ x → |r1 x| + |r2 x| ≤ R / x ^ 2)
    (lA : Tendsto A atTop (𝓝 0)) (lB : Tendsto B atTop (𝓝 0)) : |A a - fR a| ≤ R / a ∧ |B a - gR a| ≤ R / a := by
  have key : ∀ φ : ℝ, |(A a - fR a) * Real.cos (a - φ) + (B a - gR a) * Real.sin (a - φ)| ≤ R / a := by
    intro φ
    refine tail_le (U := fun x => (A x - fR x) * Real.cos (x - φ) + (B x - gR x) * Real.sin (x - φ))
      (U' := fun x => r1 x * Real.cos (x - φ) + r2 x * Real.sin (x - φ)) ha (fun x hx => ?_) (fun x hx => ?_) ?_
    · have hx0 := ha.trans_le hx
      have hp : HasDerivAt (fun x : ℝ => x - φ) 1 x := (hasDerivAt_id x).sub_const φ
      refine ((((hA x hx).sub (hasDerivAt_fR hx0)).mul hp.cos).add (((hB x hx).sub (hasDerivAt_gR hx0)).mul hp.sin)).congr_deriv ?_
      simp only [Pi.sub_apply]; ring
    · refine le_trans (abs_add_le _ _) (le_trans (add_le_add ?_ ?_) (hr x hx))
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · have d1 : Tendsto (fun x => A x - fR x) atTop (𝓝 0) := by simpa using lA.sub fR_tendsto
      have d2 : Tendsto (fun x => B x - gR x) atTop (𝓝 0) := by simpa using lB.sub gR_tendsto
      simpa using (bdd_mul d1 fun x => Real.abs_cos_le_one (x - φ)).add (bdd_mul d2 fun x => Real.abs_sin_le_one (x - φ))
  have h1 := key a
  have h2 := key (a - Real.pi / 2)
  rw [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h1
  rw [sub_sub_cancel, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, zero_add] at h2
  exact ⟨h1, h2⟩

end Mathri.Special.SinInt
