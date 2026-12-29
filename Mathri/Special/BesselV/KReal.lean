/-
The modified Bessel function of the second kind of real order (DLMF 10.32.9), for `x > 0`:

    K_v x = ∫₀^∞ e^(-x·cosh t)·cosh(v·t) dt      (`kV`).

* `kV_nat`: the integer orders are `Mathri.Special.BesselK.kR`; `kV_neg`: `K_{-v} = K_v`; `kV_pos`; `kV_mono`: it
  increases in `|v|`;
* `kV_full`: `2·K_v x = ∫ e^(-x·cosh t + v·t) dt` over the whole line, where the rest is easier;
* `kV_rec`: `K_{v+2} = K_v + 2(v+1)/x·K_{v+1}`;
* `kV_has`: `x·K_v' = v·K_v - x·K_{v+1}`; `kV_has'`: `x·K_{v+1}' = -x·K_v - (v+1)·K_{v+1}`;
* `kV_lim`: `(x/2)^v·K_v x → Γ(v)/2` as `x → 0`, for `v > 0`.
-/
module

public import Mathri.Special.BesselK.Int
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open MeasureTheory Set Filter Topology

/-- `K_v x`, for `x > 0`. -/
noncomputable def kV (v x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (v * t)

theorem kV_nat (n : ℕ) (x : ℝ) : kV n x = BesselK.kR n x := rfl

/-- **`K_{-v} = K_v`.** -/
theorem kV_neg (v x : ℝ) : kV (-v) x = kV v x := by
  unfold kV; simp only [neg_mul, Real.cosh_neg]

/-- The integrand on the whole line. -/
private noncomputable def f (v x t : ℝ) : ℝ := Real.exp (-x * Real.cosh t + v * t)

private theorem sq_le_cosh (t : ℝ) : t ^ 2 / 2 ≤ Real.cosh t := by
  have h := Real.self_le_sinh_iff.2 (abs_nonneg (t / 2))
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : Real.sinh |t / 2| ^ 2 = Real.sinh (t / 2) ^ 2 := by
    rcases abs_choice (t / 2) with h | h <;> rw [h]
    rw [Real.sinh_neg, neg_sq]
  have h3 := Real.cosh_two_mul (t / 2)
  have h4 := Real.cosh_sq (t / 2)
  rw [sq_abs, h2] at h1
  rw [show 2 * (t / 2) = t by ring] at h3
  linarith only [h1, h3, h4]

private theorem f_cont (v x : ℝ) : Continuous (f v x) := by unfold f; fun_prop

private theorem f_int (v : ℝ) {x : ℝ} (hx : 0 < x) : Integrable (f v x) := by
  refine ((integrable_exp_neg_mul_sq (show 0 < x / 4 by positivity)).const_mul (Real.exp (v ^ 2 / x))).mono'
    (f_cont v x).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, f, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (sq_le_cosh t) hx.le
  have h2 : 0 ≤ (x / 2 * t - v) ^ 2 / x := by positivity
  have h3 : (x / 2 * t - v) ^ 2 / x = x * t ^ 2 / 4 - v * t + v ^ 2 / x := by field_simp; ring
  rw [h3] at h2
  linarith only [h1, h2]

/-- **On the whole line.** -/
theorem kV_full (v : ℝ) {x : ℝ} (hx : 0 < x) : ∫ t, Real.exp (-x * Real.cosh t + v * t) = 2 * kV v x := by
  have h1 := integral_comp_abs (f := fun t => Real.exp (-x * Real.cosh t) * Real.cosh (v * t))
  have h2 : ∀ t, Real.exp (-x * Real.cosh |t|) * Real.cosh (v * |t|) = (f v x t + f v x (-t)) / 2 := fun t => by
    rw [Real.cosh_abs, ← Real.cosh_abs (v * |t|), abs_mul, abs_abs, ← abs_mul, Real.cosh_abs, Real.cosh_eq (v * t), f, f,
      Real.cosh_neg, Real.exp_add, Real.exp_add, mul_neg]
    ring
  simp only [h2] at h1
  rw [integral_div, integral_add (f_int v hx) (f_int v hx).comp_neg, integral_neg_eq_self (f v x)] at h1
  rw [kV, ← h1]
  change ∫ t, f v x t = _
  ring

private theorem F_eq (v : ℝ) {x : ℝ} (hx : 0 < x) : ∫ t, f v x t = 2 * kV v x := kV_full v hx

private theorem shift (v x t : ℝ) (s : ℝ) : f (v + s) x t = f v x t * Real.exp (s * t) := by
  rw [f, f, ← Real.exp_add]; ring_nf

private theorem cosh_f (v x t : ℝ) : Real.cosh t * f v x t = (f (v + 1) x t + f (v + -1) x t) / 2 := by
  rw [shift v x t 1, shift v x t (-1), Real.cosh_eq, one_mul, neg_one_mul]; ring

private theorem sinh_f (v x t : ℝ) : Real.sinh t * f v x t = (f (v + 1) x t - f (v + -1) x t) / 2 := by
  rw [shift v x t 1, shift v x t (-1), Real.sinh_eq, one_mul, neg_one_mul]; ring

private theorem f_has (w x t : ℝ) :
    HasDerivAt (f w x) (-(x / 2) * f (w + 1) x t + x / 2 * f (w + -1) x t + w * f w x t) t := by
  have h := (((Real.hasDerivAt_cosh t).const_mul (-x)).add ((hasDerivAt_id t).const_mul w)).exp
  refine h.congr_deriv ?_
  have := sinh_f w x t
  rw [show Real.exp (((fun y => -x * Real.cosh y) + fun y => w * id y) t) = f w x t from rfl]
  linear_combination -x * this

/-- **The recurrence.** -/
theorem kV_rec (v : ℝ) {x : ℝ} (hx : 0 < x) : kV (v + 2) x = kV v x + 2 * (v + 1) / x * kV (v + 1) x := by
  have i1 := (f_int (v + 1 + 1) hx).const_mul (-(x / 2))
  have i2 := (f_int (v + 1 + -1) hx).const_mul (x / 2)
  have i3 := (f_int (v + 1) hx).const_mul (v + 1)
  have i12 : Integrable fun t => -(x / 2) * f (v + 1 + 1) x t + x / 2 * f (v + 1 + -1) x t := i1.add i2
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (f_has (v + 1) x) (i12.add i3) (f_int (v + 1) hx)
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, F_eq _ hx,
    F_eq _ hx, F_eq _ hx, show v + 1 + 1 = v + 2 by ring, show v + 1 + -1 = v by ring] at h
  field_simp
  linarith only [h]

private theorem kV_der (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (kV v) (-(kV (v + 1) x + kV (v + -1) x) / 2) x := by
  have hb : Integrable fun t => (f (v + 1) (x / 2) t + f (v + -1) (x / 2) t) / 2 :=
    ((f_int _ (half_pos hx)).add (f_int _ (half_pos hx))).div_const 2
  have hc : Continuous fun t => -((f (v + 1) x t + f (v + -1) x t) / 2) :=
    (((f_cont _ x).add (f_cont _ x)).div_const 2).neg
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun x t => f v x t)
    (F' := fun x t => -((f (v + 1) x t + f (v + -1) x t) / 2)) (Ioi_mem_nhds (half_lt_self hx))
    (.of_forall fun y => (f_cont v y).aestronglyMeasurable) (f_int v hx)
    hc.aestronglyMeasurable (.of_forall fun t y hy => by
      rw [norm_neg, Real.norm_eq_abs, ← cosh_f, ← cosh_f,
        abs_of_nonneg (mul_nonneg (Real.cosh_pos t).le (show 0 ≤ f v y t from (Real.exp_pos _).le))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.cosh_pos t).le
      have := mul_le_mul_of_nonneg_right (le_of_lt (mem_Ioi.1 hy)) (Real.cosh_pos t).le
      linarith only [this]) hb
    (.of_forall fun t y _ => by
      rw [← cosh_f]
      have h1 : HasDerivAt (fun y : ℝ => -y * Real.cosh t + v * t) (-1 * Real.cosh t) y :=
        ((hasDerivAt_neg y).mul_const _).add_const _
      refine h1.exp.congr_deriv ?_
      rw [f]; ring)).2
  have e : (∫ t, -((f (v + 1) x t + f (v + -1) x t) / 2)) = 2 * (-(kV (v + 1) x + kV (v + -1) x) / 2) := by
    rw [integral_neg, integral_div, integral_add (f_int _ hx) (f_int _ hx), F_eq _ hx, F_eq _ hx]; ring
  rw [e] at h
  refine ((h.div_const 2).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [F_eq v hy]; ring

/-- **The derivative**, `x·K_v' = v·K_v - x·K_{v+1}`. -/
theorem kV_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (kV v) (v / x * kV v x - kV (v + 1) x) x := by
  refine (kV_der v hx).congr_deriv ?_
  have := kV_rec (v + -1) hx
  rw [show v + -1 + 2 = v + 1 by ring, show v + -1 + 1 = v by ring] at this
  rw [this]; ring

theorem kV_has' (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (kV (v + 1)) (-kV v x - (v + 1) / x * kV (v + 1) x) x := by
  refine (kV_der (v + 1) hx).congr_deriv ?_
  rw [show v + 1 + 1 = v + 2 by ring, show v + 1 + -1 = v by ring, kV_rec v hx]; ring

theorem kV_pos (v : ℝ) {x : ℝ} (hx : 0 < x) : 0 < kV v x := by
  have h : 0 < ∫ t, f v x t := integral_pos_of_integrable_nonneg_ne_zero (x := 0) (f_cont v x) (f_int v hx)
    (fun t => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  rw [F_eq v hx] at h
  linarith only [h]

private theorem k_int (v : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * Real.cosh t) * Real.cosh (v * t)) (Ioi 0) := by
  refine (((f_int v hx).add (f_int (-v) hx)).div_const 2).integrableOn.congr (.of_forall fun t => ?_)
  simp only [Pi.add_apply, f, Real.exp_add, Real.cosh_eq (v * t), neg_mul]; ring

/-- **It increases in `|v|`.** -/
theorem kV_mono {v w : ℝ} (h : |v| ≤ |w|) {x : ℝ} (hx : 0 < x) : kV v x ≤ kV w x := by
  refine setIntegral_mono_on (k_int v hx) (k_int w hx) measurableSet_Ioi fun t _ => ?_
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg t)

/-- `Γ` on the whole line. -/
private theorem Gamma_line {v : ℝ} (hv : 0 < v) : Real.Gamma v = ∫ s, Real.exp (-Real.exp s + v * s) := by
  rw [Real.Gamma_eq_integral hv, ← integral_comp_exp]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf

private theorem g_int {v : ℝ} (hv : 0 < v) : Integrable fun s => Real.exp (-Real.exp s + v * s) := by
  refine ((integrable_comp_exp fun x : ℝ => Real.exp (-x) * x ^ (v - 1)).2 (Real.GammaIntegral_convergent hv)).congr
    (.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf

private theorem kV_pow (v : ℝ) {x : ℝ} (hx : 0 < x) :
    (x / 2) ^ v * kV v x = (∫ s, Real.exp (-Real.exp s - x ^ 2 / 4 * Real.exp (-s) + v * s)) / 2 := by
  have h := kV_full v hx
  rw [← integral_add_right_eq_self _ (-Real.log (x / 2))] at h
  have hh := half_pos hx
  have e : ∀ s : ℝ, Real.exp (-x * Real.cosh (s + -Real.log (x / 2)) + v * (s + -Real.log (x / 2))) =
      ((x / 2) ^ v)⁻¹ * Real.exp (-Real.exp s - x ^ 2 / 4 * Real.exp (-s) + v * s) := fun s => by
    rw [Real.rpow_def_of_pos hh, ← Real.exp_neg, ← Real.exp_add, Real.cosh_eq, neg_add, neg_neg, Real.exp_add s,
      Real.exp_add (-s), Real.exp_neg (Real.log _), Real.exp_log hh]
    congr 1
    field_simp; ring
  simp only [e] at h
  rw [integral_const_mul] at h
  have := (Real.rpow_pos_of_pos hh v).ne'
  rw [inv_mul_eq_iff_eq_mul₀ this] at h
  rw [h]; ring

/-- **At 0**, `(x/2)^v·K_v → Γ(v)/2`. -/
theorem kV_lim {v : ℝ} (hv : 0 < v) : Tendsto (fun x => (x / 2) ^ v * kV v x) (𝓝[>] 0) (𝓝 (Real.Gamma v / 2)) := by
  rw [Gamma_line hv]
  refine Tendsto.congr' (f₁ := fun x : ℝ => (∫ s, Real.exp (-Real.exp s - x ^ 2 / 4 * Real.exp (-s) + v * s)) / 2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (kV_pow v hx).symm
  · refine Tendsto.div_const ?_ 2
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun x => ?_)
      (.of_forall fun x => .of_forall fun s => ?_) (g_int hv) (.of_forall fun s => ?_)
    · exact (by fun_prop :
        Continuous fun s : ℝ => Real.exp (-Real.exp s - x ^ 2 / 4 * Real.exp (-s) + v * s)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.abs_exp]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ x ^ 2 / 4 * Real.exp (-s) := by positivity
      linarith only [this]
    · have h : Continuous fun x : ℝ => Real.exp (-Real.exp s - x ^ 2 / 4 * Real.exp (-s) + v * s) := by fun_prop
      have := h.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds

end Mathri.Special.BesselV
