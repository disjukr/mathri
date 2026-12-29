/-
`J_ν + i·Y_ν`, `ν ≤ 1`, at `x > 0` by the integrals `Mathri.Special.BesselJ.gF` at `w = i/(4x)`:

    J₀(x) + i·Y₀(x) = 2/(π√x)·e^(i(x - π/4))·gF 0 w
    J₁(x) + i·Y₁(x) = 2/(π√x)·e^(i(x - 3π/4))·(gF 0 w + 2w·gF 1 w)                    (`jy_eq`)

`√x·e^x·K_ν(x)` is that integral at `w = 1/(4x)` (the substitution `u = 2√x·sinh(t/2)`), and by the series of `K_ν` an
analytic function off the negative axis. Both sides are, so they agree there (`cont0`, `cont1`), in particular at `-ix`.
-/
module

public import Mathri.Special.BesselJ.Cpow
public import Mathri.Special.BesselJ.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Mathri.Special.BesselJ

open Complex MeasureTheory Set Filter Topology Mathri.Special.SqrtSer Mathri.Special.BesselI Mathri.Special.BesselK
  Mathri.Special.Laplace

/-! ## The integral on the real axis -/

private noncomputable def q (t : ℝ) : ℝ := Real.sinh (t / 2) ^ 2

private theorem q_eq (t : ℝ) : q t = (Real.cosh t - 1) / 2 := by
  have h3 := Real.cosh_two_mul (t / 2)
  have h4 := Real.cosh_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h3
  rw [q]; linarith only [h3, h4]

private theorem root_eq (t : ℝ) : √(1 + q t) = Real.cosh (t / 2) := by
  rw [q, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]

private theorem m_eq {x : ℝ} (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), q t ^ k * Real.exp (-(2 * x * q t)) = lapK 0 k x / 2 ^ k := by
  rw [lapK, mom, ← integral_div]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, mul_one]
  rw [q_eq, div_pow, show -(2 * x * ((Real.cosh t - 1) / 2)) = -x * (Real.cosh t - 1) by ring]; ring

private theorem m_int {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t => q t ^ k * Real.exp (-(2 * x * q t))) (Ioi 0) := by
  refine (((lapK_ok0 (half_pos hx)).integrable (half_lt_self hx) k).const_mul (1 / 2 ^ k)).congr (.of_forall fun t => ?_)
  simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, mul_one]
  rw [q_eq, div_pow, show -(2 * x * ((Real.cosh t - 1) / 2)) = -x * (Real.cosh t - 1) by ring]; ring

private noncomputable def g (x : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (u ^ 2 / (4 * x)) ^ i * (√(1 + u ^ 2 / (4 * x)))⁻¹ * Real.exp (-(u ^ 2 / 2))

private theorem g_cont {x : ℝ} (hx : 0 < x) (i : ℕ) : Continuous (g x i) := by
  unfold g
  refine (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun u => ?_)).mul (by fun_prop)
  exact (Real.sqrt_pos.2 (by positivity)).ne'

private theorem g_int {x : ℝ} (hx : 0 < x) (i : ℕ) : IntegrableOn (g x i) (Ioi 0) := by
  refine ((gM_int (2 * i)).const_mul (1 / (4 * x) ^ i)).mono' (g_cont hx i).aestronglyMeasurable (.of_forall fun u => ?_)
  have h1 : 1 ≤ √(1 + u ^ 2 / (4 * x)) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
  have h2 : 0 ≤ (u ^ 2 / (4 * x)) ^ i := by positivity
  have h3 := (Real.exp_pos (-(u ^ 2 / 2))).le
  rw [g, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h2 (inv_le_one_of_one_le₀ h1)) h3).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul]; ring

private theorem subst_u {x : ℝ} (hx : 0 < x) (i : ℕ) : √x * (lapK 0 i x / 2 ^ i) = ∫ u in Ioi (0 : ℝ), g x i u := by
  have hs := Real.sqrt_pos.2 hx
  have hsq := Real.sq_sqrt hx.le
  let f : ℝ → ℝ := fun t => 2 * √x * Real.sinh (t / 2)
  have hf : ∀ t, HasDerivAt f (√x * Real.cosh (t / 2)) t := fun t =>
    ((((hasDerivAt_id t).div_const 2).sinh).const_mul (2 * √x)).congr_deriv (by simp only [id]; ring)
  have e : ∀ t, (g x i ∘ f) t * (√x * Real.cosh (t / 2)) = √x * (q t ^ i * Real.exp (-(2 * x * q t))) := fun t => by
    have h1 : f t ^ 2 = 4 * x * q t := by simp only [f, q]; rw [mul_pow, mul_pow, hsq]; ring
    have h2 := (Real.cosh_pos (t / 2)).ne'
    simp only [Function.comp, g]
    rw [h1, mul_div_cancel_left₀ _ (by positivity : 4 * x ≠ 0), root_eq, show 4 * x * q t / 2 = 2 * x * q t by ring]
    field_simp
  have hft : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun t => √x * t) ?_ (tendsto_id.const_mul_atTop hs)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := Real.self_le_sinh_iff.2 (by linarith only [ht] : 0 ≤ t / 2)
    have := mul_le_mul_of_nonneg_left this hs.le
    simp only [f]; linarith only [this]
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hsub : f '' Ici 0 ⊆ Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have := Real.sinh_nonneg_iff.2 (by linarith only [mem_Ici.1 ht] : 0 ≤ t / 2)
    simp only [f, mem_Ici]; positivity
  have h := integral_comp_mul_deriv_Ioi (f := f) (f' := fun t => √x * Real.cosh (t / 2))
    (g := g x i) (a := 0) hcf.continuousOn hft
    (fun t _ => (hf t).hasDerivWithinAt) (g_cont hx i).continuousOn
    (((integrableOn_Ici_iff_integrableOn_Ioi).2 (g_int hx i)).mono_set hsub)
    (((integrableOn_Ici_iff_integrableOn_Ioi).2 ((m_int hx i).const_mul (√x))).congr
      (.of_forall fun t => (e t).symm))
  have f0 : f 0 = 0 := by simp [f]
  rw [f0, setIntegral_congr_fun measurableSet_Ioi (fun t _ => e t), integral_const_mul, m_eq] at h
  exact h

private theorem gF_real {x : ℝ} (hx : 0 < x) (i : ℕ) :
    (1 / (4 * x : ℂ)) ^ i * gF i (1 / (4 * x)) = ((√x * (lapK 0 i x / 2 ^ i) : ℝ) : ℂ) := by
  rw [subst_u hx, gF, ← integral_const_mul]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
  refine integral_congr_ae (.of_forall fun u => ?_)
  have h0 : (0 : ℝ) ≤ 1 + u ^ 2 / (4 * x) := by positivity
  have e : (1 : ℂ) + 1 / (4 * x) * ((u ^ 2 : ℝ) : ℂ) = ((1 + u ^ 2 / (4 * x) : ℝ) : ℂ) := by push_cast; ring
  change _ = ((g x i u : ℝ) : ℂ)
  simp only [g]
  rw [e, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0, Real.rpow_neg h0, ← Real.sqrt_eq_rpow]
  rw [pow_mul, div_pow]; push_cast; ring_nf; rw [show (4 : ℂ)⁻¹ = 1 / 4 by norm_num]; ring

/-! ## The series -/

/-- `Σ a_k·s^k` at a complex `s`. -/
noncomputable def Ec (a : ℕ → ℝ) (s : ℂ) : ℂ := ∑' k : ℕ, (a k : ℂ) * s ^ k

theorem Ec_ofReal (a : ℕ → ℝ) (s : ℝ) : Ec a s = E a s := by
  rw [Ec, E, ofReal_tsum]; exact tsum_congr fun k => by push_cast; rfl

theorem Ec_diff {a : ℕ → ℝ} (h : Small a) : Differentiable ℂ (Ec a) := fun s => by
  have k := differentiableOn_tsum_of_summable_norm (F := fun k (s : ℂ) => (a k : ℂ) * s ^ k) (U := Metric.ball 0 (‖s‖ + 1))
    (Real.summable_pow_div_factorial (‖s‖ + 1)) (fun k => by fun_prop) Metric.isOpen_ball fun k w hw => by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw.le k) (h k) (abs_nonneg _) (by positivity)
  exact (k s (by rw [mem_ball_zero_iff]; linarith only [])).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith only []))

private theorem eq_on {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane) (hg : DifferentiableOn ℂ h slitPlane)
    (e : ∀ x : ℝ, 0 < x → f x = h x) {z : ℂ} (hz : z ∈ slitPlane) : f z = h z := by
  refine (hf.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected one_mem_slitPlane ?_ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (ofReal_eq_one.1 h)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with x hx using e x hx

private theorem w_diff (i : ℕ) : DifferentiableOn ℂ (fun z => gF i (1 / (4 * z))) slitPlane := by
  refine (gF_diff i).comp ?_ fun z hz => ?_
  · exact (differentiableOn_const _).div (by fun_prop) fun z hz => mul_ne_zero (by norm_num) (slitPlane_ne_zero hz)
  · have h4 : 4 * z ≠ 0 := mul_ne_zero (by norm_num) (slitPlane_ne_zero hz)
    have hn := normSq_pos.2 h4
    rw [mem_slitPlane_iff] at hz ⊢
    rw [one_div, inv_re, inv_im]
    rcases hz with h | h
    · left; exact div_pos (by simpa using h) hn
    · right; exact div_ne_zero (by simpa using h) hn.ne'

private theorem ro_diff : DifferentiableOn ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ) * exp z) slitPlane := fun z hz =>
  (((hasDerivAt_id z).cpow_const (c := (1 / 2 : ℂ)) hz).differentiableAt.mul differentiable_exp.differentiableAt).differentiableWithinAt

private theorem ro_real {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ (1 / 2 : ℂ) * exp x = ((√x * Real.exp x : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hx.le, ← Real.sqrt_eq_rpow]; push_cast; rfl

private theorem sq_real (x : ℝ) : (x : ℂ) ^ 2 / 4 = ((x ^ 2 / 4 : ℝ) : ℂ) := by push_cast; rfl

private theorem sq_diff {a : ℕ → ℝ} (h : Small a) : DifferentiableOn ℂ (fun z : ℂ => Ec a (z ^ 2 / 4)) slitPlane :=
  ((Ec_diff h).comp (by fun_prop : Differentiable ℂ fun z : ℂ => z ^ 2 / 4)).differentiableOn

private theorem log_diff : DifferentiableOn ℂ log slitPlane := fun _ hz => (differentiableAt_log hz).differentiableWithinAt

theorem cont0 {z : ℂ} (hz : z ∈ slitPlane) : gF 0 (1 / (4 * z)) =
    z ^ (1 / 2 : ℂ) * exp z * ((gK - log z) * Ec (ic 0) (z ^ 2 / 4) + Ec tc (z ^ 2 / 4)) := by
  refine eq_on (w_diff 0) (ro_diff.mul ((((differentiableOn_const _).sub log_diff).mul (sq_diff (ic_small 0))).add
    (sq_diff tc_small))) (fun x hx => ?_) hz
  have h := gF_real hx 0
  rw [pow_zero, one_mul, pow_zero, div_one] at h
  have h2 := kR_zero_eq hx
  have h3 : lapK 0 0 x = Real.exp x * kR 0 x := by
    rw [kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  rw [h, ro_real hx, sq_real, Ec_ofReal, Ec_ofReal, ← ofReal_log hx.le, h3, h2]
  push_cast; ring

theorem cont1 {z : ℂ} (hz : z ∈ slitPlane) : z * gF 0 (1 / (4 * z)) + gF 1 (1 / (4 * z)) / 2 =
    z ^ (1 / 2 : ℂ) * exp z * (Ec (ic 0) (z ^ 2 / 4) +
      2 * (z ^ 2 / 4) * ((log z - gK) * Ec (ic 1) (z ^ 2 / 4) - Ec (der tc) (z ^ 2 / 4))) := by
  refine eq_on ((differentiableOn_id.mul (w_diff 0)).add ((w_diff 1).div_const 2)) (ro_diff.mul ((sq_diff (ic_small 0)).add
    ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 2 * (z ^ 2 / 4)) slitPlane).mul
      (((log_diff.sub (differentiableOn_const _)).mul (sq_diff (ic_small 1))).sub (sq_diff tc_small.der)))))
    (fun x hx => ?_) hz
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := gF_real hx 0
  have h' := gF_real hx 1
  rw [pow_zero, one_mul, pow_zero, div_one] at h
  rw [pow_one, pow_one] at h'
  have h'' : gF 1 (1 / (4 * (x : ℂ))) / 2 = x * ((√x * lapK 0 1 x : ℝ) : ℂ) := by
    have e : gF 1 (1 / (4 * (x : ℂ))) = 4 * x * (1 / (4 * x) * gF 1 (1 / (4 * x))) := by field_simp
    rw [e, h']; push_cast; ring
  have h2 := kR_one_eq hx
  have h3 : lapK 0 0 x + lapK 0 1 x = Real.exp x * kR 1 x := by
    rw [kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, lapK_one hx]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id]
  rw [h, h'', ro_real hx, sq_real, Ec_ofReal, Ec_ofReal, Ec_ofReal, ← ofReal_log hx.le]
  have h4 : x * (√x * lapK 0 0 x) + x * (√x * lapK 0 1 x) = √x * Real.exp x * (x * kR 1 x) := by
    linear_combination (x * √x) * h3
  rw [h2] at h4
  exact_mod_cast h4

/-! ## At `-ix` -/

private theorem slit_x {x : ℝ} (hx : 0 < x) : -I * (x : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hx.ne'

private theorem log_x {x : ℝ} (hx : 0 < x) : log (-I * x) = Real.log x - Real.pi / 2 * I := by
  rw [mul_comm, log_ofReal_mul hx (by simp), log_neg_I]; ring

private theorem root_x {x : ℝ} (hx : 0 < x) : (-I * (x : ℂ)) ^ (1 / 2 : ℂ) = √x * exp (-(Real.pi / 4) * I) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero (by simp) hx'), log_x hx, sub_mul, sub_eq_add_neg, exp_add, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hx]
  push_cast; congr 2; ring

private theorem w_x {x : ℝ} (hx : 0 < x) : 1 / (4 * (-I * (x : ℂ))) = I * ((1 / (4 * x) : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have := I_mul_I
  push_cast; field_simp; linear_combination -this

private theorem s_x (x : ℝ) : (-I * (x : ℂ)) ^ 2 / 4 = ((-(x ^ 2 / 4) : ℝ) : ℂ) := by
  rw [mul_pow, neg_sq, I_sq]; push_cast; ring

/-- The integral of order `ν`. -/
noncomputable def hF (ν : ℕ) (x : ℝ) : ℂ :=
  if ν = 0 then gF 0 (I * ((1 / (4 * x) : ℝ) : ℂ))
  else gF 0 (I * ((1 / (4 * x) : ℝ) : ℂ)) + 2 * (I * ((1 / (4 * x) : ℝ) : ℂ)) * gF 1 (I * ((1 / (4 * x) : ℝ) : ℂ))

/-- **`J + iY` by the integrals.** -/
theorem jy_eq {ν : ℕ} (hν : ν ≤ 1) {x : ℝ} (hx : 0 < x) : (jR ν x : ℂ) + yR ν x * I =
    2 / (Real.pi * √x) * exp ((x - (2 * ν + 1) * Real.pi / 4 : ℝ) * I) * hF ν x := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hs : (√x : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hI := I_mul_I
  -- the exponentials cancel
  have he : exp ((x - Real.pi / 4 : ℝ) * I) * (exp (-(Real.pi / 4) * I) * exp (-I * x)) = -I := by
    rw [← exp_add, ← exp_add, show ((x - Real.pi / 4 : ℝ) : ℂ) * I + (-(Real.pi / 4) * I + -I * x) = -(Real.pi / 2 * I) by
      push_cast; ring, exp_neg, exp_pi_div_two_mul_I, inv_I]
  interval_cases ν
  · have h := cont0 (slit_x hx)
    rw [w_x hx, s_x, Ec_ofReal, Ec_ofReal, log_x hx, root_x hx, ← jR_zero] at h
    rw [hF, ite_eq_left rfl, h, yR_zero hx, Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [show 2 / (Real.pi * √x : ℂ) * exp ((x - Real.pi / 4 : ℝ) * I) * (√x * exp (-(Real.pi / 4) * I) * exp (-I * x) *
        ((gK - (Real.log x - Real.pi / 2 * I)) * (jR 0 x : ℂ) + (E tc (-(x ^ 2 / 4)) : ℂ))) =
      2 / Real.pi * (exp ((x - Real.pi / 4 : ℝ) * I) * (exp (-(Real.pi / 4) * I) * exp (-I * x))) *
        ((gK - (Real.log x - Real.pi / 2 * I)) * (jR 0 x : ℂ) + (E tc (-(x ^ 2 / 4)) : ℂ)) by field_simp, he]
    push_cast; field_simp; linear_combination ((Real.pi : ℂ) * jR 0 x) * hI
  · have h := cont1 (slit_x hx)
    rw [w_x hx, s_x, Ec_ofReal, Ec_ofReal, Ec_ofReal, log_x hx, root_x hx, ← jR_zero] at h
    have e1 : (jR 1 x : ℂ) = x / 2 * E (ic 1) (-(x ^ 2 / 4)) := by rw [jR_one]; push_cast; rfl
    have hF1 : hF 1 x = I / x * (-I * x * gF 0 (I * ((1 / (4 * x) : ℝ) : ℂ)) + gF 1 (I * ((1 / (4 * x) : ℝ) : ℂ)) / 2) := by
      rw [hF, ite_eq_right one_ne_zero]
      generalize gF 0 _ = A
      generalize gF 1 _ = C
      push_cast; field_simp; linear_combination (8 * x * A) * hI
    have he' : exp ((x - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 : ℝ) * I) = -I * exp ((x - Real.pi / 4 : ℝ) * I) := by
      rw [show ((x - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 : ℝ) : ℂ) * I = -(Real.pi / 2 * I) + ((x - Real.pi / 4 : ℝ) : ℂ) * I by
        push_cast; ring, exp_add, exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [hF1, h, yR_one hx, he']
    set V : ℂ := (jR 0 x : ℂ) + 2 * ((-(x ^ 2 / 4) : ℝ) : ℂ) * ((Real.log x - Real.pi / 2 * I - gK) *
      (E (ic 1) (-(x ^ 2 / 4)) : ℂ) - (E (der tc) (-(x ^ 2 / 4)) : ℂ)) with hV
    rw [show 2 / (Real.pi * √x : ℂ) * (-I * exp ((x - Real.pi / 4 : ℝ) * I)) * (I / x * (√x * exp (-(Real.pi / 4) * I) * exp (-I * x) * V)) =
      2 / Real.pi / x * (-(I * I)) * (exp ((x - Real.pi / 4 : ℝ) * I) * (exp (-(Real.pi / 4) * I) * exp (-I * x))) * V by field_simp, he, hI, hV]
    push_cast; rw [e1]; field_simp; ring_nf; simp only [I_sq]; ring

end Mathri.Special.BesselJ
