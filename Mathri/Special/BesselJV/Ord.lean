/-
`Y_v x` is continuous in the order at the integers `n ≥ 0` (`yV_lim`): what holds next to an integer holds at it. The quotient
`(cos(πv)·J_v - J_{-v})/sin(πv)` tends to the quotient of the derivatives in `v`; these are the series with `d/dv 1/Γ(v+k+1)` (`gE_dv`, from
the entire function `1/Γ`), so the limits at 0 and 1 are the series of `Y₀` and `Y₁`, and the recurrence gives the others.
-/
module

public import Mathri.Special.BesselJV.Real
import Mathri.Special.BesselN.Order
import Mathri.Special.BesselN.Rec
import Mathri.Special.BesselJ.Euler
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Filter Topology Mathri.Special.BesselN Mathri.Special.BesselV Mathri.Special.BesselJ Mathri.Special.BesselI Mathri.Special.BesselK

private theorem rg_bound : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 2, ‖(Complex.Gamma (w + k + 1))⁻¹‖ ≤ C := by
  have c : ∀ k : ℕ, ∃ C : ℝ, ∀ w ∈ Metric.closedBall (0 : ℂ) 2, ‖(Complex.Gamma (w + k + 1))⁻¹‖ ≤ C := fun k =>
    (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn (f := fun w => (Complex.Gamma (w + k + 1))⁻¹)
      (Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)).continuousOn
  choose C hC using c
  have h0 : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) 2 → ‖(Complex.Gamma (w + k + 1))⁻¹‖ ≤ C k := fun k w hw => hC k w (Metric.ball_subset_closedBall hw)
  refine ⟨1 + |C 0| + |C 1| + |C 2|, by positivity, fun k w hw => ?_⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · exact (h0 0 w hw).trans (by linarith only [le_abs_self (C 0), abs_nonneg (C 1), abs_nonneg (C 2)])
    · exact (h0 1 w hw).trans (by linarith only [le_abs_self (C 1), abs_nonneg (C 0), abs_nonneg (C 2)])
  · induction k, h using Nat.le_induction with
    | base => exact (h0 2 w hw).trans (by linarith only [le_abs_self (C 2), abs_nonneg (C 0), abs_nonneg (C 1)])
    | succ k hk ih =>
      have w2 : ‖w‖ < 2 := by simpa using hw
      have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have n1 : 1 ≤ ‖w + k + 1‖ := by
        have := norm_sub_norm_le ((k : ℂ) + 1) (-w)
        rw [norm_neg, sub_neg_eq_add, show (k : ℂ) + 1 + w = w + k + 1 by ring, show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith only [k2])] at this
        linarith only [this, w2, k2]
      have n0 : w + k + 1 ≠ 0 := norm_pos_iff.1 (by linarith only [n1])
      rw [show w + ((k + 1 : ℕ) : ℂ) + 1 = w + k + 1 + 1 by push_cast; ring, Complex.Gamma_add_one _ n0, mul_inv, norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ n1)).trans ih

/-- **The derivative of the series in the order.** -/
theorem gE_dv {v s : ℝ} (hv : |v| < 2) {δ : ℕ → ℝ} (hδ : ∀ k : ℕ, HasDerivAt (fun v : ℝ => (Real.Gamma (v + k + 1))⁻¹) (δ k) v) :
    HasDerivAt (fun v => gE v s) (∑' k : ℕ, s ^ k / k.factorial * δ k) v := by
  obtain ⟨C, C0, hC⟩ := rg_bound
  set F : ℕ → ℂ → ℂ := fun k w => (s : ℂ) ^ k / k.factorial * (Complex.Gamma (w + k + 1))⁻¹ with hF
  have dF : ∀ k, Differentiable ℂ (F k) := fun k => (Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + k + 1)).const_mul _
  have hu : Summable fun k : ℕ => |s| ^ k / k.factorial * C := (Real.summable_pow_div_factorial |s|).mul_right C
  have hle : ∀ k, ∀ w ∈ Metric.ball (0 : ℂ) 2, ‖F k w‖ ≤ |s| ^ k / k.factorial * C := fun k w hw => by
    rw [hF]; simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC k w hw) (by positivity)
  have hvU : (v : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simpa using hv
  have D := Complex.differentiableOn_tsum_of_summable_norm hu (fun k => (dF k).differentiableOn) Metric.isOpen_ball hle
  have S := Complex.hasSum_deriv_of_summable_norm hu (fun k => (dF k).differentiableOn) Metric.isOpen_ball hle hvU
  have re : ∀ (k : ℕ) (u : ℝ), (F k u).re = s ^ k / k.factorial * (Real.Gamma (u + k + 1))⁻¹ := fun k u => by
    rw [hF]; simp only
    rw [show (u : ℂ) + k + 1 = ((u + k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, ← Complex.ofReal_inv,
      show (s : ℂ) ^ k / k.factorial = ((s ^ k / k.factorial : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul, Complex.ofReal_re]
  have dk : ∀ k, (deriv (F k) v).re = s ^ k / k.factorial * δ k := fun k => by
    have a := ((dF k) v).hasDerivAt.real_of_complex
    refine a.unique ?_
    simp only [re]
    exact (hδ k).const_mul _
  have T := ((D.differentiableAt (Metric.isOpen_ball.mem_nhds hvU)).hasDerivAt).real_of_complex
  have e : (deriv (fun w => ∑' k, F k w) (v : ℂ)).re = ∑' k : ℕ, s ^ k / k.factorial * δ k := by
    rw [← S.tsum_eq, Complex.re_tsum S.summable]; exact tsum_congr dk
  rw [e] at T
  refine T.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hv] with u hu2
  have hU : (u : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simpa using hu2
  have su : Summable fun k => F k u := Summable.of_norm_bounded hu fun k => hle k _ hU
  rw [Complex.re_tsum su, gE]
  exact tsum_congr fun k => by rw [re, div_mul_eq_div_div, div_eq_mul_inv _ (Real.Gamma _)]

private theorem rg_nat (n k : ℕ) : HasDerivAt (fun v : ℝ => (Real.Gamma (v + k + 1))⁻¹)
    ((Real.eulerMascheroniConstant - harmonic (n + k)) / (n + k).factorial) (n : ℝ) := by
  have h := Real.hasDerivAt_Gamma_nat (n + k)
  have g : Real.Gamma (((n + k : ℕ) : ℝ) + 1) = (n + k).factorial := Real.Gamma_nat_eq_factorial _
  have e : ((n + k : ℕ) : ℝ) + 1 = (n : ℝ) + k + 1 := by push_cast; ring
  rw [e] at h g
  have f0 : ((n + k).factorial : ℝ) ≠ 0 := by positivity
  have i : HasDerivAt (fun v : ℝ => v + k + 1) 1 (n : ℝ) := ((hasDerivAt_id _).add_const _).add_const _
  refine ((h.comp (n : ℝ) i).inv (by simp only [Function.comp]; rw [g]; exact f0)).congr_deriv ?_
  simp only [Function.comp]; rw [g]; field_simp; ring

private noncomputable def dm (k : ℕ) : ℝ := match k with
  | 0 => 1
  | k + 1 => (Real.eulerMascheroniConstant - harmonic k) / k.factorial

private theorem rg_neg (k : ℕ) : HasDerivAt (fun v : ℝ => (Real.Gamma (v + k + 1))⁻¹) (dm k) (-1 : ℝ) := by
  cases k with
  | zero =>
    have h := rg_nat 0 0
    have i : HasDerivAt (fun v : ℝ => v + 1) 1 (-1 : ℝ) := (hasDerivAt_id _).add_const _
    simp only [Nat.cast_zero, add_zero] at h
    rw [show (0 : ℝ) = -1 + 1 by norm_num] at h
    refine ((i.mul (h.comp (-1 : ℝ) i)).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · simp only [Nat.cast_zero, add_zero, Pi.mul_apply, Function.comp]; exact inv_Gamma (v + 1)
    · simp [dm]
  | succ k =>
    have h := rg_nat 0 k
    simp only [Nat.cast_zero, zero_add] at h
    have i : HasDerivAt (fun v : ℝ => v + 1) 1 (-1 : ℝ) := (hasDerivAt_id _).add_const _
    rw [show (0 : ℝ) = -1 + 1 by norm_num] at h
    refine ((h.comp (-1 : ℝ) i).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · simp only [Function.comp]; push_cast; rw [show v + (k + 1) + 1 = v + 1 + k + 1 by ring]
    · rw [dm]; ring

private theorem jV_dv {v x : ℝ} (hx : 0 < x) (hv : |v| < 2) {δ : ℕ → ℝ} (hδ : ∀ k : ℕ, HasDerivAt (fun v : ℝ => (Real.Gamma (v + k + 1))⁻¹) (δ k) v) :
    HasDerivAt (fun v => jV v x) (Real.log (x / 2) * jV v x + (x / 2) ^ v * ∑' k : ℕ, (-(x ^ 2 / 4)) ^ k / k.factorial * δ k) v := by
  refine (((hasDerivAt_id v).const_rpow (half_pos hx)).mul (gE_dv (s := -(x ^ 2 / 4)) hv hδ)).congr_deriv ?_
  simp only [id]; rw [jV]; ring

theorem near_ni {n : ℕ} {v : ℝ} (h1 : v ≠ n) (h2 : |v - n| < 1) : NI v := fun h => h1 (by
  rw [← h, show ((round v : ℤ) : ℝ) - n = ((round v - n : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs] at h2
  have : round v - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  have : round v = n := by omega
  rw [← h, this]; rfl)

/-- The quotient at an integer. -/
private theorem quot_lim (n : ℕ) {x a b : ℝ} (ha : HasDerivAt (fun v => jV v x) a n) (hb : HasDerivAt (fun v => jV v x) b (-(n : ℝ)))
    (h0 : jV (-(n : ℝ)) x = (-1) ^ n * jV n x) : Tendsto (fun v => yV v x) (𝓝[≠] (n : ℝ)) (𝓝 ((a + (-1) ^ n * b) / Real.pi)) := by
  have cn : Real.cos (Real.pi * n) = (-1) ^ n := by rw [mul_comm]; exact Real.cos_nat_mul_pi n
  have sn : Real.sin (Real.pi * n) = 0 := by rw [mul_comm]; exact Real.sin_nat_mul_pi n
  have p : HasDerivAt (fun v : ℝ => Real.pi * v) Real.pi (n : ℝ) := ((hasDerivAt_id _).const_mul _).congr_deriv (mul_one _)
  have neg : HasDerivAt (fun v : ℝ => jV (-v) x) (-b) (n : ℝ) := (hb.comp (n : ℝ) (hasDerivAt_neg _)).congr_deriv (by ring)
  have D : HasDerivAt (fun v : ℝ => Real.cos (Real.pi * v) * jV v x - jV (-v) x) ((-1) ^ n * a + b) (n : ℝ) := by
    refine ((p.cos.mul ha).sub neg).congr_deriv ?_
    rw [sn, cn]; ring
  have S : HasDerivAt (fun v : ℝ => Real.sin (Real.pi * v)) ((-1) ^ n * Real.pi) (n : ℝ) := by
    refine p.sin.congr_deriv ?_; rw [cn]
  have o : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have o0 : ((-1 : ℝ) ^ n) ≠ 0 := by positivity
  have q := D.tendsto_slope.div S.tendsto_slope (mul_ne_zero o0 Real.pi_ne_zero)
  have e : ((-1 : ℝ) ^ n * a + b) / ((-1) ^ n * Real.pi) = (a + (-1) ^ n * b) / Real.pi := by
    rw [div_eq_div_iff (mul_ne_zero o0 Real.pi_ne_zero) Real.pi_ne_zero]; linear_combination (-(b * Real.pi)) * o
  rw [e] at q
  refine q.congr' ?_
  have near : ∀ᶠ v : ℝ in 𝓝[≠] (n : ℝ), v ≠ n ∧ |v - n| < 1 := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [near] with v hv
  have ni := near_ni hv.1 hv.2
  have v0 := sub_ne_zero.2 hv.1
  rw [Pi.div_apply, slope_def_field, slope_def_field, yV_ni ni, sn, cn, h0, sub_self, sub_zero, sub_zero, div_div_div_cancel_right₀ v0]

private theorem h_le (k m : ℕ) (h : k ≤ m) : |(harmonic k : ℝ) / m.factorial| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ harmonic k := by
    rw [← hsum_eq]; exact (hsum_bounds k).1
  have h1 : (harmonic k : ℝ) ≤ k := by rw [← hsum_eq]; exact (hsum_bounds k).2
  have f : (m : ℝ) ≤ m.factorial := by exact_mod_cast Nat.self_le_factorial m
  have hm : (k : ℝ) ≤ m := by exact_mod_cast h
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith only [h1, f, hm]

private theorem h_sum (n : ℕ) (s : ℝ) (j : ℕ → ℕ) (hj : ∀ k, j k ≤ n + k) : Summable fun k : ℕ => s ^ k / k.factorial * ((harmonic (j k) : ℝ) / (n + k).factorial) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |s|) fun k => ?_
  rw [norm_mul, norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (h_le _ _ (hj k))

private theorem split (n : ℕ) (s : ℝ) (j : ℕ → ℕ) (hj : ∀ k, j k ≤ n + k) :
    ∑' k : ℕ, s ^ k / k.factorial * ((Real.eulerMascheroniConstant - harmonic (j k)) / (n + k).factorial) =
      Real.eulerMascheroniConstant * gE n s - ∑' k : ℕ, s ^ k / k.factorial * ((harmonic (j k) : ℝ) / (n + k).factorial) := by
  have h1 := (gc_summable n s).mul_left Real.eulerMascheroniConstant
  rw [gE_eq, E, ← tsum_mul_left, ← h1.tsum_sub (h_sum n s j hj)]
  refine tsum_congr fun k => ?_
  rw [gc, show (n : ℝ) + k + 1 = ((n + k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  field_simp

private theorem yR_sum (n : ℕ) (x : ℝ) : ∑' k : ℕ, (-1) ^ k * ((harmonic k : ℝ) + (harmonic (k + n) : ℝ)) * (x / 2) ^ (2 * k + n) /
      ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) =
    (x / 2) ^ n * (∑' k : ℕ, (-(x ^ 2 / 4)) ^ k / k.factorial * ((harmonic k : ℝ) / (n + k).factorial) +
      ∑' k : ℕ, (-(x ^ 2 / 4)) ^ k / k.factorial * ((harmonic (n + k) : ℝ) / (n + k).factorial)) := by
  rw [← (h_sum n _ (fun k => k) fun k => Nat.le_add_left k n).tsum_add (h_sum n _ (fun k => n + k) fun k => le_rfl), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [pow_neg_sq, add_comm k n, pow_add]; field_simp

private theorem lim0 {x : ℝ} (hx : 0 < x) : Tendsto (fun v => yV v x) (𝓝[≠] ((0 : ℕ) : ℝ)) (𝓝 (yV (0 : ℕ) x)) := by
  have a := jV_dv hx (v := ((0 : ℕ) : ℝ)) (by simp) (rg_nat 0)
  have h := quot_lim 0 a (by rw [Nat.cast_zero, neg_zero]; rw [Nat.cast_zero] at a; exact a) (by simp)
  convert h using 2
  rw [yV_nat, yR, yR_sum 0 x, split 0 _ (fun k => 0 + k) fun k => le_rfl, ← jV_nat, Nat.cast_zero, jV, Finset.sum_range_zero]
  simp only [zero_add, Real.rpow_zero, pow_zero]
  field_simp; ring

private theorem jV_m1 {x : ℝ} (hx : 0 < x) : jV (-1) x = -jV 1 x := by
  have h := gE_rec (-1) (-(x ^ 2 / 4))
  rw [show (-1 : ℝ) + 1 = 0 by norm_num, show (-1 : ℝ) + 2 = 1 by norm_num, zero_mul, zero_add] at h
  rw [jV, jV, h, Real.rpow_neg_one, Real.rpow_one]; field_simp; ring

private theorem lim1 {x : ℝ} (hx : 0 < x) : Tendsto (fun v => yV v x) (𝓝[≠] ((1 : ℕ) : ℝ)) (𝓝 (yV (1 : ℕ) x)) := by
  have a := jV_dv hx (v := ((1 : ℕ) : ℝ)) (by simp) (rg_nat 1)
  have b := jV_dv hx (v := -1) (by norm_num) rg_neg
  have h := quot_lim 1 a (b := _) (by rw [Nat.cast_one]; exact b) (by rw [Nat.cast_one, jV_m1 hx]; ring)
  convert h using 2
  have s1 : Summable fun k : ℕ => (-(x ^ 2 / 4)) ^ k / k.factorial * dm k := by
    rw [← summable_nat_add_iff 1]
    have u := ((gc_summable 1 (-(x ^ 2 / 4))).mul_left Real.eulerMascheroniConstant).sub (h_sum 1 (-(x ^ 2 / 4)) (fun k => k) fun k => Nat.le_add_left k 1)
    refine (u.mul_left (-(x ^ 2 / 4))).congr fun k => ?_
    rw [gc, dm, show (1 : ℝ) + k + 1 = ((1 + k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial, add_comm 1 k, Nat.factorial_succ]
    push_cast; field_simp; ring
  have e : ∑' k : ℕ, (-(x ^ 2 / 4)) ^ k / k.factorial * dm k = 1 + -(x ^ 2 / 4) *
      ∑' k : ℕ, (-(x ^ 2 / 4)) ^ k / k.factorial * ((Real.eulerMascheroniConstant - harmonic k) / (1 + k).factorial) := by
    rw [s1.tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp [dm]
    · refine tsum_congr fun k => ?_
      rw [dm, add_comm 1 k, Nat.factorial_succ, pow_succ]; push_cast; field_simp
  rw [e, split 1 _ (fun k => k) fun k => Nat.le_add_left k 1, split 1 _ (fun k => 1 + k) fun k => le_rfl, yV_nat, yR, yR_sum 1 x, ← jV_nat, Nat.cast_one,
    jV_m1 hx, jV, Finset.sum_range_one, Real.rpow_one, Real.rpow_neg_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_zero, pow_zero, pow_one, div_one]
  field_simp; ring

theorem yV_rec {v : ℝ} (h : NI v) {x : ℝ} (hx : 0 < x) : yV (v + 2) x = 2 * (v + 1) / x * yV (v + 1) x - yV v x := by
  have h1 := h.add_one
  have h2 := h1.add_one
  rw [show v + 1 + 1 = v + 2 by ring] at h2
  have s := h.sin
  have r1 := jV_rec v hx
  have r2 := jV_rec (-v - 2) hx
  rw [show -v - 2 + 1 = -v - 1 by ring, show -v - 2 + 2 = -v by ring] at r2
  have r1 : jV (v + 2) x = 2 * (v + 1) / x * jV (v + 1) x - jV v x := by linarith only [r1]
  rw [yV_ni h, yV_ni h1, yV_ni h2, show Real.pi * (v + 2) = Real.pi * v + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.sin_add_two_pi,
    show Real.pi * (v + 1) = Real.pi * v + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi, show -(v + 2) = -v - 2 by ring, show -(v + 1) = -v - 1 by ring, r1, r2]
  field_simp; ring

/-- **`Y_v x` is continuous in `v` at the integers.** -/
theorem yV_lim (n : ℕ) {x : ℝ} (hx : 0 < x) : Tendsto (fun v => yV v x) (𝓝[≠] (n : ℝ)) (𝓝 (yV n x)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact lim0 hx
    | 1 => exact lim1 hx
    | n + 2 =>
      have sh : ∀ m : ℕ, Tendsto (fun v : ℝ => v - m) (𝓝[≠] ((n + 2 : ℕ) : ℝ)) (𝓝[≠] (((n + 2 : ℕ) : ℝ) - m)) := fun m => by
        refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv h
        exact hv (sub_left_injective h)
      have s1 := sh 1
      have s2 := sh 2
      rw [show ((n + 2 : ℕ) : ℝ) - (1 : ℕ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at s1
      rw [show ((n + 2 : ℕ) : ℝ) - (2 : ℕ) = (n : ℝ) by push_cast; ring] at s2
      have a := (ih (n + 1) (by omega)).comp s1
      have b := (ih n (by omega)).comp s2
      have c : Tendsto (fun v : ℝ => 2 * (v - 1) / x) (𝓝[≠] ((n + 2 : ℕ) : ℝ)) (𝓝 (2 * (((n + 2 : ℕ) : ℝ) - 1) / x)) :=
        (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
      have e : yV ((n + 2 : ℕ) : ℝ) x = 2 * (((n + 2 : ℕ) : ℝ) - 1) / x * yV ((n + 1 : ℕ) : ℝ) x - yV n x := by
        rw [yV_nat, yV_nat, yV_nat, ← sN_yR _ hx, ← sN_yR _ hx, ← sN_yR _ hx, sN]; push_cast; ring
      rw [e]
      refine ((c.mul a).sub b).congr' ?_
      have near : ∀ᶠ v : ℝ in 𝓝[≠] ((n + 2 : ℕ) : ℝ), v ≠ ((n + 2 : ℕ) : ℝ) ∧ |v - ((n + 2 : ℕ) : ℝ)| < 1 :=
        eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)))
      filter_upwards [near] with v hv
      have ni : NI (v - 2) := fun h => near_ni hv.1 hv.2 (by
        have : v = ((round (v - 2) + 2 : ℤ) : ℝ) := by push_cast; linarith only [h]
        conv_lhs => rw [this, round_intCast]
        exact this.symm)
      have := yV_rec ni hx
      rw [show v - 2 + 2 = v by ring, show v - 2 + 1 = v - 1 by ring] at this
      simp only [Function.comp, Nat.cast_one, Nat.cast_ofNat]
      exact this.symm

theorem jV_lim (n : ℕ) {x : ℝ} (hx : 0 < x) : Tendsto (fun v => jV v x) (𝓝 (n : ℝ)) (𝓝 (jV n x)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact (jV_dv hx (v := ((0 : ℕ) : ℝ)) (by simp) (rg_nat 0)).continuousAt
    | 1 => exact (jV_dv hx (v := ((1 : ℕ) : ℝ)) (by simp) (rg_nat 1)).continuousAt
    | n + 2 =>
      have sh : ∀ m : ℕ, Tendsto (fun v : ℝ => v - m) (𝓝 ((n + 2 : ℕ) : ℝ)) (𝓝 (((n + 2 : ℕ) : ℝ) - m)) := fun m =>
        Continuous.tendsto (by fun_prop) _
      have s1 := sh 1
      have s2 := sh 2
      rw [show ((n + 2 : ℕ) : ℝ) - (1 : ℕ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at s1
      rw [show ((n + 2 : ℕ) : ℝ) - (2 : ℕ) = (n : ℝ) by push_cast; ring] at s2
      have a := (ih (n + 1) (by omega)).comp s1
      have b := (ih n (by omega)).comp s2
      have c : Tendsto (fun v : ℝ => 2 * (v - 1) / x) (𝓝 ((n + 2 : ℕ) : ℝ)) (𝓝 (2 * (((n + 2 : ℕ) : ℝ) - 1) / x)) :=
        Continuous.tendsto (by fun_prop) _
      have r : ∀ v : ℝ, jV v x = 2 * (v - 1) / x * jV (v - 1) x - jV (v - 2) x := fun v => by
        have := jV_rec (v - 2) hx
        rw [show v - 2 + 2 = v by ring, show v - 2 + 1 = v - 1 by ring] at this
        linear_combination this
      have e := r ((n + 2 : ℕ) : ℝ)
      rw [show ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, show ((n + 2 : ℕ) : ℝ) - 2 = (n : ℝ) by push_cast; ring] at e
      rw [show ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at c
      rw [e]
      refine ((c.mul a).sub b).congr fun v => ?_
      simp only [Function.comp, Nat.cast_one, Nat.cast_ofNat]
      exact (r v).symm

end Mathri.Special.BesselJV
