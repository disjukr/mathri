/-
The inverse for a binary32 `a` does not pass the largest binary32 number by more than `2^-30` relatively (`x_over`): Chernoff's bound of `Q(a, x)`.
-/
module

public import Mathri.Special.GammaIncInv.TReal
import Mathri.Special.GammaInc.Top
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv

open FloatLib.Numerics Mathri.Special.GammaInc Filter

/-- `Q(a, x) ≤ e^(-s·x)·(1-s)^(-a)`. -/
theorem chernoff {a x s : ℝ} (ha : 0 < a) (hx : 0 < x) (s0 : 0 ≤ s) (s1 : s < 1) : igammac a x ≤ Real.exp (-(s * x) - a * Real.log (1 - s)) := by
  have u0 : 0 < 1 - s := by linarith only [s1]
  set C := Real.exp (-(s * x) - a * Real.log (1 - s)) with hC
  have C0 : 0 < C := Real.exp_pos _
  have d : ∀ t, 0 < t → HasDerivAt (fun t => 1 - C * (1 - igamma a ((1 - s) * t))) (C * (dens a ((1 - s) * t) * (1 - s))) t := fun t ht => by
    have h1 := (hasDerivAt_igamma_right ha (mul_pos u0 ht)).comp t (((hasDerivAt_id t).const_mul (1 - s)))
    have h2 := ((h1.const_sub 1).const_mul C).const_sub 1
    refine h2.congr_deriv ?_
    unfold dens; simp only [mul_one]; ring
  have k : (fun t => 1 - C * (1 - igamma a ((1 - s) * t))) x ≤ igamma a x := by
    refine ge_top ha hx (fun t ht => d t (hx.trans_le ht)) (fun t ht => ?_) ?_
    · have t0 : 0 < t := hx.trans_le ht
      have g := Real.Gamma_pos_of_pos ha
      have e : C * (dens a ((1 - s) * t) * (1 - s)) = dens a t * Real.exp (s * (t - x)) := by
        have r : ((1 - s) * t) ^ (a - 1) = Real.exp (a * Real.log (1 - s)) / (1 - s) * t ^ (a - 1) := by
          rw [Real.mul_rpow u0.le t0.le, Real.rpow_sub_one u0.ne', Real.rpow_def_of_pos u0, mul_comm a]
        have x1 : Real.exp (-(s * x) - a * Real.log (1 - s)) * Real.exp (a * Real.log (1 - s)) * Real.exp (-((1 - s) * t)) =
            Real.exp (-t) * Real.exp (s * (t - x)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        unfold dens
        rw [r, hC, show ∀ E1 E2 E3 T G U : ℝ, U ≠ 0 → E1 * (E2 / U * T * E3 / G * U) = E1 * E2 * E3 * T / G from fun E1 E2 E3 T G U hU => by field_simp,
          x1]
        · ring
        · exact u0.ne'
      rw [e]
      have k1 : 1 ≤ Real.exp (s * (t - x)) := Real.one_le_exp (mul_nonneg s0 (by linarith only [Set.mem_Ici.1 ht]))
      have := mul_le_mul_of_nonneg_left k1 (dens_pos ha t0).le
      linarith only [this]
    · have h := (tendsto_igamma ha).comp (tendsto_id.const_mul_atTop u0)
      have := ((h.const_sub 1).const_mul C).const_sub 1
      simpa using this
  have g : 0 ≤ igamma a ((1 - s) * x) := igamma_nonneg ha (mul_pos u0 hx).le
  simp only at k
  have := mul_nonneg C0.le g
  unfold igammac; linarith only [k, this]

theorem x_over {a x : ℝ} (ha : 0 < a) (h1 : a ≤ 340282346638528859811704183484516925440) (hx : 0 < x) (hq : 1 / 2 ^ 149 ≤ igammac a x) :
    x ≤ 340282346638528859811704183484516925440 * (1 + 1 / 2 ^ 30) := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have key : ∀ s : ℝ, 0 ≤ s → s < 1 → s * x + a * Real.log (1 - s) ≤ 104 := fun s s0 s1 => by
    have k := Real.log_le_log (by positivity) (hq.trans (chernoff ha hx s0 s1))
    rw [Real.log_exp, one_div, Real.log_inv, Real.log_pow] at k; push_cast at k; linarith only [k, l2']
  rcases le_total a (2 ^ 100) with h | h
  · have k := key (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv] at k
    have := mul_le_mul_of_nonneg_left l2'.le ha.le
    norm_num at h ⊢; linarith only [k, this, h, ha]
  · by_contra hc
    have hc := not_le.1 hc
    have k := key (1 / 2 ^ 31) (by positivity) (by norm_num)
    have l : -(1 / 2 ^ 31 + 1 / 2 ^ 62) - 1 / 2 ^ 70 ≤ Real.log (1 - 1 / 2 ^ 31) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by norm_num)); norm_num
    have m := mul_le_mul_of_nonneg_left l ha.le
    have x1 : a * (1 + 1 / 2 ^ 30) ≤ x := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hc.le
    norm_num at h m k x1; linarith only [k, m, x1, h]

end Mathri.Special.GammaIncInv
