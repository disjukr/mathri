/-
Lower bounds of `P` and `Q` for `a ≤ 1`, `x ≤ 1`: `P ≥ x^a·(1 - x·a/(a + 1))` (`igamma_low`), `Q(a, x) ≥ Q(a, 1) + e^(-1)·(1 - x^a)`, and `Q(a, 1) ≥ q·a` from the polynomial of `C` (`SC.Q_ge`).
-/
module

public import Mathri.Special.GammaInc.SmallPQ
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Low
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Cheb

set_option exponentiation.threshold 2000

theorem Gamma_le_one' {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : Real.Gamma (a + 1) ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show 0 ≤ 1 - a by linarith only [a1]) a0 (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  rw [show (1 - a) * 1 + a * 2 = a + 1 by ring] at h
  linarith only [h]

/-- `Q` between `x` and 1. -/
theorem igammac_step {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 < x) (x1 : x ≤ 1) : igammac a 1 + 3678 / 10000 * (1 - x ^ a) ≤ igammac a x := by
  have D : ∀ t, 0 < t → HasDerivAt (fun t => igamma a t - 3678 / 10000 * t ^ a) (dens a t - 3678 / 10000 * (a * t ^ (a - 1))) t := fun t ht => by
    have h := Real.hasDerivAt_rpow_const (x := t) (p := a) (.inl ht.ne')
    exact (hasDerivAt_igamma_right a0 ht).sub (h.const_mul _)
  have M : MonotoneOn (fun t => igamma a t - 3678 / 10000 * t ^ a) (Icc x 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (D t (x0.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (D t (x0.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    have t0 := x0.trans_le ht'.1
    rw [(D t t0).deriv, dens_small a0]
    have G0 := Real.Gamma_pos_of_pos (by linarith only [a0] : 0 < a + 1)
    have e : 3678 / 10000 ≤ Real.exp (-t) := le_trans (le_trans (by norm_num) Real.exp_neg_one_gt_d9.le) (Real.exp_le_exp.2 (by linarith only [ht'.2]))
    have p : 0 ≤ a * t ^ (a - 1) := by positivity
    have k := mul_le_mul_of_nonneg_left e p
    have k2 : a * t ^ (a - 1) * Real.exp (-t) ≤ a * t ^ (a - 1) * Real.exp (-t) / Real.Gamma (a + 1) := by
      rw [le_div_iff₀ G0]; exact mul_le_of_le_one_right (by positivity) (Gamma_le_one' a0.le a1)
    linarith only [k, k2]
  have := M (left_mem_Icc.2 x1) (right_mem_Icc.2 x1) x1
  simp only [Real.one_rpow] at this
  unfold igammac
  linarith only [this]

/-- `P ≥ x^a·(p - q·x·a/(a + 1))` from `e^(-t) ≥ p - q·t`. -/
theorem igamma_low' {a x p q : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 < x) (p1 : p ≤ 1) (q0 : 0 ≤ q) (hpq : ∀ t, 0 < t → t ≤ x → p - q * t ≤ Real.exp (-t)) : x ^ a * (p - q * x * (a / (a + 1))) ≤ igamma a x := by
  have D : ∀ t, 0 < t → HasDerivAt (fun t => igamma a t - t ^ a * (p - q * t * (a / (a + 1)))) (dens a t - a * t ^ (a - 1) * (p - q * t)) t := fun t ht => by
    have h := Real.hasDerivAt_rpow_const (x := t) (p := a) (.inl ht.ne')
    have h2 := (((hasDerivAt_id t).const_mul q).mul_const (a / (a + 1))).const_sub p
    refine ((hasDerivAt_igamma_right a0 ht).sub (h.mul h2)).congr_deriv ?_
    have e : t ^ a = t * t ^ (a - 1) := by rw [mul_comm, ← Real.rpow_add_one ht.ne']; ring_nf
    have : a + 1 ≠ 0 := by linarith only [a0] |> ne_of_gt
    simp only [id, mul_one]
    unfold dens
    rw [e]; field_simp; ring
  have M : ∀ y, 0 < y → y ≤ x → igamma a y - y ^ a * (p - q * y * (a / (a + 1))) ≤ igamma a x - x ^ a * (p - q * x * (a / (a + 1))) := fun y y0 yx => by
    refine (monotoneOn_of_deriv_nonneg (convex_Icc y x) (fun t ht => (D t (y0.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (D t (y0.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt) fun t ht => ?_) (left_mem_Icc.2 yx) (right_mem_Icc.2 yx) yx
    have ht' := interior_subset ht
    have t0 := y0.trans_le ht'.1
    rw [(D t t0).deriv, dens_small a0]
    have G0 := Real.Gamma_pos_of_pos (by linarith only [a0] : 0 < a + 1)
    have e := hpq t t0 ht'.2
    have p0 : 0 ≤ a * t ^ (a - 1) := by positivity
    have k := mul_le_mul_of_nonneg_left e p0
    have k2 : a * t ^ (a - 1) * Real.exp (-t) ≤ a * t ^ (a - 1) * Real.exp (-t) / Real.Gamma (a + 1) := by
      rw [le_div_iff₀ G0]; exact mul_le_of_le_one_right (by positivity) (Gamma_le_one' a0.le a1)
    linarith only [k, k2]
  -- the limit at 0
  by_contra hc
  rw [not_le] at hc
  set δ := x ^ a * (p - q * x * (a / (a + 1))) - igamma a x with hδ
  have δ0 : 0 < δ := by linarith only [hc, hδ]
  set y := min x (δ ^ (1 / a) / 2) with hy
  have d1 : 0 < δ ^ (1 / a) := Real.rpow_pos_of_pos δ0 _
  have y0 : 0 < y := lt_min x0 (by linarith only [d1])
  have ya : y ^ a < δ := by
    have h : y < δ ^ (1 / a) := lt_of_le_of_lt (min_le_right _ _) (by linarith only [d1])
    have := Real.rpow_lt_rpow y0.le h a0
    rwa [← Real.rpow_mul δ0.le, one_div, inv_mul_cancel₀ a0.ne', Real.rpow_one] at this
  have m := M y y0 (min_le_left _ _)
  have p0 := igamma_nonneg a0 y0.le
  have ya0 : 0 < y ^ a := Real.rpow_pos_of_pos y0 _
  have p2 : 0 ≤ q * y * (a / (a + 1)) := by positivity
  have := mul_le_of_le_one_right ya0.le (show p - q * y * (a / (a + 1)) ≤ 1 by linarith only [p1, p2])
  linarith only [m, p0, ya, this, hδ]

theorem igamma_low {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 < x) : x ^ a * (1 - x * (a / (a + 1))) ≤ igamma a x := by
  have := igamma_low' (p := 1) (q := 1) a0 a1 x0 le_rfl zero_le_one fun t _ _ => by have := Real.add_one_le_exp (-t); linarith only [this]
  rwa [one_mul] at this

/-- `P ≥ 0.606·x^a`. -/
theorem igamma_low1 {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x0 : 0 < x) (x1 : x ≤ 1) : x ^ a * (606 / 1000) ≤ igamma a x := by
  have h5 : (606 : ℝ) / 1000 ≤ Real.exp (-(1 / 2)) := by
    have h := Real.exp_neg_one_gt_d9
    have e : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e] at h
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le (lt_trans (by norm_num) h))
  have := igamma_low' (p := 909 / 1000) (q := 606 / 1000) a0 a1 x0 (by norm_num) (by norm_num) fun t t0 t1 => by
    have k := Real.add_one_le_exp (1 / 2 - t)
    have e : Real.exp (-t) = Real.exp (-(1 / 2)) * Real.exp (1 / 2 - t) := by rw [← Real.exp_add]; ring_nf
    have m := mul_le_mul h5 k (by linarith only [t1, x1]) (Real.exp_pos _).le
    rw [e]; linarith only [m]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) this
  have r : a / (a + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith only [a0]) (by norm_num)]; linarith only [a1]
  have m := mul_le_mul x1 r (by positivity) zero_le_one
  linarith only [m]

/-- `1 - e^(-W)` from below. -/
theorem one_sub_exp_ge {W : ℝ} (W0 : 0 ≤ W) (W1 : W ≤ 7 / 5) : 1 / 2 * W ≤ 1 - Real.exp (-W) ∧ (W ≤ 1 / 8 → 9 / 10 * W ≤ 1 - Real.exp (-W)) := by
  have q := Real.quadratic_le_exp_of_nonneg W0
  have E0 := Real.exp_pos (-W)
  have e : Real.exp (-W) * Real.exp W = 1 := by rw [← Real.exp_add]; simp
  have k : Real.exp (-W) * (1 + W + W ^ 2 / 2) ≤ 1 := (mul_le_mul_of_nonneg_left q E0.le).trans e.le
  have D : 0 < 1 + W + W ^ 2 / 2 := by positivity
  have k' : Real.exp (-W) ≤ 1 / (1 + W + W ^ 2 / 2) := by rw [le_div_iff₀ D]; exact k
  have W2 : W ^ 2 ≤ 2 := by have := pow_le_pow_left₀ W0 W1 2; exact this.trans (by norm_num)
  constructor
  · have : 1 / (1 + W + W ^ 2 / 2) ≤ 1 - 1 / 2 * W := by
      rw [div_le_iff₀ D]
      have := mul_nonneg W0 (sub_nonneg.2 W2)
      linarith only [this, show (1 - 1 / 2 * W) * (1 + W + W ^ 2 / 2) = 1 + W / 2 - W * W ^ 2 / 4 by ring]
    linarith only [k', this]
  · intro h
    have : 1 / (1 + W + W ^ 2 / 2) ≤ 1 - 9 / 10 * W := by
      rw [div_le_iff₀ D]
      have h2 := mul_le_mul_of_nonneg_left h W0
      have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg W)
      linarith only [h, h2, h3, W0, show (1 - 9 / 10 * W) * (1 + W + W ^ 2 / 2) = 1 + W / 10 - 2 / 5 * (W * W) - 9 / 20 * (W ^ 2 * W) by ring, show W ^ 2 = W * W by ring]
    linarith only [k', this]

/-- `Q(a, 1)` from a bound of the polynomial. -/
theorem SC.Q1_ge {D : SC} {t c : ℝ} (K : D.Ok) (t0 : -2 < t) (t2 : t ≤ 2) (c0 : 0 ≤ c) (h : c ≤ D.C4 t 1) :
    36787 / 100000 * c * ((2 + t) / 4) ≤ igammac ((2 + t) / 4) 1 := by
  have a0 : 0 < (2 + t) / 4 := by linarith only [t0]
  have q := (abs_le.1 (SC.Q4 K t0 t2 le_rfl (by norm_num))).2
  have Q0 := igammac_pos a0 (zero_le_one' ℝ)
  rw [Real.one_rpow, one_mul] at q
  have e : (367879 : ℝ) / 1000000 ≤ Real.exp (-1) := le_trans (by norm_num) Real.exp_neg_one_gt_d9.le
  have k := mul_le_mul e h c0 (Real.exp_pos _).le
  have k2 := mul_le_mul_of_nonneg_left k a0.le
  have n := mul_le_mul_of_nonneg_right (by norm_num : (1 + 1 / 2 ^ 58 : ℝ) * (36787 / 100000) ≤ 367879 / 1000000) (mul_nonneg a0.le c0)
  have r : (1 + 1 / 2 ^ 58) * (36787 / 100000 * c * ((2 + t) / 4)) ≤ (1 + 1 / 2 ^ 58) * igammac ((2 + t) / 4) 1 := by linarith only [q, k2, n]
  exact le_of_mul_le_mul_left r (by norm_num)

end Mathri.Special.GammaInc
