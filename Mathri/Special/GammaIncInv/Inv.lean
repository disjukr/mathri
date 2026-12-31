/-
From a bound of `P(a, X) - p` to one of `X - x`, `P(a, x) = p` (`near_of_igamma`): the density changes little near `X`.
-/
module

public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set

private theorem dens_ratio {a X y e : ℝ} (ha : 0 < a) (ha16 : a ≤ 16) (hX : 0 < X) (hX' : X ≤ 128) (he : 0 ≤ e) (he1 : e ≤ 1 / 2 ^ 20)
    (h1 : X * (1 - e) ≤ y) (h2 : y ≤ X * (1 + e)) : (1 - 1 / 2 ^ 12) * dens a X ≤ dens a y := by
  have y0 : 0 < y := lt_of_lt_of_le (mul_pos hX (by linarith only [he1])) h1
  have g0 := Real.Gamma_pos_of_pos ha
  have q0 : 0 < y / X := div_pos y0 hX
  have q1 : 1 - e ≤ y / X := by rw [le_div_iff₀ hX]; linarith only [h1]
  have q2 : y / X ≤ 1 + e := by rw [div_le_iff₀ hX]; linarith only [h2]
  have l1 : Real.log (y / X) ≤ e := (Real.log_le_sub_one_of_pos q0).trans (by linarith only [q2])
  have l2 : -(2 * e) ≤ Real.log (y / X) := by
    have h := Real.one_sub_inv_le_log_of_pos q0
    refine le_trans ?_ h
    have : (y / X)⁻¹ ≤ 1 + 2 * e := by
      rw [inv_le_iff_one_le_mul₀ q0]
      have := mul_le_mul_of_nonneg_left q1 (by linarith only [he] : 0 ≤ 1 + 2 * e)
      have h3 := mul_le_mul_of_nonneg_left he1 he
      linarith only [this, h3, he]
    linarith only [this]
  have e1 : dens a y = dens a X * Real.exp ((a - 1) * Real.log (y / X) - (y - X)) := by
    unfold dens
    rw [Real.rpow_def_of_pos y0, Real.rpow_def_of_pos hX, Real.log_div y0.ne' hX.ne', div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 2; ring
  have k1 : -(32 * e) ≤ (a - 1) * Real.log (y / X) := by
    rcases le_total 0 (Real.log (y / X)) with h | h
    · have := mul_le_mul_of_nonneg_right (by linarith only [ha] : -1 ≤ a - 1) h
      linarith only [this, l1, he]
    · have := mul_le_mul_of_nonpos_right (by linarith only [ha16] : a - 1 ≤ 16) h
      linarith only [this, l2]
  have k2 : y - X ≤ 128 * e := by
    have := mul_le_mul_of_nonneg_right hX' he
    linarith only [this, h2]
  have k3 := Real.add_one_le_exp ((a - 1) * Real.log (y / X) - (y - X))
  rw [e1, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ k3) (dens_pos ha hX).le
  linarith only [k1, k2, he1]

/-- **The error of the inverse.** -/
theorem near_of_igamma {a X p e x : ℝ} (ha : 0 < a) (ha16 : a ≤ 16) (hX : 0 < X) (hX' : X ≤ 128) (he : 0 < e) (he1 : e ≤ 1 / 2 ^ 20)
    (h : |igamma a X - p| ≤ (1 - 1 / 2 ^ 12) * (e * (X * dens a X))) (hx : 0 < x) (hp : igamma a x = p) : |x - X| ≤ e * X := by
  have eX : 0 < e * X := mul_pos he hX
  have a0 : 0 < X * (1 - e) := mul_pos hX (by linarith only [he1])
  have mv : ∀ u v : ℝ, X * (1 - e) ≤ u → u ≤ v → v ≤ X * (1 + e) → (1 - 1 / 2 ^ 12) * dens a X * (v - u) ≤ igamma a v - igamma a u := by
    intro u v hu huv hv
    have hd : ∀ t ∈ Icc u v, HasDerivAt (fun t => igamma a t) (dens a t) t := fun t ht =>
      hasDerivAt_igamma_right ha (a0.trans_le (hu.trans ht.1))
    refine (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv (f := fun t => igamma a t) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_) u (left_mem_Icc.2 huv) v
      (right_mem_Icc.2 huv) huv
    rw [(hd t (interior_subset ht)).deriv]
    have ht := interior_subset ht
    exact dens_ratio ha ha16 hX hX' he.le he1 (hu.trans ht.1) (ht.2.trans hv)
  have smono : ∀ {u v : ℝ}, 0 < u → u < v → igamma a u < igamma a v := by
    intro u v hu huv
    have hd : ∀ t ∈ Icc u v, HasDerivAt (fun t => igamma a t) (dens a t) t := fun t ht => hasDerivAt_igamma_right ha (hu.trans_le ht.1)
    refine (strictMonoOn_of_deriv_pos (f := fun t => igamma a t) (convex_Icc u v) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_)) (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv
    have ht := interior_subset ht
    rw [(hd t ht).deriv]; exact dens_pos ha (hu.trans_le ht.1)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : (1 - 1 / 2 ^ 12 : ℝ) * dens a X * (X * (1 + e) - X) = (1 - 1 / 2 ^ 12) * (e * (X * dens a X)) := by ring
  have e2 : (1 - 1 / 2 ^ 12 : ℝ) * dens a X * (X - X * (1 - e)) = (1 - 1 / 2 ^ 12) * (e * (X * dens a X)) := by ring
  have m1 := mv X (X * (1 + e)) (by linarith only [eX]) (by linarith only [eX]) le_rfl
  have m2 := mv (X * (1 - e)) X le_rfl (by linarith only [eX]) (by linarith only [eX])
  rw [e1] at m1
  rw [e2] at m2
  rw [abs_le]
  constructor
  · by_contra hc
    have hc : x < X * (1 - e) := by linarith only [not_le.1 hc]
    have := smono hx hc
    linarith only [this, hp, h2, m2]
  · by_contra hc
    have hc : X * (1 + e) < x := by linarith only [not_le.1 hc]
    have := smono (by linarith only [hX, eX]) hc
    linarith only [this, hp, h1, m1]

end Mathri.Special.GammaIncInv
