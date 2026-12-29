/-
How large the two parts of `Π` are against `Π` where `1 - m sin²φ` is not small: `F ≤ 9/5 Π(n)` for `-1 ≤ n ≤ 0` and
`X(m/n) ≤ 39/40 Π(n)` for `0 < n`, `m ≤ n²`.
-/
module

public import Mathri.Special.Real.EllPErr
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

variable {n N m φ : ℝ}

/-- `∫₀^φ (1/2 - sin²)`. -/
private theorem half_int (φ : ℝ) : ∫ θ in (0 : ℝ)..φ, (1 / 2 - sin θ ^ 2) = sin φ * cos φ / 2 := by
  rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sin_sq, intervalIntegral.integral_const, smul_eq_mul]
  simp; ring

private theorem pt_F {x t Δ : ℝ} (x0 : 0 ≤ x) (xt : x ≤ t) (t1 : t ≤ 1) (d0 : 2233 / 10000 ≤ Δ) (d1 : Δ ≤ 1) :
    1 / 2 - t ≤ (4 / 5 - x) * ((1 + x) * Δ)⁻¹ := by
  have D0 : 0 < Δ := by linarith only [d0]
  have x1 : 0 < 1 + x := by linarith only [x0]
  refine (by linarith only [xt] : 1 / 2 - t ≤ 1 / 2 - x).trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos x1 D0)]
  rcases le_total x (1 / 2) with h | h
  · have a := mul_le_mul_of_nonneg_left d1 (mul_nonneg (by linarith only [h] : 0 ≤ 1 / 2 - x) x1.le)
    nlinarith only [a, sq_nonneg x, x0, h]
  · have a := mul_le_mul_of_nonneg_left d0 (mul_nonneg (by linarith only [h] : 0 ≤ x - 1 / 2) x1.le)
    have x2 : x ≤ 1 := xt.trans t1
    nlinarith only [a, mul_nonneg (by linarith only [x2] : 0 ≤ 1 - x) (by linarith only [x2] : 0 ≤ 1 - x), x2, h]

private theorem ang (h : Ang m φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) : 0 ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ sin φ ^ 2 ∧ sin θ ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, (sin_le_of h0 h1 h.p1).2, sin_sq_le_one θ⟩

/-- **`F ≤ 9/5 Π`**. -/
theorem F_le (h : Ang m φ) (n1 : -1 ≤ n) (n0 : n ≤ 0) (hd : 499 / 10000 ≤ 1 - m * sin φ ^ 2) : incF m φ ≤ 9 / 5 * incP n m φ := by
  have hb : n * sin φ ^ 2 < 1 := by linarith only [mul_nonneg (neg_nonneg.2 n0) (sq_nonneg (sin φ))]
  obtain ⟨e, i, -⟩ := incP_int h hb
  have eF := incP_F (by linarith only [n0] : n < 1) h
  have iX := incX_integrable (by linarith only [n0] : n < 1) h
  have iF : incF m φ = ∫ θ in (0 : ℝ)..φ, (piI n m θ - n * sin θ ^ 2 * ((1 - n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) := by
    rw [intervalIntegral.integral_sub i iX, ← e]; change _ = _ - incX n m φ; linarith only [eF]
  have k := integral_mono_on h.p0 (f := fun θ => 1 / 2 - sin θ ^ 2)
    (g := fun θ => 9 / 5 * piI n m θ - (piI n m θ - n * sin θ ^ 2 * ((1 - n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹))
    (Continuous.intervalIntegrable (by fun_prop) _ _) ((i.const_mul _).sub (i.sub iX)) fun θ ht => by
    obtain ⟨x0, x1, x2⟩ := ang h ht.1 ht.2
    have mx := mul_le_mul_of_nonneg_left x1 h.m0
    have a := pt_F (x := -n * sin θ ^ 2) (t := sin θ ^ 2) (Δ := √(1 - m * sin θ ^ 2)) (mul_nonneg (neg_nonneg.2 n0) x0)
      (mul_le_of_le_one_left x0 (by linarith only [n1])) x2 (Real.le_sqrt_of_sq_le (by norm_num; linarith only [mx, hd]))
      (Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 x0]))
    refine a.trans (le_of_eq ?_)
    unfold piI
    rw [show 1 + -n * sin θ ^ 2 = 1 - n * sin θ ^ 2 by ring]
    ring
  rw [half_int, intervalIntegral.integral_sub (i.const_mul _) (i.sub iX), ← iF, intervalIntegral.integral_const_mul, ← e] at k
  have := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])) (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h.p0, pi_pos]) h.p1)
  linarith only [k, this]

/-- **`X ≤ 39/40 Π`**. -/
theorem X_le_P (h : Ang m φ) (n0 : 0 < n) (hb : n * sin φ ^ 2 < 1) (hN : m / n < 1) (hnm : m ≤ n ^ 2) (hd : 499 / 10000 ≤ 1 - m * sin φ ^ 2) :
    incX (m / n) m φ ≤ 39 / 40 * incP n m φ := by
  obtain ⟨e, i, -⟩ := incP_int h hb
  rw [e, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on h.p0 (incX_integrable hN h) (i.const_mul _) fun θ ht => ?_
  obtain ⟨x0, x1, x2⟩ := ang h ht.1 ht.2
  have d := Real.sqrt_pos.2 (h.sub ht.1 ht.2).d
  have w : 0 < 1 - n * sin θ ^ 2 := by linarith only [mul_le_mul_of_nonneg_left x1 n0.le, hb]
  have N0 : 0 ≤ m / n := div_nonneg h.m0 n0.le
  have v : 0 < 1 - m / n * sin θ ^ 2 := by linarith only [mul_le_mul_of_nonneg_left x2 N0, hN]
  have mx := mul_le_mul_of_nonneg_left x1 h.m0
  -- `y = N sin²θ`
  have N2 : (m / n) ^ 2 ≤ m := by
    rw [div_pow, div_le_iff₀ (by positivity)]; exact (sq m).trans_le (mul_le_mul_of_nonneg_left hnm h.m0)
  have y2 : (m / n * sin θ ^ 2) ^ 2 ≤ m * sin θ ^ 2 * sin θ ^ 2 := by
    rw [mul_pow, mul_assoc, ← sq (sin θ ^ 2)]; exact mul_le_mul_of_nonneg_right N2 (sq_nonneg _)
  have y3 : m * sin θ ^ 2 * sin θ ^ 2 ≤ 9501 / 10000 := (mul_le_of_le_one_right (mul_nonneg h.m0 x0) x2).trans (by linarith only [mx, hd])
  have y1 : m / n * sin θ ^ 2 ≤ 39 / 40 := (abs_le_of_sq_le_sq' (by norm_num at y2 y3 ⊢; linarith only [y2, y3]) (by norm_num)).2
  have q : m / n * sin θ ^ 2 * (n * sin θ ^ 2) = m * sin θ ^ 2 * sin θ ^ 2 := by field_simp
  unfold piI
  rw [mul_inv, mul_inv, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 d).le
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ v w]
  have := mul_nonneg (by linarith only [y1] : 0 ≤ 39 / 40 - m / n * sin θ ^ 2) v.le
  linarith only [this, q, y2]

end Mathri.Real
