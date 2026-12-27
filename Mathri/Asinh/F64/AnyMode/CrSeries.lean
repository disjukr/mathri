/-
The series of `asinh` and `atanh` to `x⁹`, within `|x|³·2^-60` for `|x| ≤ 2^-8`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Asinh.CrAny

/-- `x^11` against `x³`, for `|x| ≤ 2^-8`. -/
private theorem pow11 {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 8) : |x| ^ 11 ≤ |x| ^ 3 / 2 ^ 64 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 8
  have := mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg x) 3)
  have e : |x| ^ 3 * (1 / 2 ^ 8) ^ 8 = |x| ^ 3 / 2 ^ 64 := by ring
  rw [e, ← pow_add] at this
  exact this

theorem artanh_series {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 8) :
    |Real.artanh x - (x + x ^ 3 * (1 / 3 + x ^ 2 * (1 / 5 + x ^ 2 * (1 / 7 + x ^ 2 * (1 / 9)))))| ≤
      |x| ^ 3 / 2 ^ 60 := by
  have h1 : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have hx' := abs_lt.1 h1
  have a := Real.abs_log_sub_add_sum_range_le h1 10
  have b := Real.abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg]) 10
  rw [abs_neg, sub_neg_eq_add] at b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a b
  norm_num only at a b
  have hb : |x| ^ 11 / (1 - |x|) ≤ 2 * |x| ^ 11 := by
    rw [div_le_iff₀ (by linarith only [h1])]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - |x| by
      linarith only [hx, show (1 : ℝ) / 2 ^ 8 ≤ 1 / 2 by norm_num]) (pow_nonneg (abs_nonneg x) 11)
    linarith only [this]
  rw [Real.artanh_eq_half_log ⟨hx'.1.le, hx'.2.le⟩,
    Real.log_div (by linarith only [hx'.1]) (by linarith only [hx'.2])]
  have a' := abs_le.1 (a.trans hb)
  have b' := abs_le.1 (b.trans hb)
  have p := pow11 hx
  have p3 := pow_nonneg (abs_nonneg x) 3
  rw [abs_le]
  constructor <;>
    linarith only [a'.1, a'.2, b'.1, b'.2, p, p3]

/-- The derivative of the degree-9 part of `arsinh` against `1/√(1 + t²)`. -/
private theorem arsinh_deriv_err {t : ℝ} (ht : |t| ≤ 1 / 2 ^ 8) :
    |(√(1 + t ^ 2))⁻¹ - (1 - t ^ 2 / 2 + 3 * t ^ 4 / 8 - 5 * t ^ 6 / 16 + 35 * t ^ 8 / 128)| ≤
      t ^ 10 := by
  set y := t ^ 2 with hy
  have y0 : 0 ≤ y := sq_nonneg t
  have y1 : y ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this
    exact this.trans (by norm_num)
  have e4 : t ^ 4 = y ^ 2 := by rw [hy]; ring
  have e6 : t ^ 6 = y ^ 3 := by rw [hy]; ring
  have e8 : t ^ 8 = y ^ 4 := by rw [hy]; ring
  have e10 : t ^ 10 = y ^ 5 := by rw [hy]; ring
  rw [e4, e6, e8, e10]
  set Q := 1 - y / 2 + 3 * y ^ 2 / 8 - 5 * y ^ 3 / 16 + 35 * y ^ 4 / 128 with hQ
  set r := √(1 + y) with hr
  have r2 : r ^ 2 = 1 + y := Real.sq_sqrt (by linarith only [y0])
  have r1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith only [y0])
  have p2 : y ^ 2 ≤ y / 16 := by
    have := mul_le_mul_of_nonneg_left y1 y0; linarith only [this, sq y]
  have p3 : y ^ 3 ≤ y ^ 2 / 16 := by
    have := mul_le_mul_of_nonneg_left y1 (sq_nonneg y)
    linarith only [this, show y ^ 2 * y = y ^ 3 by ring]
  have p4 : 0 ≤ y ^ 4 := pow_nonneg y0 4
  have p30 : 0 ≤ y ^ 3 := pow_nonneg y0 3
  have Q0 : 0 ≤ Q := by rw [hQ]; linarith only [y1, p3, p2, p4, sq_nonneg y]
  -- `Q²(1 + y) - 1`
  have key : Q ^ 2 * (1 + y) - 1 = y ^ 5 * (63 / 128 - 105 / 512 * y + 135 / 1024 * y ^ 2 -
      1575 / 16384 * y ^ 3 + 1225 / 16384 * y ^ 4) := by rw [hQ]; ring
  have p40 : y ^ 4 ≤ 1 := pow_le_one₀ y0 (y1.trans (by norm_num))
  have q1 : |Q ^ 2 * (1 + y) - 1| ≤ y ^ 5 := by
    rw [key, abs_mul, abs_of_nonneg (pow_nonneg y0 5)]
    refine mul_le_of_le_one_right (pow_nonneg y0 5) ?_
    rw [abs_le]
    constructor <;> linarith only [y0, y1, p2, p3, p30, p4, p40, sq_nonneg y]
  have e : r⁻¹ - Q = (1 - Q ^ 2 * (1 + y)) / (r * (1 + Q * r)) := by
    have h1 : r ≠ 0 := by linarith only [r1]
    have h2 : 1 + Q * r ≠ 0 := by
      have := mul_nonneg Q0 (zero_le_one.trans r1); linarith only [this]
    rw [← r2]; field_simp; ring
  have d1 : 1 ≤ r * (1 + Q * r) := by
    have := mul_nonneg Q0 (zero_le_one.trans r1)
    exact one_le_mul_of_one_le_of_one_le r1 (by linarith only [this])
  rw [e, abs_div, abs_of_pos (zero_lt_one.trans_le d1), abs_sub_comm]
  exact (div_le_self (abs_nonneg _) d1).trans q1

theorem arsinh_series {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 8) :
    |Real.arsinh x - (x + x ^ 3 * (-1 / 6 + x ^ 2 * (3 / 40 + x ^ 2 * (-5 / 112 +
      x ^ 2 * (35 / 1152)))))| ≤ |x| ^ 3 / 2 ^ 60 := by
  let f : ℝ → ℝ := fun t => Real.arsinh t -
    (t - t ^ 3 / 6 + 3 * t ^ 5 / 40 - 5 * t ^ 7 / 112 + 35 * t ^ 9 / 1152)
  have hd : ∀ t : ℝ, HasDerivAt f ((√(1 + t ^ 2))⁻¹ -
      (1 - t ^ 2 / 2 + 3 * t ^ 4 / 8 - 5 * t ^ 6 / 16 + 35 * t ^ 8 / 128)) t := by
    intro t
    have h := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      (((hasDerivAt_pow 5 t).const_mul 3).div_const 40)).sub
      (((hasDerivAt_pow 7 t).const_mul 5).div_const 112)).add
      (((hasDerivAt_pow 9 t).const_mul 35).div_const 1152)
    refine (Real.hasDerivAt_arsinh t).sub (h.congr_deriv ?_)
    push_cast; ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (-|x|) |x|)
    (f := f) (C := |x| ^ 10) (x := 0) (y := x) (fun t _ => (hd t).hasDerivWithinAt) (by
      intro t ht
      have ht' : |t| ≤ |x| := abs_le.2 ht
      rw [Real.norm_eq_abs]
      refine (arsinh_deriv_err (ht'.trans hx)).trans ?_
      have := pow_le_pow_left₀ (abs_nonneg t) ht' 10
      rwa [show |t| ^ 10 = t ^ 10 by rw [pow_abs]; exact abs_of_nonneg (by positivity)] at this)
    (convex_Icc _ _) ⟨neg_nonpos.2 (abs_nonneg x), abs_nonneg x⟩
    ⟨neg_abs_le x, le_abs_self x⟩
  have f0 : f 0 = 0 := by simp [f]
  rw [f0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← pow_succ] at h
  have e : Real.arsinh x - (x + x ^ 3 * (-1 / 6 + x ^ 2 * (3 / 40 + x ^ 2 * (-5 / 112 +
      x ^ 2 * (35 / 1152))))) = f x := by simp only [f]; ring
  rw [e]
  have p := pow11 hx
  have p3 := pow_nonneg (abs_nonneg x) 3
  exact h.trans (by linarith only [p, p3])

end Mathri.Asinh.CrAny
