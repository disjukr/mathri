/-
The polynomials of the kernel `farKer` for `|h| ≤ 1/48`: the Taylor remainders and the rounding errors of the coefficients
(`Mathri.Sin.d1_polyc` and `d1_polys` stop at `1/80`).
-/
module

public import Mathri.Sin.F64.Poly

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.Sin

private theorem sq48 {h : ℝ} (hh : |h| ≤ 1 / 48) : h * h ≤ 1 / 2304 := by
  rw [← abs_mul_abs_self h]; exact (mul_le_mul hh hh (abs_nonneg h) (by norm_num)).trans (by norm_num)

theorem cos48 {h : ℝ} (hh : |h| ≤ 1 / 48) :
    |Real.cos h - 1 - h * h * (-1 / 2 + h * h * ((d1C2 : ℝ) + h * h * (d1C3 : ℝ)))| ≤ 1 / 2 ^ 48 * (h * h) := by
  have T := cos_taylor6 h
  have w0 := mul_self_nonneg h
  have w1 := sq48 hh
  rw [show |h| ^ 8 = h * h * (h * h) ^ 3 by rw [← abs_mul_abs_self h]; ring] at T
  generalize hw : h * h = w at *
  have c2 : |(1 / 24 - (d1C2 : ℝ))| ≤ 1 / 2 ^ 58 := by unfold d1C2; push_cast; norm_num [abs_le]
  have c3 : |(-1 / 720 - (d1C3 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold d1C3; push_cast; norm_num [abs_le]
  have a : |w * (w * (1 / 24 - (d1C2 : ℝ)) + w ^ 2 * (-1 / 720 - (d1C3 : ℝ)))| ≤ w * (1 / 2 ^ 58) := by
    rw [abs_mul, abs_of_nonneg w0]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) w0
    rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2)]
    have b := mul_le_mul w1 c2 (abs_nonneg _) (by norm_num)
    have d := mul_le_mul (pow_le_pow_left₀ w0 w1 2) c3 (abs_nonneg _) (by norm_num)
    exact (add_le_add b d).trans (by norm_num)
  have b : w * w ^ 3 / 40320 ≤ w * (1 / 2304 ^ 3 / 40320) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((pow_le_pow_left₀ w0 w1 3).trans (by norm_num)) (by norm_num)) w0
  have t := abs_add_le (Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720)) (w * (w * (1 / 24 - (d1C2 : ℝ)) + w ^ 2 * (-1 / 720 - (d1C3 : ℝ))))
  rw [show Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720) + w * (w * (1 / 24 - (d1C2 : ℝ)) + w ^ 2 * (-1 / 720 - (d1C3 : ℝ))) =
    Real.cos h - 1 - w * (-1 / 2 + w * ((d1C2 : ℝ) + w * (d1C3 : ℝ))) by rw [← hw]; ring] at t
  norm_num at a b t T ⊢; linarith only [a, b, t, T, w0]

theorem sin48 {h : ℝ} (hh : |h| ≤ 1 / 48) :
    |Real.sin h - h - h * (h * h) * ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * (d1S3 : ℝ)))| ≤ 1 / 2 ^ 51 * (|h| * (h * h)) := by
  have T := sin_taylor7 h
  have w0 := mul_self_nonneg h
  have w1 := sq48 hh
  rw [show |h| ^ 9 = |h| * (h * h) * (h * h) ^ 3 by rw [← abs_mul_abs_self h]; ring] at T
  have P0 : 0 ≤ |h| * (h * h) := by positivity
  have hP : |h * (h * h)| = |h| * (h * h) := by rw [abs_mul, abs_of_nonneg w0]
  have e : ∀ s : ℝ, s - (h - h ^ 3 / 6 + h ^ 5 / 120 - h ^ 7 / 5040) +
      h * (h * h) * ((-1 / 6 - (d1S1 : ℝ)) + h * h * (1 / 120 - (d1S2 : ℝ)) + (h * h) ^ 2 * (-1 / 5040 - (d1S3 : ℝ))) =
      s - h - h * (h * h) * ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * (d1S3 : ℝ))) := fun s => by ring
  have t := abs_add_le (Real.sin h - (h - h ^ 3 / 6 + h ^ 5 / 120 - h ^ 7 / 5040))
    (h * (h * h) * ((-1 / 6 - (d1S1 : ℝ)) + h * h * (1 / 120 - (d1S2 : ℝ)) + (h * h) ^ 2 * (-1 / 5040 - (d1S3 : ℝ))))
  rw [e, abs_mul, hP] at t
  generalize |h| * (h * h) = P at *
  generalize h * h = w at *
  have c1 : |(-1 / 6 - (d1S1 : ℝ))| ≤ 1 / 2 ^ 56 := by unfold d1S1; push_cast; norm_num [abs_le]
  have c2 : |(1 / 120 - (d1S2 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold d1S2; push_cast; norm_num [abs_le]
  have c3 : |(-1 / 5040 - (d1S3 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold d1S3; push_cast; norm_num [abs_le]
  have a : |(-1 / 6 - (d1S1 : ℝ)) + w * (1 / 120 - (d1S2 : ℝ)) + w ^ 2 * (-1 / 5040 - (d1S3 : ℝ))| ≤ 1 / 2 ^ 55 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2)]
    have b := mul_le_mul w1 c2 (abs_nonneg _) (by norm_num)
    have d := mul_le_mul (pow_le_pow_left₀ w0 w1 2) c3 (abs_nonneg _) (by norm_num)
    exact (add_le_add (add_le_add c1 b) d).trans (by norm_num)
  have a := mul_le_mul_of_nonneg_left a P0
  have b : P * w ^ 3 / 362880 ≤ P * (1 / 2304 ^ 3 / 362880) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((pow_le_pow_left₀ w0 w1 3).trans (by norm_num)) (by norm_num)) P0
  norm_num at a b t T ⊢; linarith only [a, b, t, T, P0]

end Mathri.Special.BesselJ.F64
