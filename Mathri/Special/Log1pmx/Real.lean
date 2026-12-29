/-
`log(1 + x) - x` on the reals: its series below `1/16` (`tay_near`), its size there (`near_ge`) and near 0
(`tiny_near`), and the cancellation of `log(1 + x)` against `x` from `1/16` on (`far_ratio`).
-/
module

public import Mathri.Special.Log1pmx.Spec
import Mathri.Log1p.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.Log1pmx

/-- The polynomial of degree 12, `c_k = (-1)^k/(k + 3)`. -/
noncomputable def tayT (x : ℝ) : ℝ :=
  1/3 + -1/4 * x + 1/5 * x ^ 2 + -1/6 * x ^ 3 + 1/7 * x ^ 4 + -1/8 * x ^ 5 + 1/9 * x ^ 6 + -1/10 * x ^ 7 +
    1/11 * x ^ 8 + -1/12 * x ^ 9 + 1/13 * x ^ 10 + -1/14 * x ^ 11 + 1/15 * x ^ 12

/-- **The series** below `1/16`. -/
theorem tay_near {x : ℝ} (hx : |x| ≤ 1 / 16) :
    |log1pmxR x - (-(x ^ 2 / 2) + x ^ 3 * tayT x)| ≤ x ^ 2 / 2 ^ 58 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith only [hx]
  have h := Real.abs_log_sub_add_sum_range_le hx1 16
  have e : log1pmxR x - (-(x ^ 2 / 2) + x ^ 3 * tayT x) =
      ((∑ i ∈ Finset.range 16, (-x) ^ (i + 1) / (i + 1)) + Real.log (1 - -x)) + -(x ^ 16 / 16) := by
    unfold log1pmxR tayT
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add]; push_cast; ring
  rw [e]
  have h0 := abs_nonneg x
  have h2 : 0 ≤ |x| ^ 2 := by positivity
  have p14 : |x| ^ 14 ≤ (1 / 16) ^ 14 := pow_le_pow_left₀ h0 hx 14
  have p15 : |x| ^ 15 ≤ (1 / 16) ^ 15 := pow_le_pow_left₀ h0 hx 15
  have k1 : |-(x ^ 16 / 16)| ≤ |x| ^ 2 * ((1 / 16) ^ 14 / 16) := by
    rw [abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      show |x| ^ 16 / 16 = |x| ^ 2 * (|x| ^ 14 / 16) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [p14]) h2
  have k2 : |x| ^ 17 / (1 - |x|) ≤ |x| ^ 2 * ((1 / 16) ^ 15 * (16 / 15)) := by
    rw [div_le_iff₀ (by linarith only [hx]), show |x| ^ 17 = |x| ^ 2 * |x| ^ 15 by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (p15.trans ?_) h2
    have : (15 : ℝ) / 16 ≤ 1 - |x| := by linarith only [hx]
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ (1 / 16) ^ 15 * (16 / 15))
    linarith only [this]
  rw [abs_neg] at h
  refine (abs_add_le _ _).trans ((add_le_add (h.trans k2) k1).trans ?_)
  rw [sq_abs] at *
  rw [← sq_abs x]
  rw [← sub_nonneg] at *
  norm_num at *
  nlinarith only [h2]

/-- `-x²/2` near 0. -/
theorem sq_near {x : ℝ} (hx : |x| ≤ 1 / 16) :
    |log1pmxR x + x ^ 2 / 2| ≤ x ^ 2 * (|x| / 2) := by
  have h := Mathri.Log1p.log1p_ser (x := x) (by linarith only [hx])
  have h0 := abs_nonneg x
  have e : log1pmxR x + x ^ 2 / 2 = (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) + x ^ 3 / 3 := by
    unfold log1pmxR; ring
  rw [e, ← sq_abs x]
  rw [← sq_abs x] at h
  refine (abs_add_le _ _).trans ?_
  have k : |x ^ 3 / 3| = |x| ^ 3 / 3 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have p4 : |x| ^ 4 ≤ |x| ^ 3 * (1 / 16) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hx (by positivity)
  have p3 : 0 ≤ |x| ^ 3 := by positivity
  rw [k, show |x| ^ 2 * (|x| / 2) = |x| ^ 3 / 2 by ring]
  linarith only [h, p4, p3]

/-- The size of the result below `1/16`. -/
theorem near_ge {x : ℝ} (hx : |x| ≤ 1 / 16) : 45 / 100 * x ^ 2 ≤ |log1pmxR x| := by
  have h := sq_near hx
  have h2 := sq_nonneg x
  have k := mul_le_mul_of_nonneg_left (show |x| / 2 ≤ 1 / 32 by linarith only [hx]) h2
  have := (abs_le.1 h).2
  refine le_trans ?_ (neg_le_abs _)
  linarith only [this, k, h2]

/-- **The cancellation** from `1/16` on: at most a factor 40. -/
theorem far_ratio {x : ℝ} (h1 : -1 < x) (hx : 1 / 16 ≤ |x|) :
    |Real.log (1 + x)| ≤ 40 * |log1pmxR x| := by
  unfold log1pmxR
  have hp : 0 < 1 + x := by linarith only [h1]
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [h0])
    have a := Mathri.Log1p.log1p_ser (x := 1 / 16) (by norm_num [abs_le])
    have a' := (abs_le.1 a).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at a'
    norm_num at a'
    have b := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0 : ℝ) < 17 / 16))
    rw [Real.log_div hp.ne' (by norm_num)] at b
    rw [abs_of_nonneg hl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    linarith only [a', b, hx]
  · rw [abs_of_neg h0] at hx
    have k := Real.log_le_sub_one_of_pos hp
    -- `log(1 + x) ≤ x - x²/2`
    have hs := sum_le_hasSum (Finset.range 2) (fun i _ => by
      have : 0 ≤ -x := by linarith only [h0]
      positivity) (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by
        rw [abs_neg, abs_of_neg h0]; linarith only [h1]))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at hs
    norm_num at hs
    have hy : -x / 16 ≤ x ^ 2 := by nlinarith only [hx]
    have hl : Real.log (1 + x) < 0 := by linarith only [k, h0]
    rw [abs_of_neg hl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    linarith only [hs, hy, h0]

end Mathri.Special.Log1pmx
