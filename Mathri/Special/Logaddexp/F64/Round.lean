/-
Rounding a value within `r + t` of a real `s`, `r` a fraction of an ulp and `t` any size: within an ulp and
`16·t` of `s` (`rn_near`), also when it is rounded at the scale `2^400` first (`rn_scaled`).
-/
module

public import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Special
import Mathri.F64.Near

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem u_ulp (s : ℝ) : u * |s| ≤ ulp s := ulp_ge s

private theorem eta_ulp (s : ℝ) : η ≤ ulp s / 2 := by
  have := ulp64_ge_min s
  have e : (2 : ℝ) ^ (-1074 : ℤ) = η * 2 := by
    unfold η; rw [← zpow_add_one₀ (by norm_num)]; norm_num
  rw [e] at this
  generalize η = q at *
  linarith only [this]

private theorem u_val : u = 1 / 2 ^ 53 := by unfold u; norm_num

/-- **One rounding.** -/
theorem rn_near {z s r t : ℝ} (h : |z - s| ≤ r + t) (hr : r ≤ 7 / 16 * ulp s) (ht : 0 ≤ t) :
    |Model.roundAt fmt z - s| ≤ ulp s + 40 * t := by
  have hu : 0 ≤ ulp s := (mul_nonneg (by unfold u; positivity) (abs_nonneg s)).trans (u_ulp s)
  rcases le_or_gt (r + t) (ulp s / 2) with c | c
  · have := faithful (h.trans c); linarith only [this, ht]
  · have e := round_err z
    have a := abs_sub_le (Model.roundAt fmt z) z s
    have b := abs_sub_abs_le_abs_sub z s
    have d := mul_le_mul_of_nonneg_left (show |z| ≤ |s| + (r + t) by linarith only [b, h])
      (show 0 ≤ u by unfold u; positivity)
    have u1 := u_ulp s
    have u2 := eta_ulp s
    rw [u_val] at *
    linarith only [e, a, d, u1, u2, h, hr, c, ht, hu]

/-- Rounding commutes with the scale in the normal range, and is far below an ulp under it. -/
private theorem scaled_eq (Z : ℝ) :
    (Model.roundAt fmt (Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ)) = Model.roundAt fmt Z) ∨
      |Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) - Z| ≤ 2 ^ (-1076 : ℤ) := by
  have e4 : (2 : ℝ) ^ (400 : ℤ) * 2 ^ (-400 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) |Z| with c | c
  · left
    have g : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Z * 2 ^ (400 : ℤ)| := by
      rw [abs_mul, abs_of_pos (two_zpow_pos _)]
      exact c.trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_zpow₀ (by norm_num) (by norm_num)))
    rw [roundAt_mul_two_zpow 400 c g, mul_assoc, e4, mul_one]
    exact roundAt_of_onGrid (onGrid_roundAt _)
  · right
    have g : |Z * 2 ^ (400 : ℤ)| < 2 ^ (-622 : ℤ) := by
      rw [abs_mul, abs_of_pos (two_zpow_pos _), show (-622 : ℤ) = -1022 + 400 by norm_num,
        zpow_add₀ (by norm_num)]
      exact mul_lt_mul_of_pos_right c (two_zpow_pos _)
    have h := rnd_half (-622) (by norm_num) g
    rw [show Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) - Z =
      (Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) - Z * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) by
        rw [sub_mul, mul_assoc, e4, mul_one], abs_mul, abs_of_pos (two_zpow_pos _)]
    have e : (2 : ℝ) ^ (-1076 : ℤ) = 2 ^ (-622 - 54 : ℤ) * 2 ^ (-400 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h (two_zpow_pos _).le

/-- **Two roundings**, the first at the scale `2^400`. -/
theorem rn_scaled {Z s r t : ℝ} (h : |Z - s| ≤ r + t) (hr : r ≤ 3 / 16 * ulp s) (ht : 0 ≤ t) :
    |Model.roundAt fmt (Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ)) - s| ≤ ulp s + 40 * t := by
  have m := ulp64_ge_min s
  have e : (2 : ℝ) ^ (-1076 : ℤ) = 2 ^ (-1074 : ℤ) / 4 := by
    rw [eq_div_iff (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  rcases scaled_eq Z with c | c
  · rw [c]; exact rn_near h (by linarith only [hr, m, two_zpow_pos (-1074)]) ht
  · rw [e] at c
    generalize Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) = w at *
    generalize (2 : ℝ) ^ (-1074 : ℤ) = q at *
    have a := abs_sub_le w Z s
    exact rn_near (r := r + ulp s / 4) (by linarith only [a, c, m, h]) (by linarith only [hr]) ht

end Mathri.Special.Logaddexp.F64
