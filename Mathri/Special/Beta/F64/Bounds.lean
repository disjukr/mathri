/-
The size of `log B(a, b)` at the ends of its binary64 programs (docs/beta64.md), `a ≥ b > 0`: `log(1/a + 1/b)` for a tiny `b`
(`lB_tiny`), at most `59` for `b ≥ 2^-70` (`lB_top`), below `-746` for `b ≥ 2^11` (`lB_low`), and, for `b ≥ 2^64`, the homogeneous
`-lam a b` (`lB_huge`).
-/
module

public import Mathri.Special.Beta.F64.FarBound
import Mathri.Special.Beta.F64.Small
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.Special.Digamma

set_option exponentiation.threshold 2000

private theorem lG_1 : lG 1 = 0 := by unfold lG; rw [Real.Gamma_one, Real.log_one]
private theorem lG_2 : lG 2 = 0 := by unfold lG; rw [Real.Gamma_two, Real.log_one]

/-- `log Γ(1 + b)` for a small `b`. -/
private theorem lG_1p {b : ℝ} (h0 : 0 < b) (h1 : b ≤ 1 / 8) : |lG (1 + b)| ≤ 2 / 3 * b := by
  have h := lG_move (t := 1) (h := b) (K := 2 / 3) one_pos (by linarith only [h0]) (fun x hx hy => psi_one
    (by rw [min_eq_left (by linarith only [h0])] at hx; linarith only [hx])
    (by rw [max_eq_right (by linarith only [h0])] at hy; linarith only [hy, h1]))
  rwa [lG_1, sub_zero, abs_of_pos h0] at h

/-- Convexity, on a unit step. -/
private theorem lG_up {t b : ℝ} (ht : 0 < t) (h0 : 0 ≤ b) (h1 : b ≤ 1) : lG (t + b) ≤ lG t + b * Real.log t := by
  have h := Real.convexOn_log_Gamma.2 (x := t) (y := t + 1) ht (show (0 : ℝ) < t + 1 by linarith only [ht])
    (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, Function.comp] at h
  have e := lG_step ht
  rw [add_comm] at e
  rw [show (1 - b) * t + b * (t + 1) = t + b by ring] at h
  have h' : lG (t + b) ≤ (1 - b) * lG t + b * lG (t + 1) := h
  rw [e] at h'
  linarith only [h']

/-- The slope from below. -/
private theorem lG_dn {t b : ℝ} (ht : 1 ≤ t) (h0 : 0 < b) : lG t - 2 / 3 * b ≤ lG (t + b) := by
  have t0 : 0 < t := by linarith only [ht]
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope lG psi (show t < t + b by linarith only [h0])
    (fun x hx => (hasDerivAt_lG (t0.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => hasDerivAt_lG (t0.trans hx.1))
  have p1 := (abs_le.1 (psi_one (t := 1) (by norm_num) (by norm_num))).1
  have p2 := p1.trans (psi_mono one_pos (ht.trans hc.1.le))
  rw [e, add_sub_cancel_left, le_div_iff₀ h0] at p2
  linarith only [p2]

/-- **A tiny `b`**. -/
theorem lB_tiny {a b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2 ^ 70) (hab : b ≤ a) (ha : a ≤ 2 ^ 1024) :
    |lB a b - Real.log (1 / a + 1 / b)| ≤ 7 / 10 / 2 ^ 60 := by
  have a0 : 0 < a := hb.trans_le hab
  have h1 := abs_le.1 (lG_1p hb (hb1.trans (by norm_num)))
  have h2 := lG_up (t := 1 + a) (b := b) (by linarith only [a0]) hb.le (hb1.trans (by norm_num))
  have h3 := lG_dn (t := 1 + a) (by linarith only [a0]) hb
  have hl : Real.log (1 + a) ≤ 711 := by
    have := Real.log_le_log (by linarith only [a0]) (show 1 + a ≤ 2 ^ 1025 by
      have e : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [pow_succ]; ring
      rw [e]; linarith only [ha, one_le_pow₀ (n := 1024) (by norm_num : (1 : ℝ) ≤ 2)])
    rw [Real.log_pow] at this
    push_cast at this
    linarith only [this, Mathri.Real.log2_lt]
  have h4 := mul_le_mul_of_nonneg_left hl hb.le
  rw [lB_two a0 hb, show 1 + (a + b) = 1 + a + b by ring, abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2, h3, h4, hb1, hb]

/-- **A small `b`**, for binary32. -/
theorem lB_small {a b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 2 ^ 30) (hab : b ≤ a) (ha : a ≤ 2 ^ 128) :
    |lB a b - Real.log (1 / a + 1 / b)| ≤ 92 / 2 ^ 30 := by
  have a0 : 0 < a := hb.trans_le hab
  have h1 := abs_le.1 (lG_1p hb (hb1.trans (by norm_num)))
  have h2 := lG_up (t := 1 + a) (b := b) (by linarith only [a0]) hb.le (hb1.trans (by norm_num))
  have h3 := lG_dn (t := 1 + a) (by linarith only [a0]) hb
  have hl : Real.log (1 + a) ≤ 90 := by
    have := Real.log_le_log (by linarith only [a0]) (show 1 + a ≤ 2 ^ 129 by
      linarith only [ha, show (2 : ℝ) ^ 129 = 2 * 2 ^ 128 by norm_num, show (1 : ℝ) ≤ 2 ^ 128 by norm_num])
    rw [Real.log_pow] at this
    push_cast at this
    linarith only [this, Mathri.Real.log2_lt]
  have h4 := mul_le_mul_of_nonneg_left hl hb.le
  rw [lB_two a0 hb, show 1 + (a + b) = 1 + a + b by ring, abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2, h3, h4, hb1, hb]

/-- **From above**. -/
theorem lB_top {a b : ℝ} (hb : 1 / 2 ^ 70 ≤ b) (hab : b ≤ a) : lB a b ≤ 59 := by
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have a0 : 0 < a := b0.trans_le hab
  -- `Γ(a)/Γ(a + b)` falls in `a`
  have an : ∀ {u v w : ℝ}, 0 < u → 0 < w → u ≤ v → lB v w ≤ lB u w := fun {u v w} hu hw huv => by
    have hv := hu.trans_le huv
    have g := Real.log_le_log (div_pos (Real.Gamma_pos_of_pos hv) (Real.Gamma_pos_of_pos (add_pos hv hw))) (ratio_anti hu hw huv)
    rw [Real.log_div (Real.Gamma_pos_of_pos hv).ne' (Real.Gamma_pos_of_pos (add_pos hv hw)).ne',
      Real.log_div (Real.Gamma_pos_of_pos hu).ne' (Real.Gamma_pos_of_pos (add_pos hu hw)).ne'] at g
    unfold lB lG; linarith only [g]
  rcases le_total b 1 with h | h
  · refine (an b0 b0 hab).trans ?_
    have h1 : lG (1 + b) ≤ 0 := by
      have := lG_up one_pos b0.le h; rwa [lG_1, Real.log_one, mul_zero, add_zero] at this
    have h2 := lG_dn (t := 1) le_rfl (show 0 < b + b by linarith only [b0])
    rw [lG_1] at h2
    rw [lB_two b0 b0]
    have h3 := Real.log_le_log (by positivity) (show 1 / b + 1 / b ≤ 2 ^ 71 by
      have := one_div_le_one_div_of_le (by positivity) hb
      rw [one_div_one_div] at this; linarith only [this, show (2 : ℝ) ^ 71 = 2 * 2 ^ 70 by norm_num])
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith only [h1, h2, h3, h, Mathri.Real.log2_lt]
  · have h1 := an one_pos a0 h
    have e : lB 1 a = -Real.log a := by
      unfold lB; rw [lG_step a0, lG_1]; ring
    have e2 : lB a b = lB b a := by unfold lB; rw [add_comm a b]; ring
    rw [e2]
    linarith only [h1, e, Real.log_nonneg (h.trans hab)]

private theorem lam_ge {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) : b * (6931 / 10000) ≤ lam a b := by
  have a0 := hb.trans_le hab
  have h1 : 2 ≤ (a + b) / b := by rw [le_div_iff₀ hb]; linarith only [hab]
  have h2 : 1 ≤ (a + b) / a := by rw [le_div_iff₀ a0]; linarith only [hb]
  have h3 := (Mathri.Real.log2_gt.le.trans (Real.log_le_log two_pos h1))
  have h4 := mul_le_mul_of_nonneg_left h3 hb.le
  have h5 := mul_nonneg a0.le (Real.log_nonneg h2)
  unfold lam; linarith only [h4, h5]

/-- `lam` against `log B`. -/
theorem lB_lam {a b : ℝ} (hb : 16 ≤ b) (hab : b ≤ a) : |lB a b + lam a b| ≤ Real.log b / 2 + 7 / 20 := by
  have b0 : 0 < b := by linarith only [hb]
  have a0 := b0.trans_le hab
  obtain ⟨h1, h2⟩ := lB_le hb hab
  have h3 : 1 ≤ (a + b) / a := by rw [le_div_iff₀ a0]; linarith only [b0]
  have h4 : (a + b) / a ≤ 2 := by rw [div_le_iff₀ a0]; linarith only [hab]
  have h5 := Real.log_nonneg h3
  have h6 := (Real.log_le_log (by linarith only [h3]) h4).trans Mathri.Real.log2_lt.le
  have h7 := Real.log_nonneg (by linarith only [hb] : 1 ≤ b)
  unfold lam
  rw [abs_le]; constructor <;> linarith only [h1, h2, h5, h6, h7]

/-- **A large `b`**. -/
theorem lB_low {a b : ℝ} (hb : 2 ^ 11 ≤ b) (hab : b ≤ a) : lB a b ≤ -746 := by
  have b0 : 16 ≤ b := le_trans (by norm_num) hb
  have h1 := abs_le.1 (lB_lam b0 hab)
  have h2 := lam_ge (by linarith only [b0]) hab
  have h3 := Real.log_le_sub_one_of_pos (show 0 < b / 2 ^ 11 by positivity)
  rw [Real.log_div (by linarith only [b0]) (by norm_num), Real.log_pow] at h3
  push_cast at h3
  linarith only [h1.2, h2, h3, hb, Mathri.Real.log2_lt]

/-- **A huge `b`**: the rest is below the budget. -/
theorem lB_huge {a b : ℝ} (hb : 2 ^ 64 ≤ b) (hab : b ≤ a) : |lB a b + lam a b| ≤ lam a b / 2 ^ 58 ∧ b * (6931 / 10000) ≤ lam a b := by
  have b0 : 16 ≤ b := le_trans (by norm_num) hb
  have h1 := lB_lam b0 hab
  have h2 := lam_ge (by linarith only [b0]) hab
  have h3 := Real.log_le_sub_one_of_pos (show 0 < b / 2 ^ 64 by positivity)
  rw [Real.log_div (by linarith only [b0]) (by norm_num), Real.log_pow] at h3
  push_cast at h3
  refine ⟨h1.trans ?_, h2⟩
  linarith only [h2, h3, hb, Mathri.Real.log2_lt]

end Mathri.Special.Beta.F64
