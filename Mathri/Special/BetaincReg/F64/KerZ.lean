/-
Where the kernel returns zero: `I_x(A, B)` is below `2^-1600` for `R ≥ 1499` (`far_le`), and so is what the front factor is a factor of for an exponent below
`-1730` (`low_I`, `low_P`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics

set_option exponentiation.threshold 2000

variable {A B x : ℝ}

/-- An upper bound by the front factor. -/
theorem inc_up (hA : 8 ≤ A) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < x) (h1 : x < 1) (h : 14 ≤ (1 - x) * A) : betainc A B x ≤ srT A B (1 - x) * (2 * B / ((1 - x) * A)) := by
  have A0 : 0 < A := by linarith only [hA]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have s := srS_le (A := B) (B := A) (k := 0) hB A0 h0 h1 (ρ := 1 - (1 - x) / 2) (by linarith only [y0]) (fun j _ => by
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    rw [srr, div_le_iff₀ (by linarith only [A0, j0])]
    have := mul_nonneg y0.le j0
    have t := mul_nonneg h0.le (by linarith only [B8] : 0 ≤ 8 - B)
    linarith only [this, t, h, h1, y0, h0])
  rw [inc_eq hB A0 h0 h1]
  have T := srT_pos (A := B) (B := A) hB A0 h0 h1
  refine (mul_le_mul_of_nonneg_left s T.le).trans (le_of_eq ?_)
  rw [srT_dn, sub_sub_cancel, srT]
  field_simp

/-- `ln x` against `(1-x)/(1+x)`. -/
theorem log_mid (h0 : 0 < x) (h1 : x < 1) : Real.log x ≤ -(2 * (1 - x) / (1 + x)) := by
  have h := Real.le_log_one_add_of_nonneg (x := 1 / x - 1) (by have := (one_le_div h0).2 h1.le; linarith only [this])
  rw [add_sub_cancel, one_div, Real.log_inv] at h
  have e : 2 * (x⁻¹ - 1) / (x⁻¹ - 1 + 2) = 2 * (1 - x) / (1 + x) := by
    have : x⁻¹ - 1 + 2 = (1 + x) / x := by field_simp; ring
    rw [this]; field_simp
  rw [e] at h
  linarith only [h]

/-- **Far out.** -/
theorem far_le {c : ℕ} (hc : c < 8) (cB : c ≤ B) (Bc : B < c + 1) (hA : 8 ≤ A) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) (hG : ggG c A B ≤ 4)
    (hR : 1499 ≤ 2 * (A + (B - 1) / 2) * (1 - x) / (1 + x)) : betainc A B x ≤ 1 / 2 ^ 1600 := by
  have c7 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hc
  have B8 : B ≤ 8 := by linarith only [Bc, c7]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have x1 : 0 < 1 + x := by linarith only [h0]
  obtain ⟨l, hl⟩ : ∃ l, l = A + (B - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = 2 * l * (1 - x) / (1 + x) := ⟨_, rfl⟩
  rw [← hl, ← hR'] at hR
  have l0 : 0 < l := by linarith only [hl, hA, hB]
  have eR : R * (1 + x) = 2 * l * (1 - x) := by rw [hR', div_mul_cancel₀ _ x1.ne']
  have s0 : 0 < l * (1 - x) := mul_pos l0 y0
  have s1 : l * (1 - x) ≤ R := by
    have := mul_le_mul_of_nonneg_left h1.le (by linarith only [hR] : 0 ≤ R)
    linarith only [this, eR]
  have s2 : R ≤ 2 * (l * (1 - x)) := by
    have := mul_nonneg (by linarith only [hR] : 0 ≤ R) h0.le
    linarith only [this, eR]
  have l1 : 749 ≤ l := by
    have := mul_nonneg l0.le h0.le
    linarith only [this, s2, hR]
  have A9 : 99 / 100 * l ≤ A := by linarith only [hl, l1, B8]
  have w : 700 ≤ (1 - x) * A := by
    have := mul_le_mul_of_nonneg_left A9 y0.le
    linarith only [this, s2, hR]
  have l2 := Mathri.Real.log2_pos
  have l3 : 69 / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have l4 : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  -- the two logarithms
  have t1 : Real.logb 2 x * A ≤ -(14 / 10 * R) := by
    have g := log_mid h0 h1
    have q0 : 0 ≤ 2 * (1 - x) / (1 + x) := by positivity
    have : Real.log x * A ≤ -(99 / 100 * R) := by
      have a := mul_le_mul_of_nonneg_right g (by linarith only [hA] : 0 ≤ A)
      have b := mul_le_mul_of_nonneg_left A9 q0
      have e : 2 * (1 - x) / (1 + x) * (99 / 100 * l) = 99 / 100 * R := by rw [hR']; ring
      linarith only [a, b, e]
    rw [Real.logb, div_mul_eq_mul_div, div_le_iff₀ l2]
    have := mul_le_mul_of_nonneg_left l4 (by linarith only [hR] : 0 ≤ R)
    linarith only [this, ‹Real.log x * A ≤ _›, hR]
  have t2 : Real.logb 2 (l * (1 - x)) * B ≤ 8 * (11 + 3 / 2 * (R / 2048)) := by
    have a : Real.logb 2 (l * (1 - x)) ≤ 11 + 3 / 2 * (R / 2048) := by
      refine (Real.logb_le_logb_of_le (by norm_num) s0 s1).trans ?_
      have r0 : 0 < R / 2048 := by linarith only [hR]
      have e : R = 2 ^ 11 * (R / 2048) := by ring
      rw [e, Real.logb_mul (by norm_num) r0.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), ← e]
      have := Real.log_le_sub_one_of_pos r0
      have k : Real.logb 2 (R / 2048) ≤ 3 / 2 * (R / 2048) := by
        rw [Real.logb, div_le_iff₀ l2]
        have := mul_le_mul_of_nonneg_left l3 r0.le
        linarith only [this, ‹Real.log (R / 2048) ≤ _›, r0]
      push_cast
      linarith only [k]
    have p : 0 ≤ 11 + 3 / 2 * (R / 2048) := by linarith only [hR]
    exact (mul_le_mul_of_nonneg_right a hB.le).trans (by linarith only [mul_le_mul_of_nonneg_left B8 p])
  have t3 : -(kcV c * (B - c - 1 / 2)) ≤ 3 := by
    obtain ⟨-, k1, k2, -⟩ := kc_ok hc
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left (by linarith only [cB] : -(B - c - 1 / 2) ≤ 1) k1).trans ?_
    linarith only [k2]
  have e := frT_eq c A hA hB h0 y0
  rw [← hl] at e
  have up := inc_up hA hB B8 h0 h1 (by linarith only [w])
  rw [srT_eq (by linarith only [hA]) hB, sub_sub_cancel, mul_comm ((1 - x) ^ B), ← e] at up
  have X : (2 : ℝ) ^ (Real.logb 2 x * A + Real.logb 2 (l * (1 - x)) * B - kcV c * (B - c - 1 / 2)) ≤ 1 / 2 ^ 1610 := by
    have : (1 : ℝ) / 2 ^ 1610 = 2 ^ (-1610 : ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]; congr 1; exact_mod_cast (Real.rpow_natCast 2 1610).symm
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [t1, t2, t3, hR])
  have G0 : 0 < ggG c A B := Real.exp_pos _
  have q : 2 * B / ((1 - x) * A) ≤ 1 := by rw [div_le_one (by linarith only [w])]; linarith only [w, B8]
  have q0 : 0 ≤ 2 * B / ((1 - x) * A) := div_nonneg (by linarith only [hB]) (by linarith only [w])
  refine up.trans ((mul_le_mul (mul_le_mul X hG G0.le (by positivity)) q q0 (by positivity)).trans ?_)
  norm_num

/-- `2^X` below a power. -/
theorem two_low {X : ℝ} (h : X ≤ -1730) : (2 : ℝ) ^ X ≤ 1 / 2 ^ 1730 := by
  have : (1 : ℝ) / 2 ^ 1730 = 2 ^ (-1730 : ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]; congr 1; exact_mod_cast (Real.rpow_natCast 2 1730).symm
  rw [this]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- A small front factor. -/
theorem low_T {c : ℕ} {f : ℝ} (hA : 8 ≤ A) (hB : 0 < B) (h0 : 0 < x) (h1 : x < 1) (hG : ggG c A B ≤ 4)
    (hX : frX c A B (Real.logb 2 ((A + (B - 1) / 2) * (1 - x))) x ≤ -1730)
    (f0 : 0 ≤ f) (f1 : f ≤ 2 ^ 70) : srT A B (1 - x) * f ≤ 1 / 2 ^ 1600 := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  rw [srT_eq (by linarith only [hA]) hB, sub_sub_cancel, mul_comm ((1 - x) ^ B), ← frT_eq c A hA hB h0 y0]
  have G0 : 0 < ggG c A B := Real.exp_pos _
  refine (mul_le_mul (mul_le_mul (two_low hX) hG G0.le (by positivity)) f1 f0 (by positivity)).trans ?_
  rw [show (1 : ℝ) / 2 ^ 1600 = 1 / 2 ^ 1730 * 2 ^ 130 by rw [show (1730 : ℕ) = 1600 + 130 by norm_num, pow_add]; field_simp]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

end Mathri.Special.BetaincReg.F64
