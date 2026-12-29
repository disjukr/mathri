/-
The logarithm of `tiny`'s pole: `L D Y = log((D + Y)²/|D² - Y²|)/2` is `b·tL b D`, and `q·R(-q²)` for `q` the smaller over the larger;
what an error of `|D² - Y²|` changes (`lg_ratio`), and a common factor of `Y` and the result where `Y` is large (`lg_far`).
-/
module

public import Mathri.Special.Real.EllPTau
import Mathri.Special.Ellint3.F64.Term
import Mathri.Special.Ellint3.F64.Zb
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real _root_.Real

variable {D Y : ℝ}

/-- `atanh` of the smaller over the larger. -/
noncomputable def lgR (D Y : ℝ) : ℝ := log ((D + Y) * (D + Y) / |D ^ 2 - Y ^ 2|) / 2

theorem lgR_tL (D0 : 0 < D) (Y0 : 0 < Y) (h : D ^ 2 - Y ^ 2 ≠ 0) : tL Y D = lgR D Y / Y := by
  unfold tL lgR
  have P := abs_pos.2 h
  rw [show 1 + 2 * min Y D * (max Y D + min Y D) / |D ^ 2 - Y ^ 2| = (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2| by
    rw [eq_div_iff P.ne', add_mul, div_mul_cancel₀ _ P.ne', one_mul]
    rcases le_total Y D with c | c
    · rw [min_eq_left c, max_eq_right c, abs_of_nonneg (by nlinarith only [c, Y0])]; ring
    · rw [min_eq_right c, max_eq_left c, abs_of_nonpos (by nlinarith only [c, D0])]; ring]
  field_simp

private theorem lg_div {D Y q : ℝ} (Y0 : 0 < Y) (q0 : 0 < q) (q1 : q < 1) (h : D = q * Y) :
    q * rcI (-(q * q)) = lgR D Y ∧ q * rcI (-(q * q)) = lgR Y D := by
  have a : q * rcI (-(q * q)) = log ((1 + q) * (1 + q) / (1 - q * q)) / 2 := by
    rw [(rcI_log q0 q1 rfl).1, ← sub_eq_add_neg]; field_simp
  have p : 0 < 1 - q * q := by nlinarith only [q0, q1]
  have e : |D ^ 2 - Y ^ 2| = Y ^ 2 * (1 - q * q) := by
    rw [h, show (q * Y) ^ 2 - Y ^ 2 = -(Y ^ 2 * (1 - q * q)) by ring, abs_neg, abs_of_pos (by positivity)]
  have k : (D + Y) * (D + Y) / |D ^ 2 - Y ^ 2| = (1 + q) * (1 + q) / (1 - q * q) := by rw [e, h]; field_simp; ring
  unfold lgR
  exact ⟨by rw [a, k], by rw [a, abs_sub_comm, add_comm Y D, k]⟩

theorem lgR_ser (D0 : 0 < D) (Y0 : 0 < Y) (h : D ≠ Y) : min D Y / max D Y * rcI (-(min D Y / max D Y * (min D Y / max D Y))) = lgR D Y := by
  rcases lt_or_gt_of_ne h with c | c
  · rw [min_eq_left c.le, max_eq_right c.le]
    exact (lg_div Y0 (div_pos D0 Y0) ((div_lt_one Y0).2 c) (by field_simp)).1
  · rw [min_eq_right c.le, max_eq_left c.le]
    exact (lg_div D0 (div_pos Y0 D0) ((div_lt_one D0).2 c) (by field_simp)).2

/-- `lgR ≥ q`. -/
theorem lgR_pos (D0 : 0 < D) (Y0 : 0 < Y) (h : D ≠ Y) : 0 < lgR D Y := by
  rw [← lgR_ser D0 Y0 h]
  have m := lt_min D0 Y0
  have M : 0 < max D Y := lt_max_of_lt_left D0
  have q1 : min D Y / max D Y < 1 := (div_lt_one M).2 (by
    rcases lt_or_gt_of_ne h with c | c
    · rw [min_eq_left c.le, max_eq_right c.le]; exact c
    · rw [min_eq_right c.le, max_eq_left c.le]; exact c)
  have q0 := div_pos m M
  generalize min D Y / max D Y = q at *
  have := rcI_one (e := -(q * q)) (by nlinarith only [q0, q1]) (by nlinarith only [q0])
  exact mul_pos q0 (by linarith only [this])

/-- An error of the denominator, by its size against `δ`. -/
theorem lg_ratio {A w P δ : ℝ} (A0 : 0 < A) (P0 : 0 < P) (d0 : 0 < δ) (h : |w - P| ≤ δ) (hw : δ / 4 ≤ w) : |log (A / w) - log (A / P)| ≤ 5 * (δ / P) := by
  have w0 : 0 < w := by linarith only [hw, d0]
  have h := abs_le.1 h
  have e : log (A / w) - log (A / P) = log (P / w) := by
    rw [log_div A0.ne' w0.ne', log_div A0.ne' P0.ne', log_div P0.ne' w0.ne']; ring
  have e' : log (P / w) = -log (w / P) := by rw [log_div P0.ne' w0.ne', log_div w0.ne' P0.ne']; ring
  have r : 0 < δ / P := div_pos d0 P0
  rw [e, abs_le]
  constructor
  · have a := log_le_sub_one_of_pos (div_pos w0 P0)
    have b : w / P ≤ 1 + δ / P := by rw [← div_self P0.ne', ← add_div]; exact div_le_div_of_nonneg_right (by linarith only [h.2]) P0.le
    rw [e']; linarith only [a, b, r]
  · rcases le_or_gt (2 * δ) P with c | c
    · have a := log_le_sub_one_of_pos (div_pos P0 w0)
      have b : P / w - 1 ≤ 2 * (δ / P) := by
        rw [← mul_div_assoc, div_sub_one w0.ne', div_le_div_iff₀ w0 P0]
        have := mul_le_mul_of_nonneg_right (show P - w ≤ δ by linarith only [h.1]) P0.le
        have := mul_le_mul_of_nonneg_left (show P ≤ 2 * w by linarith only [h.1, c]) d0.le
        linarith only [‹(P - w) * P ≤ δ * P›, this]
      linarith only [a, b, r]
    · have t : 1 / 2 < δ / P := by rw [lt_div_iff₀ P0]; linarith only [c]
      have a := log_le_log (div_pos P0 w0) (show P / w ≤ 2 ^ 3 by rw [div_le_iff₀ w0]; linarith only [hw, c])
      rw [log_pow] at a
      have := log_two_lt_d9
      push_cast at a
      linarith only [a, this, t]

/-- `Y` and the result times `c`, where `Y·c` is large. -/
theorem lg_far {c : ℝ} (D0 : 0 < D) (D1 : D ≤ 1) (c0 : 0 < c) (c1 : c ≤ 1) (h : 2 ^ 62 ≤ Y * c) : |lgR D (Y * c) * c - lgR D Y| ≤ 1 / 2 ^ 100 * lgR D Y := by
  have Z0 : 0 < Y * c := lt_of_lt_of_le (by positivity) h
  have Y0 : 0 < Y := pos_of_mul_pos_left Z0 c0.le
  have YZ : Y * c ≤ Y := mul_le_of_le_one_right Y0.le c1
  have big : (1 : ℝ) < 2 ^ 62 := by norm_num
  have k : ∀ Z, 2 ^ 62 ≤ Z → ∃ a, 1 ≤ a ∧ a ≤ 1 + 1 / 2 ^ 120 ∧ lgR D Z = D / Z * a := fun Z hZ => by
    have Z1 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
    have q0 := div_pos D0 Z1
    have q1 : D / Z ≤ 1 / 2 ^ 62 := div_le_div₀ zero_le_one D1 (by positivity) hZ
    have q2 : D / Z * (D / Z) ≤ 1 / 2 ^ 124 := (mul_le_mul q1 q1 q0.le (by positivity)).trans (by norm_num)
    refine ⟨rcI (-(D / Z * (D / Z))), ?_, ?_, ((lg_div Z1 q0 (q1.trans_lt (by norm_num)) (by field_simp)).1).symm⟩
    · exact rcI_one (by norm_num at q2 ⊢; linarith only [q2]) (by linarith only [mul_pos q0 q0])
    · have m := mul_pos q0 q0
      have := (abs_le.1 (rcI_two (e := -(D / Z * (D / Z))) (by rw [abs_neg, abs_of_pos m]; norm_num at q2 ⊢; linarith only [q2]))).2
      have s := mul_le_mul q2 q2 m.le (by positivity)
      rw [show (-(D / Z * (D / Z))) ^ 2 = D / Z * (D / Z) * (D / Z * (D / Z)) by ring] at this
      norm_num at q2 s this ⊢; linarith only [q2, s, this]
  obtain ⟨a, a0, a1, ea⟩ := k _ h
  obtain ⟨b, b0, b1, eb⟩ := k _ (h.trans YZ)
  have q := div_pos D0 Y0
  rw [ea, eb, show D / (Y * c) * a * c - D / Y * b = D / Y * (a - b) by field_simp, abs_mul, abs_of_pos q]
  have : |a - b| ≤ 1 / 2 ^ 120 := by rw [abs_le]; constructor <;> linarith only [a0, a1, b0, b1]
  have := mul_le_mul_of_nonneg_left (this.trans (show _ ≤ 1 / 2 ^ 100 * b by norm_num; linarith only [b0])) q.le
  linarith only [this]

end Mathri.Special.Ellint3.F64
