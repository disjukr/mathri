/-
More of the pairs of `Mathri.Special.F64.Wp`: a pair against its own value (`Wp.self`), against a number near by (`Wp.tr`), and times a
power of 2 (`Wp.sc`).
-/
module

public import Mathri.Special.F64.WpMul
import Mathri.Special.F64.RootScale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Special.RootFaithful FloatLib.Floats

set_option exponentiation.threshold 2000

variable {k l j : ℝ} {n : ℕ} {p : Pair} {X Y : ℝ}

/-- What a pair is worth. -/
noncomputable def pvl (p : Pair) : ℝ := val p.1 + val p.2

/-- The value against the number. -/
theorem Wp.near (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) : |pvl p - X| ≤ 1 / 2 ^ 53 * |X| :=
  h.err.trans (mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hk ⊢; linarith only [hk]) (abs_nonneg X))

/-- A change of the number. -/
theorem Wp.tr (h : Wp k l n p Y) (hXY : |Y - X| ≤ j / 2 ^ 100 * |X|) (hj : j ≤ 2 ^ 47) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 47) (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 10) :
    Wp (k + j + 1) (l + 1 / 2 ^ 20) (n + 1) p X := by
  have X0 := abs_nonneg X
  have jj : j / 2 ^ 100 * |X| ≤ 1 / 2 ^ 53 * |X| := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hj ⊢; linarith only [hj]) X0
  have a := abs_sub_abs_le_abs_sub Y X
  have a' := abs_sub_abs_le_abs_sub X Y
  rw [abs_sub_comm X] at a'
  have hY : |Y| ≤ (1 + 1 / 2 ^ 53) * |X| := by linarith only [a, hXY, jj]
  have hY' : (1 - 1 / 2 ^ 53) * |X| ≤ |Y| := by linarith only [a', hXY, jj]
  have P : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨h.fh, h.fl, ?_, ?_, ?_, ?_⟩
  · rcases h.lo with g | g
    · left
      rw [g, abs_zero] at hY'
      exact abs_eq_zero.1 (le_antisymm (by linarith only [hY', X0]) X0)
    · right
      rw [pow_succ, show (1 : ℝ) / (2 ^ n * 2) = 1 / 2 ^ n / 2 by field_simp]
      linarith only [g, hY, X0, (by positivity : (0 : ℝ) < 1 / 2 ^ n)]
  · rw [pow_succ]; linarith only [h.hi, hY', X0, P]
  · have := mul_le_mul_of_nonneg_left hY (show 0 ≤ l / 2 ^ 53 by positivity)
    have t := mul_le_mul_of_nonneg_right (show l / 2 ^ 53 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 20 / 2 ^ 53 by norm_num at hl ⊢; linarith only [hl]) X0
    refine h.ln.trans ?_
    rw [show (l + 1 / 2 ^ 20) / 2 ^ 53 * |X| = l / 2 ^ 53 * |X| + 1 / 2 ^ 20 / 2 ^ 53 * |X| by ring]
    linarith only [this, t]
  · have := mul_le_mul_of_nonneg_left hY (show 0 ≤ k / 2 ^ 100 by positivity)
    have t := mul_le_mul_of_nonneg_right (show k / 2 ^ 100 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 100 by norm_num at hk ⊢; linarith only [hk]) X0
    have s := abs_sub_le (val p.1 + val p.2) Y X
    have e := h.err
    rw [show (k + j + 1) / 2 ^ 100 * |X| = k / 2 ^ 100 * |X| + j / 2 ^ 100 * |X| + 1 / 2 ^ 100 * |X| by ring]
    linarith only [this, t, s, e, hXY]

/-- A pair against its own value. -/
theorem Wp.self (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 10) : Wp 0 (l + 1 / 2 ^ 20) (n + 1) p (pvl p) := by
  have h' : Wp 0 (l + 1 / 2 ^ 21) (n + 1) p (pvl p) := by
    have X0 := abs_nonneg X
    have e := h.near hk
    have a := abs_sub_abs_le_abs_sub (pvl p) X
    have a' := abs_sub_abs_le_abs_sub X (pvl p)
    rw [abs_sub_comm X] at a'
    have hY : |pvl p| ≤ (1 + 1 / 2 ^ 53) * |X| := by linarith only [a, e]
    have hY' : (1 - 1 / 2 ^ 53) * |X| ≤ |pvl p| := by linarith only [a', e]
    refine ⟨h.fh, h.fl, ?_, ?_, ?_, ?_⟩
    · rcases h.lo with g | g
      · left; rw [g, abs_zero] at hY
        exact abs_eq_zero.1 (le_antisymm (by linarith only [hY]) (abs_nonneg _))
      · right
        rw [pow_succ, show (1 : ℝ) / (2 ^ n * 2) = 1 / 2 ^ n / 2 by field_simp]
        linarith only [g, hY', X0]
    · rw [pow_succ]; linarith only [h.hi, hY, X0]
    · refine h.ln.trans ?_
      have q : l * |X| ≤ (l + 1 / 2 ^ 21) * |pvl p| := by
        have s := mul_le_mul_of_nonneg_left hY' (show 0 ≤ l + 1 / 2 ^ 21 by positivity)
        have t := mul_le_mul_of_nonneg_right hl X0
        linarith only [s, t, X0]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right q (by positivity)
    · change |pvl p - pvl p| ≤ _; rw [sub_self, abs_zero]; positivity
  exact h'.mono le_rfl (by norm_num) le_rfl

/-- `p·x`. -/
def pSc (p : Pair) (x : Binary64) : Pair := (p.1 * x, p.2 * x)

/-- **A power of 2.** -/
theorem Wp.sc {c : Binary64} {i : ℕ} (h : Wp k l n p X) (fc : Fin64 c) (hc : val c = 2 ^ i) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hn : n + i ≤ 900) :
    Wp k l (n + i) (pSc p c) (X * 2 ^ i) := by
  have P : (0 : ℝ) < 2 ^ i := by positivity
  have P1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have X0 := abs_nonneg X
  obtain ⟨s1, -⟩ := h.head_size hk hl
  have s2 := h.ln.trans (mul_le_mul_of_nonneg_right (wp_cap hl) X0)
  have aX : |X * 2 ^ i| = |X| * 2 ^ i := by rw [abs_mul, abs_of_pos P]
  have big : |X| * 2 ^ i ≤ 2 ^ 900 := (mul_le_mul_of_nonneg_right h.hi P.le).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hn)
  have one : ∀ {x : Binary64}, Fin64 x → |val x| ≤ 2 * |X| → Fin64 (x * c) ∧ val (x * c) = val x * 2 ^ i := fun {x} fx hx => by
    have b : |val x * val c| ≤ 2 ^ 1000 := by
      rw [hc, abs_mul, abs_of_pos P]
      have := mul_le_mul_of_nonneg_right hx P.le
      linarith only [this, big, (by norm_num : (2 : ℝ) * 2 ^ 900 ≤ 2 ^ 1000)]
    obtain ⟨f, v, -⟩ := op_mul fx fc b
    refine ⟨f, ?_⟩
    rw [v, hc]
    have := onGrid_scale_up (m := i) (onGrid_val fx) (by positivity)
    rw [zpow_natCast] at this
    exact roundAt_of_onGrid this
  obtain ⟨f1, v1⟩ := one h.fh (by linarith only [s1, X0])
  obtain ⟨f2, v2⟩ := one h.fl (by linarith only [s2, X0])
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · rcases h.lo with g | g
    · left; rw [g, zero_mul]
    · right; rw [aX]
      have a := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ n) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right n i))
      have := mul_le_mul_of_nonneg_left P1 X0
      linarith only [a, g, this]
  · rw [aX, pow_add]; exact mul_le_mul_of_nonneg_right h.hi P.le
  · change |val (p.2 * c)| ≤ _
    rw [v2, aX, abs_mul, abs_of_pos P, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.ln P.le
  · change |val (p.1 * c) + val (p.2 * c) - _| ≤ _
    rw [v1, v2, aX, ← mul_assoc, show val p.1 * 2 ^ i + val p.2 * 2 ^ i - X * 2 ^ i = (val p.1 + val p.2 - X) * 2 ^ i by ring, abs_mul, abs_of_pos P]
    exact mul_le_mul_of_nonneg_right h.err P.le

end Mathri.Special.F64
