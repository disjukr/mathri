/-
Errors of binary64 values counted in `2^-52` of a bound: `Ab n X x b` says that `|x| ≤ b` and that `X` is a finite
binary64 within `n·2^-52·b` of `x`; with `b = x` the error is relative (`Nr n X x`). A product, a quotient or a sum adds
one to what its operands bring, a difference multiplies it by how much of its operands cancels.
-/
module

public import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `X` is a finite binary64 within `n·2^-52·b` of `x`, `|x| ≤ b`. -/
def Ab (n : ℕ) (X : Binary64) (x b : ℝ) : Prop := Fin64 X ∧ |x| ≤ b ∧ |val X - x| ≤ n / 2 ^ 52 * b

/-- `X` is within `n·2^-52` of `x > 0`, relatively. -/
abbrev Nr (n : ℕ) (X : Binary64) (x : ℝ) : Prop := Ab n X x x

/-- The magnitudes the counts are for. -/
def Mid (x : ℝ) : Prop := 1 / 2 ^ 900 ≤ x ∧ x ≤ 2 ^ 900

theorem Mid.pos {x : ℝ} (h : Mid x) : 0 < x := lt_of_lt_of_le (by positivity) h.1

theorem mid_of {x : ℝ} {n : ℕ} (hn : n ≤ 900) (h1 : 1 / 2 ^ n ≤ x) (h2 : x ≤ 2 ^ n) : Mid x :=
  ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) h1,
    h2.trans (pow_le_pow_right₀ (by norm_num) hn)⟩

theorem mid_ge {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2 ^ 900) : Mid x := ⟨le_trans (by norm_num) h1, h2⟩

theorem Ab.mono {n m : ℕ} {X : Binary64} {x b c : ℝ} (h : Ab n X x b) (hnm : n ≤ m) (hbc : b ≤ c) : Ab m X x c := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans h.2.1
  exact ⟨h.1, h.2.1.trans hbc, h.2.2.trans (by gcongr)⟩

theorem Ab.exact {X : Binary64} (h : Fin64 X) {b : ℝ} (hb : |val X| ≤ b) (n : ℕ) : Ab n X (val X) b :=
  ⟨h, hb, by rw [sub_self, abs_zero]; have := (abs_nonneg _).trans hb; positivity⟩

theorem Nr.exact {X : Binary64} (h : Fin64 X) (h0 : 0 ≤ val X) (n : ℕ) : Nr n X (val X) :=
  Ab.exact h (abs_of_nonneg h0).le n

private theorem big_fin {z : ℝ} (h : |z| ≤ 2 ^ 901) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- One rounding of a `z` within `(n + 1/4)·2^-52·b` of `x`. -/
private theorem round_ab {n : ℕ} {z x b : ℝ} (hn : n ≤ 2 ^ 23) (hb : Mid b) (hx : |x| ≤ b)
    (h : |z - x| ≤ (n + 1 / 4) / 2 ^ 52 * b) :
    |z| ≤ 2 ^ 901 ∧ |Model.roundAt fmt z - x| ≤ ((n + 1 : ℕ) : ℝ) / 2 ^ 52 * b := by
  have x0 := hb.pos
  have hn' : (n : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 1 / 4) / 2 ^ 52 ≤ 1 / 2 ^ 28 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hn']
  have h2 := h.trans (mul_le_mul_of_nonneg_right h1 x0.le)
  have h3 := abs_sub_abs_le_abs_sub z x
  have h4 : |z| ≤ 2 * b := by linarith only [h2, h3, x0, hx]
  refine ⟨h4.trans (by rw [show (2 : ℝ) ^ 901 = 2 * 2 ^ 900 by rw [pow_succ]; ring]; linarith only [hb.2]), ?_⟩
  have h5 := rn64 z
  have h6 := abs_sub_le (Model.roundAt fmt z) z x
  have h7 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.1 (by positivity))
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  push_cast
  rw [show ((n : ℝ) + 1) / 2 ^ 52 * b = (n + 1 / 4) / 2 ^ 52 * b + 3 / 2 ^ 54 * b by ring]
  linarith only [h, h2, h3, h5, h6, h7, x0, hx]

private theorem cast_le {n : ℕ} (hn : n ≤ 2 ^ 23) : (0 : ℝ) ≤ n ∧ (n : ℝ) ≤ 2 ^ 23 := ⟨Nat.cast_nonneg n, by exact_mod_cast hn⟩

theorem Ab.mul {n m : ℕ} {X Y : Binary64} {x y b d : ℝ} (hX : Ab n X x b) (hY : Ab m Y y d)
    (h : Mid (b * d)) (hn : n + m ≤ 2 ^ 23) : Ab (n + m + 1) (X * Y) (x * y) (b * d) := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans hX.2.1
  have d0 : 0 ≤ d := (abs_nonneg _).trans hY.2.1
  have hxy : |x * y| ≤ b * d := by rw [abs_mul]; exact mul_le_mul hX.2.1 hY.2.1 (abs_nonneg _) b0
  have k : |val X * val Y - x * y| ≤ (((n + m : ℕ) : ℝ) + 1 / 4) / 2 ^ 52 * (b * d) := by
    obtain ⟨n0, n1⟩ := cast_le (n := n) (by omega)
    obtain ⟨m0, m1⟩ := cast_le (n := m) (by omega)
    rw [show val X * val Y - x * y = (val X - x) * y + x * (val Y - y) + (val X - x) * (val Y - y) by ring]
    have a1 : |(val X - x) * y| ≤ n / 2 ^ 52 * b * d := by
      rw [abs_mul]; exact mul_le_mul hX.2.2 hY.2.1 (abs_nonneg _) (by positivity)
    have a2 : |x * (val Y - y)| ≤ b * (m / 2 ^ 52 * d) := by
      rw [abs_mul]; exact mul_le_mul hX.2.1 hY.2.2 (abs_nonneg _) b0
    have a3 : |(val X - x) * (val Y - y)| ≤ n / 2 ^ 52 * b * (m / 2 ^ 52 * d) := by
      rw [abs_mul]; exact mul_le_mul hX.2.2 hY.2.2 (abs_nonneg _) (by positivity)
    have a4 := abs_add_three ((val X - x) * y) (x * (val Y - y)) ((val X - x) * (val Y - y))
    have a5 : (n : ℝ) * m ≤ 2 ^ 23 * 2 ^ 23 := mul_le_mul n1 m1 m0 (by norm_num)
    have p := h.pos
    have a6 := mul_le_mul_of_nonneg_right a5 p.le
    push_cast
    rw [show n / 2 ^ 52 * b * (m / 2 ^ 52 * d) = 1 / 2 ^ 104 * ((n : ℝ) * m * (b * d)) by ring] at a3
    rw [show ((n : ℝ) + m + 1 / 4) / 2 ^ 52 * (b * d) = n / 2 ^ 52 * b * d + b * (m / 2 ^ 52 * d) + 1 / 2 ^ 54 * (b * d) by ring]
    linarith only [a1, a2, a3, a4, a6, p]
  obtain ⟨r1, r2⟩ := round_ab hn h hxy k
  have f := mul_fin hX.1 hY.1 (big_fin r1)
  exact ⟨f, hxy, by rw [mul_val f]; exact r2⟩

/-- A sum, `b + d ≤ K·e`. -/
theorem Ab.addK {n K : ℕ} {X Y : Binary64} {x y b d e : ℝ} (hX : Ab n X x b) (hY : Ab n Y y d) (h : Mid e)
    (he : |x + y| ≤ e) (hK : b + d ≤ K * e) (hn : K * n ≤ 2 ^ 23) : Ab (K * n + 1) (X + Y) (x + y) e := by
  have k : |val X + val Y - (x + y)| ≤ (((K * n : ℕ) : ℝ) + 1 / 4) / 2 ^ 52 * e := by
    have a1 := abs_add_le (val X - x) (val Y - y)
    rw [show val X - x + (val Y - y) = val X + val Y - (x + y) by ring] at a1
    have p := h.pos
    have a2 := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ n / 2 ^ 52)
    push_cast
    rw [show ((K : ℝ) * n + 1 / 4) / 2 ^ 52 * e = n / 2 ^ 52 * (K * e) + 1 / 2 ^ 54 * e by ring]
    linarith only [a1, a2, hX.2.2, hY.2.2, p]
  obtain ⟨r1, r2⟩ := round_ab hn h he k
  have f := add_fin hX.1 hY.1 (big_fin r1)
  exact ⟨f, he, by rw [add_val f]; exact r2⟩

/-- A difference, `b + d ≤ K·e`. -/
theorem Ab.subK {n K : ℕ} {X Y : Binary64} {x y b d e : ℝ} (hX : Ab n X x b) (hY : Ab n Y y d) (h : Mid e)
    (he : |x - y| ≤ e) (hK : b + d ≤ K * e) (hn : K * n ≤ 2 ^ 23) : Ab (K * n + 1) (X - Y) (x - y) e := by
  have k : |val X - val Y - (x - y)| ≤ (((K * n : ℕ) : ℝ) + 1 / 4) / 2 ^ 52 * e := by
    have a1 := abs_sub (val X - x) (val Y - y)
    rw [show val X - x - (val Y - y) = val X - val Y - (x - y) by ring] at a1
    have p := h.pos
    have a2 := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ n / 2 ^ 52)
    push_cast
    rw [show ((K : ℝ) * n + 1 / 4) / 2 ^ 52 * e = n / 2 ^ 52 * (K * e) + 1 / 2 ^ 54 * e by ring]
    linarith only [a1, a2, hX.2.2, hY.2.2, p]
  obtain ⟨r1, r2⟩ := round_ab hn h he k
  have f := sub_fin hX.1 hY.1 (big_fin r1)
  exact ⟨f, he, by rw [sub_val f]; exact r2⟩

/-- A sum of positive values. -/
theorem Nr.add {n : ℕ} {X Y : Binary64} {x y : ℝ} (hX : Nr n X x) (hY : Nr n Y y) (h : Mid (x + y)) (hn : n ≤ 2 ^ 23) :
    Nr (n + 1) (X + Y) (x + y) := by
  have := Ab.addK (K := 1) hX hY h (abs_of_pos h.pos).le (by push_cast; linarith only []) (by omega)
  rwa [one_mul] at this

theorem Ab.div {n m : ℕ} {X Y : Binary64} {x y b : ℝ} (hX : Ab n X x b) (hY : Nr m Y y) (y0 : 0 < y)
    (h : Mid (b / y)) (hn : n + m ≤ 2 ^ 23) : Ab (n + m + 1) (X / Y) (x / y) (b / y) := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans hX.2.1
  obtain ⟨n0, n1⟩ := cast_le (n := n) (by omega)
  obtain ⟨m0, m1⟩ := cast_le (n := m) (by omega)
  have hxy : |x / y| ≤ b / y := by rw [abs_div, abs_of_pos y0]; exact div_le_div_of_nonneg_right hX.2.1 y0.le
  have b1 : (m : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 29 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [m1]
  have b2 : (1 - m / 2 ^ 52) * y ≤ val Y := by have := (abs_le.1 hY.2.2).1; linarith only [this]
  have b3 : 0 < 1 - (m : ℝ) / 2 ^ 52 := by linarith only [b1]
  have Y0 : 0 < val Y := lt_of_lt_of_le (mul_pos b3 y0) b2
  have k : |val X / val Y - x / y| ≤ (((n + m : ℕ) : ℝ) + 1 / 4) / 2 ^ 52 * (b / y) := by
    rw [show val X / val Y - x / y = ((val X - x) * y - x * (val Y - y)) / (val Y * y) by field_simp; ring, abs_div,
      abs_of_pos (mul_pos Y0 y0), div_le_iff₀ (mul_pos Y0 y0)]
    have a1 : |(val X - x) * y - x * (val Y - y)| ≤ n / 2 ^ 52 * b * y + b * (m / 2 ^ 52 * y) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos y0]; gcongr; exact hX.2.2
      · rw [abs_mul]; exact mul_le_mul hX.2.1 hY.2.2 (abs_nonneg _) b0
    refine a1.trans ?_
    have p : 0 ≤ b * y := by positivity
    have c : ((n : ℝ) + m) / 2 ^ 52 ≤ (n + m + 1 / 4) / 2 ^ 52 * (1 - m / 2 ^ 52) := by
      have hs : ((n : ℝ) + m) ≤ 2 ^ 23 := by exact_mod_cast hn
      have := mul_le_mul hs m1 m0 (by norm_num)
      rw [show ((n : ℝ) + m + 1 / 4) / 2 ^ 52 * (1 - m / 2 ^ 52) =
        (n + m) / 2 ^ 52 + 1 / 2 ^ 54 - ((n + m) * m) / 2 ^ 104 - 1 / 2 ^ 106 * m by ring]
      linarith only [this, m1]
    push_cast
    calc n / 2 ^ 52 * b * y + b * (m / 2 ^ 52 * y) = ((n : ℝ) + m) / 2 ^ 52 * (b * y) := by ring
      _ ≤ (n + m + 1 / 4) / 2 ^ 52 * (1 - m / 2 ^ 52) * (b * y) := mul_le_mul_of_nonneg_right c p
      _ = (n + m + 1 / 4) / 2 ^ 52 * b * ((1 - m / 2 ^ 52) * y) := by ring
      _ ≤ (n + m + 1 / 4) / 2 ^ 52 * b * val Y := mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = _ := by field_simp
  obtain ⟨r1, r2⟩ := round_ab hn h hxy k
  have f := div_fin hX.1 hY.1 Y0.ne' (big_fin r1)
  exact ⟨f, hxy, by rw [div_val hY.1 f]; exact r2⟩

end Mathri.Special.GammaInc
