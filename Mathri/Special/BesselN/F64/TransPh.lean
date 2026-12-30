/-
`cos` and `sin` of `2/3·r⁶ - π/4` within `2^-71` for the three edges between the oscillating region and the form near `x = n`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathri.Real.CosTaylor
import Mathri.Real.PiBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransPh

open Finset

/-- `Σ (-1)^j/(2j)!·y^j`, from the degree `2k` on, `n` terms, `f = (2k)!`. -/
private def cS (y : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, k => (-1) ^ k * y ^ k / ((2 * k).factorial : ℚ) + cS y n (k + 1)

private theorem cS_sum (x : ℚ) : ∀ n k : ℕ, ((cS (x ^ 2) n k : ℚ) : ℝ) = ∑ j ∈ range n, (-1 : ℝ) ^ (k + j) / ((2 * (k + j)).factorial : ℝ) * (x : ℝ) ^ (2 * (k + j))
  | 0, k => by simp [cS]
  | n + 1, k => by
    rw [cS, sum_range_succ', Rat.cast_add, cS_sum x n (k + 1), add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [show k + 1 + j = k + (j + 1) by ring]
    · rw [add_zero, pow_mul (x : ℝ)]; push_cast; ring

private theorem near {x X q : ℚ} {c : ℤ} (hx : x = X - q * Mathri.Real.piLo) (q0 : 0 ≤ q) (q1 : q ≤ 5) (h : |x| ≤ 3)
    (H : |cS (x ^ 2) 20 0 - c / 2 ^ 100| ≤ 1 / 2 ^ 80) : |Real.cos ((X : ℝ) - q * Real.pi) - c / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h' : |(x : ℝ)| ≤ 3 := by exact_mod_cast h
  have t := Mathri.Real.abs_cos_sub_taylor_le (x : ℝ) (2 * 19 + 1)
  rw [show 2 * 19 + 1 + 1 = 2 * 19 + 2 by norm_num, Mathri.Real.cos_taylor_even, show 19 + 1 = 20 by norm_num] at t
  have s := cS_sum x 20 0
  simp only [zero_add] at s
  rw [← s] at t
  have t' : |Real.cos x - (cS (x ^ 2) 20 0 : ℚ)| ≤ 1 / 2 ^ 80 := t.trans <|
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' _) (by positivity)).trans (by norm_num [Nat.factorial])
  have H' : |((cS (x ^ 2) 20 0 : ℚ) : ℝ) - c / 2 ^ 100| ≤ 1 / 2 ^ 80 := by
    have := (Rat.cast_le (K := ℝ)).2 H
    push_cast at this; exact this
  have p0 := Mathri.Real.piLo_lt
  have p1 := Mathri.Real.lt_piHi
  have pe : ((Mathri.Real.piHi : ℚ) : ℝ) - (Mathri.Real.piLo : ℚ) ≤ 1 / 2 ^ 100 := by
    have : Mathri.Real.piHi - Mathri.Real.piLo ≤ 1 / 2 ^ 100 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  have q0' : (0 : ℝ) ≤ q := by exact_mod_cast q0
  have q1' : (q : ℝ) ≤ 5 := by exact_mod_cast q1
  have l : |Real.cos ((X : ℝ) - q * Real.pi) - Real.cos x| ≤ 1 / 2 ^ 80 := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [hx]; push_cast
    rw [show (X : ℝ) - q * Real.pi - (X - q * (Mathri.Real.piLo : ℚ)) = -(q * (Real.pi - (Mathri.Real.piLo : ℚ))) by ring, abs_neg, abs_mul,
      abs_of_nonneg q0', abs_of_pos (sub_pos.2 p0)]
    refine (mul_le_mul q1' (by linarith only [p1, pe] : Real.pi - (Mathri.Real.piLo : ℚ) ≤ 1 / 2 ^ 100) (sub_pos.2 p0).le (by norm_num)).trans (by norm_num)
  have a1 := abs_add_le (Real.cos ((X : ℝ) - q * Real.pi) - Real.cos x) (Real.cos x - (cS (x ^ 2) 20 0 : ℚ))
  have a2 := abs_add_le (Real.cos ((X : ℝ) - q * Real.pi) - (cS (x ^ 2) 20 0 : ℚ)) (((cS (x ^ 2) 20 0 : ℚ) : ℝ) - c / 2 ^ 100)
  rw [sub_add_sub_cancel] at a1 a2
  norm_num at a1 a2 t' H' l ⊢
  linarith only [a1, a2, t', H', l]

theorem c3 : |Real.cos (2 / 3 * ((3 : ℝ) / 2) ^ 6 - Real.pi / 4) - ((1096822592152494253704856309331 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h := near (x := 2 / 3 * (3 / 2) ^ 6 - (1 / 4 + 2 * 1) * Mathri.Real.piLo) (q := 1 / 4 + 2 * 1) (X := 2 / 3 * (3 / 2) ^ 6) (c := 1096822592152494253704856309331) rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [show 2 / 3 * ((3 : ℝ) / 2) ^ 6 - Real.pi / 4 = ((2 / 3 * (3 / 2) ^ 6 : ℚ) : ℝ) - (1 / 4 + 2 * 1 : ℚ) * Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  rw [Real.cos_add_int_mul_two_pi]
  exact h

theorem s3 : |Real.sin (2 / 3 * ((3 : ℝ) / 2) ^ 6 - Real.pi / 4) - ((635545628261947472812100688418 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h := near (x := 2 / 3 * (3 / 2) ^ 6 - (3 / 4 + 2 * 1) * Mathri.Real.piLo) (q := 3 / 4 + 2 * 1) (X := 2 / 3 * (3 / 2) ^ 6) (c := 635545628261947472812100688418) rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [show 2 / 3 * ((3 : ℝ) / 2) ^ 6 - Real.pi / 4 = Real.pi / 2 + ((2 / 3 * (3 / 2) ^ 6 : ℚ) : ℝ) - (3 / 4 + 2 * 1 : ℚ) * Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  rw [show ∀ a b c : ℝ, Real.pi / 2 + a - b + c = a - b + c + Real.pi / 2 by intros; ring, Real.sin_add_pi_div_two]
  rw [Real.cos_add_int_mul_two_pi]
  exact h

theorem c25 : |Real.cos (2 / 3 * ((25 : ℝ) / 16) ^ 6 - Real.pi / 4) - ((-1107015580579467470171380119456 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h := near (x := 2 / 3 * (25 / 16) ^ 6 - (1 / 4 + 2 * 1) * Mathri.Real.piLo) (q := 1 / 4 + 2 * 1) (X := 2 / 3 * (25 / 16) ^ 6) (c := -1107015580579467470171380119456) rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [show 2 / 3 * ((25 : ℝ) / 16) ^ 6 - Real.pi / 4 = ((2 / 3 * (25 / 16) ^ 6 : ℚ) : ℝ) - (1 / 4 + 2 * 1 : ℚ) * Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  rw [Real.cos_add_int_mul_two_pi]
  exact h

theorem s25 : |Real.sin (2 / 3 * ((25 : ℝ) / 16) ^ 6 - Real.pi / 4) - ((617620068175650231631981568644 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h := near (x := 2 / 3 * (25 / 16) ^ 6 - (3 / 4 + 2 * 1) * Mathri.Real.piLo) (q := 3 / 4 + 2 * 1) (X := 2 / 3 * (25 / 16) ^ 6) (c := 617620068175650231631981568644) rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [show 2 / 3 * ((25 : ℝ) / 16) ^ 6 - Real.pi / 4 = Real.pi / 2 + ((2 / 3 * (25 / 16) ^ 6 : ℚ) : ℝ) - (3 / 4 + 2 * 1 : ℚ) * Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  rw [show ∀ a b c : ℝ, Real.pi / 2 + a - b + c = a - b + c + Real.pi / 2 by intros; ring, Real.sin_add_pi_div_two]
  rw [Real.cos_add_int_mul_two_pi]
  exact h

theorem c83 : |Real.cos (2 / 3 * ((83 : ℝ) / 50) ^ 6 - Real.pi / 4) - ((1047889853144904010048265706938 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h := near (x := 2 / 3 * (83 / 50) ^ 6 - (1 / 4 + 2 * 2) * Mathri.Real.piLo) (q := 1 / 4 + 2 * 2) (X := 2 / 3 * (83 / 50) ^ 6) (c := 1047889853144904010048265706938) rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [show 2 / 3 * ((83 : ℝ) / 50) ^ 6 - Real.pi / 4 = ((2 / 3 * (83 / 50) ^ 6 : ℚ) : ℝ) - (1 / 4 + 2 * 2 : ℚ) * Real.pi + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  rw [Real.cos_add_int_mul_two_pi]
  exact h

theorem s83 : |Real.sin (2 / 3 * ((83 : ℝ) / 50) ^ 6 - Real.pi / 4) - ((713347671149869096524553470522 : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 71 := by
  have h := near (x := 2 / 3 * (83 / 50) ^ 6 - (3 / 4 + 2 * 2) * Mathri.Real.piLo) (q := 3 / 4 + 2 * 2) (X := 2 / 3 * (83 / 50) ^ 6) (c := 713347671149869096524553470522) rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [show 2 / 3 * ((83 : ℝ) / 50) ^ 6 - Real.pi / 4 = Real.pi / 2 + ((2 / 3 * (83 / 50) ^ 6 : ℚ) : ℝ) - (3 / 4 + 2 * 2 : ℚ) * Real.pi + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  rw [show ∀ a b c : ℝ, Real.pi / 2 + a - b + c = a - b + c + Real.pi / 2 by intros; ring, Real.sin_add_pi_div_two]
  rw [Real.cos_add_int_mul_two_pi]
  exact h

end Mathri.Special.BesselN.F64.TransPh
