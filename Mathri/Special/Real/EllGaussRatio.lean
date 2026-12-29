/-
Gauss's transformation from any start: the ratio `b/a` after a step (`ratio_next`), the last angle by half angles
(`GSt.ang_half`, `arctan_halve`).
-/
module

public import Mathri.Special.Real.EllGaussSt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

/-- `2√ρ/(1 + ρ)` grows with `ρ`. -/
theorem ratio_next {a b ρ σ : ℝ} (a0 : 0 < a) (ab : b ≤ a) (h : ρ * a ≤ b) (ρ0 : 0 ≤ ρ) (hσ : σ ^ 2 * (1 + ρ) ^ 2 ≤ 4 * ρ) (ρ1 : ρ ≤ 1) :
    σ * ((a + b) / 2) ≤ √(a * b) := by
  have b0 : 0 ≤ b := (mul_nonneg ρ0 a0.le).trans h
  refine Real.le_sqrt_of_sq_le ?_
  -- `(b - ρa)(a - ρb) ≥ 0`
  have k := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ a - ρ * b by have := mul_le_mul_of_nonneg_right ρ1 b0; linarith only [this, ab])
  have k1 := mul_le_mul_of_nonneg_right hσ (sq_nonneg (a + b))
  have k2 : ρ * (a + b) ^ 2 ≤ (1 + ρ) ^ 2 * (a * b) := by linarith only [k]
  have p : 0 < (1 + ρ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ p
  linarith only [k1, k2]

theorem arctan_halve {t : ℝ} (t0 : 0 ≤ t) : arctan t = 2 * arctan (t / (1 + √(1 + t ^ 2))) ∧ 0 ≤ t / (1 + √(1 + t ^ 2)) ∧ t / (1 + √(1 + t ^ 2)) ≤ t / 2 := by
  have P : 0 < 1 + t ^ 2 := by positivity
  have R := Real.sq_sqrt P.le
  have R1 : 1 ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
  generalize √(1 + t ^ 2) = q at *
  have q0 : 0 < 1 + q := by linarith only [R1]
  have h0 : 0 ≤ t / (1 + q) := by positivity
  have tq : t < 1 + q := by
    by_contra h
    have := pow_le_pow_left₀ (by linarith only [R1]) (show q + 1 ≤ t by linarith only [h]) 2
    linarith only [this, R, R1]
  refine ⟨?_, h0, ?_⟩
  · rw [Real.two_mul_arctan (by linarith only [h0]) ((div_lt_one q0).2 tq)]
    congr 1
    have d : (1 + q) ^ 2 - t ^ 2 ≠ 0 := by
      have : (1 + q) ^ 2 - t ^ 2 = 2 * (1 + q) := by linear_combination R
      rw [this]; positivity
    have e : 1 - (t / (1 + q)) ^ 2 = 2 / (1 + q) := by
      field_simp; linear_combination R
    rw [e]; field_simp
  · exact div_le_div_of_nonneg_left t0 (by norm_num) (by linarith only [R1])

/-- **The last angle.** -/
theorem GSt.ang_half {s a b U V C : ℝ} (h : GSt s a b U V C) (C0 : 0 < C) : gAng s a U = 2 * arctan (a * s / (U + C)) := by
  have U0 := h.U0
  have S0 := mul_nonneg h.a0.le h.s0
  have D0 : 0 < U + C := by linarith only [U0, C0]
  have SU : a * s ≤ U := by have := h.sin_le; rwa [div_le_one U0] at this
  have t1 : a * s / (U + C) < 1 := by rw [div_lt_one D0]; linarith only [SU, C0]
  have t0 : 0 ≤ a * s / (U + C) := by positivity
  rw [Real.two_mul_arctan (by linarith only [t0]) t1]
  have c := h.cos
  have cp : 0 < Real.cos (gAng s a U) := by rw [c]; positivity
  have lt : gAng s a U < π / 2 := by
    refine lt_of_le_of_ne h.ang_le fun q => ?_
    rw [q, Real.cos_pi_div_two] at cp; exact lt_irrefl _ cp
  rw [← Real.arctan_tan (by linarith only [h.ang_nonneg, pi_pos]) lt, Real.tan_eq_sin_div_cos, h.sin, c]
  congr 1
  have e : 1 - (a * s / (U + C)) ^ 2 = 2 * C / (U + C) := by
    field_simp; linear_combination h.hU
  rw [e]; field_simp

end Mathri.Real
