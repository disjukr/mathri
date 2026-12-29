/-
The end of `cjD` in reals (`Mathri.Special.CompEllint3.F64.EndD`): the last quotient as computed against the exact one.
-/
module

public import Mathri.Special.CompEllint3.F64.EndD
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {P A ε ρ γ x y : ℝ} {a₁ b₁ P₁ E : Binary64}

/-- The exact end against what `cjD` computes, `q = ((x - y)/2)²`. -/
theorem endD_real (r : Rat x y γ) (he : |ε| ≤ ρ) {θ : ℝ} (hθ : |θ| ≤ 1 / 2 ^ 42) :
    let z := (x + y) / 2
    let q := ((x - y) / 2) ^ 2
    let j := 2 / (1 + γ)
    let h := (z ^ 2 - q / 2) * j
    |-h * j + 1| ≤ 31 / 100000 ∧ 38 / 10 ≤ 2 * (z + q * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h)) ∧
    |ε * (1 / 4) * (1 - γ) * (1 / 4) * (-h * j + 1) / (z + q * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h)) -
      ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - z * √γ * j * j) / ((z + √γ) / 2 + ((1 + γ) / 2 + z * √γ * j) / 2) * (1 + θ)| ≤ 2 / 10 / 2 ^ 53 * ρ := by
  intro z q j h
  have r0 := (abs_nonneg _).trans he
  have g0 := r.g0
  have g1 := r.g1
  have G0 : 0 < 1 + γ := by linarith only [g0]
  have z0 : 983 / 1000 ≤ z := by show _ ≤ (x + y) / 2; linarith only [r.x0, r.y0]
  have z1 : z ≤ 1017 / 1000 := by show (x + y) / 2 ≤ _; linarith only [r.x1, r.y1]
  have q0 : 0 ≤ q := sq_nonneg _
  have q1 : q ≤ 225 / 10 ^ 10 := by
    have := pow_le_pow_left₀ (by linarith only [r.d0] : 0 ≤ (x - y) / 2) (by linarith only [r.d1] : (x - y) / 2 ≤ 3 / 20000) 2
    show ((x - y) / 2) ^ 2 ≤ _; norm_num at this ⊢; linarith only [this]
  have zq : z ^ 2 = γ + q := by rw [← r.xy]; show ((x + y) / 2) ^ 2 = x * y + ((x - y) / 2) ^ 2; ring
  have w0 : 0 < √γ := Real.sqrt_pos.2 (by linarith only [g0])
  have ww : √γ ^ 2 = γ := Real.sq_sqrt (by linarith only [g0])
  have w1 : 983 / 1000 ≤ √γ := Real.le_sqrt_of_sq_le (by norm_num; linarith only [g0])
  have w2 : √γ ≤ 1017 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith only [g1]⟩
  have zw : (z - √γ) * (z + √γ) = q := by linear_combination zq - ww
  have d0 : 0 ≤ z - √γ := by
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.1 c) (by linarith only [z0, w0] : 0 < z + √γ)
    linarith only [this, zw, q0]
  have d1 : z - √γ ≤ 116 / 10 ^ 10 := by
    have := mul_le_mul_of_nonneg_left (by linarith only [z0, w1] : 1966 / 1000 ≤ z + √γ) d0
    linarith only [this, zw, q1]
  -- the two products
  have pp : z ^ 2 - q / 2 - z * √γ = (z - √γ) ^ 2 / 2 := by linear_combination (1 / 2) * zq - (1 / 2) * ww
  have p1 : (z - √γ) ^ 2 / 2 ≤ 7 / 10 ^ 17 := by
    have := pow_le_pow_left₀ d0 d1 2
    norm_num at this ⊢; linarith only [this]
  have p0 : 0 ≤ (z - √γ) ^ 2 / 2 := by positivity
  have j0 : 983 / 1000 ≤ j := by show _ ≤ 2 / (1 + γ); rw [le_div_iff₀ G0]; linarith only [g1]
  have j1 : j ≤ 1017 / 1000 := by show 2 / (1 + γ) ≤ _; rw [div_le_iff₀ G0]; linarith only [g0]
  have jp : 0 < j := by linarith only [j0]
  have jc : j * ((1 + γ) / 2) = 1 := by show 2 / (1 + γ) * _ = 1; field_simp
  have c2 : 1 - γ * j * j = (j * ((1 - γ) / 2)) ^ 2 := by linear_combination (-(j * ((1 + γ) / 2)) - 1) * jc
  have c3 : (j * ((1 - γ) / 2)) ^ 2 ≤ 29 / 100000 := by
    have a : |j * ((1 - γ) / 2)| ≤ 1017 / 1000 * (165 / 10000) := by
      rw [abs_mul, abs_of_pos jp]
      exact mul_le_mul j1 (abs_le.2 ⟨by linarith only [g1], by linarith only [g0]⟩) (abs_nonneg _) (by norm_num)
    have := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
  have c30 := sq_nonneg (j * ((1 - γ) / 2))
  have jj0 : 0 < j * j := mul_pos jp jp
  have jj : j * j ≤ 104 / 100 := by
    have := mul_le_mul j1 j1 jp.le (by norm_num)
    norm_num at this ⊢; linarith only [this]
  -- the factor and the denominator, and what they should be
  have m1 : 0 ≤ q / 2 * (j * j) ∧ q / 2 * (j * j) ≤ 12 / 10 ^ 9 :=
    ⟨by positivity, by have := mul_le_mul (by linarith only [q1] : q / 2 ≤ 1125 / 10 ^ 11) jj jj0.le (by norm_num); norm_num at this ⊢; linarith only [this]⟩
  have fa : -h * j + 1 = (j * ((1 - γ) / 2)) ^ 2 - q / 2 * (j * j) := by
    rw [← c2]; show -((z ^ 2 - q / 2) * j) * j + 1 = _; rw [zq]; ring
  have fe : 1 - z * √γ * j * j = -h * j + 1 + (z - √γ) ^ 2 / 2 * (j * j) := by
    show _ = -((z ^ 2 - q / 2) * j) * j + 1 + _; linear_combination (j * j) * pp
  have hj : h = z * √γ * j + (z - √γ) ^ 2 / 2 * j := by show (z ^ 2 - q / 2) * j = _; linear_combination j * pp
  have m2 : 0 ≤ (z - √γ) ^ 2 / 2 * (j * j) ∧ (z - √γ) ^ 2 / 2 * (j * j) ≤ 8 / 10 ^ 17 :=
    ⟨by positivity, by have := mul_le_mul p1 jj jj0.le (by norm_num); norm_num at this ⊢; linarith only [this]⟩
  have m3 : 0 ≤ (z - √γ) ^ 2 / 2 * j ∧ (z - √γ) ^ 2 / 2 * j ≤ 8 / 10 ^ 17 :=
    ⟨by positivity, by have := mul_le_mul p1 j1 jp.le (by norm_num); norm_num at this ⊢; linarith only [this]⟩
  have hd : |(z - √γ) / 2 - q / 4| ≤ 99 / 10 ^ 12 := by
    have : (z - √γ) / 2 - q / 4 = (z - √γ) * ((2 - (z + √γ)) / 4) := by linear_combination (1 / 4 : ℝ) * zw
    rw [this, abs_mul, abs_of_nonneg d0]
    refine (mul_le_mul d1 (abs_le.2 ⟨by linarith only [z1, w2], by linarith only [z0, w1]⟩ : |(2 - (z + √γ)) / 4| ≤ 85 / 10000) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hl : 966 / 1000 * (983 / 1000) ≤ z * √γ * j := mul_le_mul (le_trans (by norm_num) (mul_le_mul z0 w1 (by norm_num) (by linarith only [z0]))) j0 (by norm_num) (by positivity)
  clear_value z q j h
  have f0 : |-h * j + 1| ≤ 31 / 100000 := by rw [fa]; exact abs_le.2 ⟨by linarith only [c30, m1.2], by linarith only [c3, m1.1]⟩
  have hd' := abs_le.1 hd
  have k1 : 19 / 10 ≤ z + q * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h) := by linarith only [z0, q1, g0, hj, m3.1, hl]
  refine ⟨f0, by linarith only [k1], ?_⟩
  have k2 : 19 / 10 ≤ (z + √γ) / 2 + ((1 + γ) / 2 + z * √γ * j) / 2 := by linarith only [z0, w1, g0, hl]
  have k3 : |z + q * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h) - ((z + √γ) / 2 + ((1 + γ) / 2 + z * √γ * j) / 2)| ≤ 1 / 10 ^ 10 :=
    abs_le.2 ⟨by linarith only [hj, m3.1, hd'.1], by linarith only [hj, m3.2, hd'.2]⟩
  have k4 : |ε * (1 / 4) * (1 - γ) * (1 / 4)| ≤ 21 / 10000 * ρ := by
    have := mul_le_mul he (abs_le.2 ⟨by linarith only [g1], by linarith only [g0]⟩ : |1 - γ| ≤ 33 / 1000) (abs_nonneg _) r0
    rw [show ε * (1 / 4) * (1 - γ) * (1 / 4) = ε * (1 - γ) / 16 by ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith only [this, r0]
  rw [fe]
  generalize z + q * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h) = D at *
  generalize (z + √γ) / 2 + ((1 + γ) / 2 + z * √γ * j) / 2 = D' at *
  generalize ε * (1 / 4) * (1 - γ) * (1 / 4) = t at *
  generalize -h * j + 1 = φ at *
  generalize (z - √γ) ^ 2 / 2 * (j * j) = ψ at *
  have D0 : 0 < D := by linarith only [k1]
  have D0' : 0 < D' := by linarith only [k2]
  -- φ/D - (φ + ψ)(1 + θ)/D'
  have key : |φ / D - (φ + ψ) * (1 + θ) / D'| ≤ 1 / 10 ^ 14 := by
    have e : φ / D - (φ + ψ) * (1 + θ) / D' = (φ * (D' - D) / D - (ψ * (1 + θ) + φ * θ)) / D' := by field_simp; ring
    have t1 : |φ * (D' - D) / D| ≤ 17 / 10 ^ 15 := by
      rw [abs_div, abs_mul, abs_of_pos D0, div_le_iff₀ D0, abs_sub_comm]
      have := mul_le_mul f0 k3 (abs_nonneg _) (by norm_num)
      linarith only [this, k1]
    have th := abs_le.1 hθ
    norm_num at th
    have t2 : |ψ * (1 + θ)| ≤ 1 / 10 ^ 16 := by
      rw [abs_mul, abs_of_nonneg m2.1, abs_of_nonneg (by linarith only [th.1])]
      have := mul_le_mul m2.2 (by linarith only [th.2] : 1 + θ ≤ 101 / 100) (by linarith only [th.1]) (by norm_num)
      norm_num at this ⊢; linarith only [this]
    have t3 : |φ * θ| ≤ 1 / 10 ^ 16 := by
      rw [abs_mul]; exact (mul_le_mul f0 hθ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [e, abs_div, abs_of_pos D0', div_le_iff₀ D0']
    have s1 := abs_sub (φ * (D' - D) / D) (ψ * (1 + θ) + φ * θ)
    have s2 := abs_add_le (ψ * (1 + θ)) (φ * θ)
    linarith only [s1, s2, t1, t2, t3, k2]
  rw [show t * φ / D - t * (φ + ψ) / D' * (1 + θ) = t * (φ / D - (φ + ψ) * (1 + θ) / D') by ring, abs_mul]
  refine (mul_le_mul k4 key (abs_nonneg _) (by positivity)).trans ?_
  norm_num; linarith only [r0]

end Mathri.Special.CompEllint3.F64
