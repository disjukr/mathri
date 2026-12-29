/-
The size of the main term `Θ·γ` of the end of `E` against `E` (`GRun.E_main`), the size of the terms of `T` (`GSt.term_le`)
and of the last sine (`GSt.S_le`).
-/
module

public import Mathri.Special.Real.EllGaussE
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

set_option exponentiation.threshold 2000

variable {s c a b U V C ρ : ℝ}

/-- `U ≥ a` nearly. -/
theorem GSt.U_ge (z : GSt s a b U V C) (a1 : a ≤ 1) (hc : c ≤ C) (c0 : 0 ≤ c) (n0 : 1 - 1 / 2 ^ 50 ≤ s ^ 2 + c ^ 2) : (1 - 1 / 2 ^ 40) * a ≤ U := by
  have a0 := z.a0
  refine le_of_sq_le_sq ?_ z.U0.le
  rw [z.hU, mul_pow]
  have h1 : a ^ 2 * c ^ 2 ≤ C ^ 2 := by
    have q := pow_le_pow_left₀ c0 hc 2
    have := mul_le_mul_of_nonneg_right (show a ^ 2 ≤ 1 from pow_le_one₀ a0.le a1) (sq_nonneg c)
    linarith only [this, q]
  have h2 := mul_le_mul_of_nonneg_left n0 (sq_nonneg a)
  have h4 := mul_le_mul_of_nonneg_right (show (1 - 1 / 2 ^ 40 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 50 by norm_num) (sq_nonneg a)
  linarith only [h1, h2, h4]

/-- The sine of the angle is at most `s`. -/
theorem GSt.S_le (z : GSt s a b U V C) (hU : (1 - 1 / 2 ^ 40) * a ≤ U) : a * s / U ≤ (1 + 1 / 2 ^ 39) * s := by
  rw [div_le_iff₀ z.U0]
  have := mul_le_mul_of_nonneg_left hU z.s0
  have := mul_nonneg z.a0.le z.s0
  linarith only [mul_le_mul_of_nonneg_left hU z.s0, this]

/-- A term of `T`. -/
theorem GSt.term_le (z : GSt s a b U V C) (hU : (1 - 1 / 2 ^ 40) * a ≤ U) (hρ : ρ * a ≤ b) (ρ0 : 0 ≤ ρ) :
    0 ≤ (a ^ 2 - b ^ 2) * s * C / (U * (U + V)) ∧ (a ^ 2 - b ^ 2) * s * C / (U * (U + V)) ≤ 501 / 1000 * (1 - ρ ^ 2) * a * s := by
  have a0 := z.a0
  have U0 := z.U0
  have V0 := z.V0
  have CV : C ≤ V := by
    refine le_of_sq_le_sq ?_ V0.le
    rw [z.hV]; linarith only [mul_nonneg (sq_nonneg b) (sq_nonneg s)]
  have CU : C ≤ U := by
    refine le_of_sq_le_sq ?_ U0.le
    rw [z.hU]; linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg s)]
  have D0 : 0 ≤ a ^ 2 - b ^ 2 := by linarith only [pow_le_pow_left₀ z.b0.le z.ab 2]
  have D1 : a ^ 2 - b ^ 2 ≤ (1 - ρ ^ 2) * a ^ 2 := by linarith only [pow_le_pow_left₀ (mul_nonneg ρ0 a0.le) hρ 2]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg D0 z.s0) z.C0) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : 2 * C ≤ U + V := by linarith only [CV, CU]
  have h2 := mul_le_mul D1 h1 (mul_nonneg (by norm_num) z.C0) (D0.trans D1)
  have h3 := mul_le_mul_of_nonneg_right h2 z.s0
  have q0 : 0 ≤ (1 - ρ ^ 2) * a * s * (U + V) := by
    have : 0 ≤ (1 - ρ ^ 2) * a ^ 2 := D0.trans D1
    have : 0 ≤ (1 - ρ ^ 2) := nonneg_of_mul_nonneg_left this (by positivity)
    have := z.s0; positivity
  have h4 := mul_le_mul_of_nonneg_left (show a ≤ 1002 / 1000 * U by linarith only [hU, a0]) q0
  linarith only [h3, h4]

/-- `γ` is at least `Wₚ/a` nearly. -/
theorem ellG_ge {Wp A μ : ℝ} (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (A0 : 0 ≤ A) (Aμ : A * μ ≤ 23 / 10000) (w : 1 / 2 ≤ Wp / a) : Wp / a - 1173 / 1000000 ≤ ellG Wp a A μ := by
  have h1 : 1 / 16 * μ ^ 0 + 1 / 32 * μ ^ 1 + 41 / 2048 * μ ^ 2 + 59 / 4096 * μ ^ 3 ≤ 1 / 8 := by
    linarith only [pow_le_pow_left₀ μ0 μ1 2, pow_le_pow_left₀ μ0 μ1 3, μ1]
  have h3 : ellH μ ≤ 51 / 100 * μ := by
    unfold ellH
    have := mul_le_mul_of_nonneg_left h1 μ0
    have := mul_le_mul_of_nonneg_left (show 1 / 2 + μ * (1 / 16 * μ ^ 0 + 1 / 32 * μ ^ 1 + 41 / 2048 * μ ^ 2 + 59 / 4096 * μ ^ 3) ≤ 51 / 100 by linarith only [this, μ1]) μ0
    linarith only [this]
  have Ah : A * ellH μ ≤ 1173 / 1000000 := by have := mul_le_mul_of_nonneg_left h3 A0; linarith only [this, Aμ]
  have P1 : 1 ≤ ellP μ := by unfold ellP; linarith only [pow_nonneg μ0 1, pow_nonneg μ0 2, pow_nonneg μ0 3, pow_nonneg μ0 4, pow_nonneg μ0 5]
  have := le_mul_of_one_le_right (show 0 ≤ Wp / a - A * ellH μ by linarith only [w, Ah]) P1
  unfold ellG
  linarith only [this, Ah]

/-- **The main term against `E`**, for the last angle and for all of it. -/
theorem GRun.E_main {b₀ r' W T m r μ σ Wp A ζ δ : ℝ} {i n : ℕ} (h : GRun b₀ r' i s a b U V C W T) (h₀ : b₀ ^ 2 = 1 - m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1)
    (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2)
    (hA : A = 2 ^ i * a) (hW : W = Wp - A * a * μ / 2) (A0 : 102 / 100 ≤ A) (A1 : A ≤ 64) (Aμ : A * μ ≤ 23 / 10000)
    (hz : |a * s / U * (C / U) * μ * ellZ Wp a A μ ((a * s / U) ^ 2)| ≤ ζ) (hr : |r' - r| ≤ δ) :
    ellG Wp a A μ * gAng s a U ≤ incE m r - T + ζ + 1 / 2 ^ 58 * gAng s a U + 1001 / 1000 * δ ∧
      ellG Wp a A μ * (n * π + σ * gAng s a U) ≤ incE m (n * π + σ * r) - σ * T + ζ + 1 / 2 ^ 58 * (n * π + σ * gAng s a U) + 1001 / 1000 * δ := by
  obtain ⟨-, -, tr⟩ := h.E_omega h₀ m0 m1 μ0 μ1 hμ hA hW A0 A1 Aμ
  have trs : (1 : ℝ) / 1000 / 2 ^ 53 ≤ 1 / 2 ^ 50 := by norm_num
  have N : ∀ (n : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) → (n = 0 → σ = 1) →
      ellG Wp a A μ * (n * π + σ * gAng s a U) ≤ incE m (n * π + σ * r) - σ * T + ζ + 1 / 2 ^ 58 * (n * π + σ * gAng s a U) + 1001 / 1000 * δ := by
    intro n σ hσ hn
    have En := h.E_near (n := n) (r := r) (v := 0) h₀ m0 m1 hσ μ0 (μ1.trans (by norm_num)) hμ hA hW tr trs (.inl rfl)
    obtain ⟨-, T3', T5, -⟩ := ellT_ge hσ hn h.toGSt.ang_nonneg h.toGSt.ang_le
    have t3 : (n * π + gAng s a U) ≤ 3 * ellT n σ (gAng s a U) := T3'.trans (by split_ifs <;> linarith only [T5])
    have e := (abs_le.1 En).2
    have z1 := abs_le.1 hz
    have T6 : n * π + σ * gAng s a U = ellT n σ (gAng s a U) := rfl
    rw [zero_mul, add_zero] at e
    rw [T6]
    have : -σ * (a * s / U * (C / U) * μ * ellZ Wp a A μ ((a * s / U) ^ 2)) ≥ -ζ := by
      rcases hσ with q | q <;> rw [q] <;> linarith only [z1.1, z1.2]
    linarith only [e, this, t3, hr, T5, (abs_nonneg _).trans hr]
  refine ⟨?_, N n σ hσ hn⟩
  have := N 0 1 (.inl rfl) (fun _ => rfl)
  rw [Nat.cast_zero, zero_mul, zero_add, zero_add, one_mul, one_mul, one_mul] at this
  exact this

end Mathri.Real
