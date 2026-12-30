/-
The start of the form near `x = n` at `t = r⁴` for both functions, from the certificates of one cell of `σ = r⁴/θ` (`cell`).
-/
module

public import Mathri.Special.BesselN.F64.TransStart
public import Mathri.Special.BesselN.F64.TransSL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransCell

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr

/-- `|tE|·r` and `|tV|/r` are `2^-62` at most for `J` and `Y`. -/
def At (n : ℕ) (r : ℝ) : Prop :=
  (|r * tE (jR 0) (jR 1) aJ n (r ^ 4)| ≤ 1 / 2 ^ 62 ∧ |tV (jR 0) (jR 1) aJ n (r ^ 4) / r| ≤ 1 / 2 ^ 62) ∧
    |r * tE (yR 0) (yR 1) aY n (r ^ 4)| ≤ 1 / 2 ^ 62 ∧ |tV (yR 0) (yR 1) aY n (r ^ 4) / r| ≤ 1 / 2 ^ 62

/-- What the numbers of a cell satisfy. -/
def numC (R D : ℕ) (s₀ s₁ : ℤ) (K : ℕ) : Bool :=
  decide ((K / 2 ^ 100 * ((s₀ + s₁) / 2 ^ 100) * (1000001 / 1000000) * (D / R) ^ 6 : ℚ) ≤ 463 * 24 / 250000) &&
    decide (((K / 2 ^ 100 * (1000001 / 1000000)) ^ 3 * (D / R) ^ 6 / 2 : ℚ) ≤ 254 * 24 / 250000) && decide (((s₀ + s₁) / 2 ^ 100 : ℚ) ≤ 133 / 200)

theorem cell {R D n₁ n₂ K : ℕ} {s₀ s₁ c s : ℤ} {qS qL qS' qL' : Quo} (H : edgeC R D n₁ n₂ s₀ s₁ c s qS qL = true)
    (HS : TransSL.slC s₀ s₁ qS' qL' K = true) (hN : numC R D s₀ s₁ K = true) (hR : 0 < R) (hD : 0 < D) (hs : 0 < s₁)
    (hr : ((R : ℝ) / D) ^ 6 ≤ 21) (hr' : 1 ≤ (R : ℝ) / D) (hc : |Real.cos (2 / 3 * ((R : ℝ) / D) ^ 6 - Real.pi / 4) - c / 2 ^ 100| ≤ 1 / 2 ^ 71)
    (hs' : |Real.sin (2 / 3 * ((R : ℝ) / D) ^ 6 - Real.pi / 4) - s / 2 ^ 100| ≤ 1 / 2 ^ 71) {n : ℕ} (hn : 16 ≤ n)
    (l : (s₀ : ℝ) / 2 ^ 100 ≤ ((R : ℝ) / D) ^ 4 / θn n) (u : ((R : ℝ) / D) ^ 4 / θn n ≤ ((s₀ + s₁ : ℤ) : ℝ) / 2 ^ 100) : At n ((R : ℝ) / D) := by
  simp only [numC, Bool.and_eq_true, decide_eq_true_eq] at hN
  obtain ⟨⟨N1, N2⟩, N3⟩ := hN
  have N1 := (Rat.cast_le (K := ℝ)).2 N1
  have N2 := (Rat.cast_le (K := ℝ)).2 N2
  have N3 := (Rat.cast_le (K := ℝ)).2 N3
  push_cast at N1 N2 N3 u
  have k0 : (0 : ℝ) < 2 ^ 100 := by positivity
  have s0 : (0 : ℝ) < s₁ := by exact_mod_cast hs
  have hθ := θn_ge hn
  have p : 0 < θn n := by linarith only [hθ]
  have hσ' : θn n * (((R : ℝ) / D) ^ 4 / θn n) = ((R : ℝ) / D) ^ 4 := by field_simp
  have z1 := u.trans N3
  obtain ⟨σ0, S0, ρ0, ρ1, x0, N, u1, g1, u2, ph⟩ := TransStart.geo hn hR hD hσ' z1
  set σ := ((R : ℝ) / D) ^ 4 / θn n with hσ
  have l' := (div_le_iff₀ k0).1 l
  have u' := (le_div_iff₀ k0).1 u
  have y0 : 0 ≤ (σ * 2 ^ 100 - s₀) / s₁ := div_nonneg (by linarith only [l']) s0.le
  have y1 : (σ * 2 ^ 100 - s₀) / s₁ ≤ 1 := (div_le_one s0).2 (by linarith only [u'])
  have e : σ = (s₀ + s₁ * ((σ * 2 ^ 100 - s₀) / s₁)) / 2 ^ 100 := by field_simp; ring
  obtain ⟨S1, L1⟩ := TransSL.slC_ok HS y0 y1
  rw [← e] at S1 L1
  obtain ⟨k3, -, -⟩ := TransStart.near_one ρ0 ρ1
  have hk : ((2 ^ 30 : ℕ) : ℝ) / 2 ^ 100 = 1 / 2 ^ 70 := by norm_num
  obtain ⟨E, hE, hI⟩ := evalT_ok (T := TF) (O := OF) (k₃ := 1 / TF.ρ σ) hR (by decide) (by decide) H y0 y1 e (by
    change _ ≤ _ / (2 : ℝ) ^ 100; rw [hk]; exact k3)
  rw [Bool.and_eq_true] at hE
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have B := TransSL.ug S0 σ0 (by positivity : 0 < 1 / TF.ρ σ) (by positivity : 0 < ((D : ℝ) / R) ^ 6) S1 u
    (by have := (abs_le.1 k3).2; norm_num at this ⊢; linarith only [this]) N1 N2
  rw [← u1, ← g1] at B
  refine ⟨TransStart.one TransStart.fun_j hn hR hD y0 y1 hI z1 hE.1 hr hr' (by rw [← sub_eq_add_neg]; exact hc) (by rw [← sub_eq_add_neg]; exact hs') B.1 B.2 L1,
    TransStart.one TransStart.fun_y hn hR hD y0 y1 hI z1 hE.2 hr hr' ?_ ?_ B.1 B.2 L1⟩
  · rw [show 2 / 3 * ((R : ℝ) / D) ^ 6 + (-(Real.pi / 4) - Real.pi / 2) = 2 / 3 * ((R : ℝ) / D) ^ 6 - Real.pi / 4 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    exact hs'
  · rw [show 2 / 3 * ((R : ℝ) / D) ^ 6 + (-(Real.pi / 4) - Real.pi / 2) = 2 / 3 * ((R : ℝ) / D) ^ 6 - Real.pi / 4 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    rw [Int.cast_neg, show ∀ a b k : ℝ, -a - -b / k = -(a - b / k) by intros; ring, abs_neg]
    exact hc

/-- Bounds of `σ` from those of `n`. -/
theorem sig_le {n n₀ : ℕ} {r h : ℝ} (hn : 16 ≤ n) (h0 : n₀ ≤ n) (hh : 0 < h) (H : r ^ 12 ≤ h ^ 3 * (2 * (n₀ : ℝ) ^ 2)) : r ^ 4 / θn n ≤ h := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have a : (n₀ : ℝ) ≤ n := by exact_mod_cast h0
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [div_le_iff₀ p]
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [mul_pow, θn_cube, ← pow_mul]
  exact H.trans (mul_le_mul_of_nonneg_left (by linarith only [b]) (by positivity))

theorem le_sig {n n₁ : ℕ} {r l : ℝ} (hn : 16 ≤ n) (h1 : n ≤ n₁) (r0 : 0 < r) (hl : 0 ≤ l) (H : l ^ 3 * (2 * (n₁ : ℝ) ^ 2) ≤ r ^ 12) : l ≤ r ^ 4 / θn n := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have a : (n : ℝ) ≤ n₁ := by exact_mod_cast h1
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [le_div_iff₀ p]
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [mul_pow, θn_cube, ← pow_mul]
  exact (mul_le_mul_of_nonneg_left (by linarith only [b]) (by positivity)).trans H

end Mathri.Special.BesselN.F64.TransCell
