/-
A rounded value `RN(z)` times `2^k`, `k ≤ 0`, rounded again: within an ulp of `σ·2^k` where `z` is within
`29·2^-59` relatively of `σ` and an absolute error that is far below the least subnormal after the scaling
(`back_abs`). It is `Mathri.Special.F64.round_back` with the largest error that leaves the first rounding
faithful (`2^-54 = 32·2^-59`), and for a sum of which a part may have been dropped as too small.
-/
module

public import Mathri.F64.Result
public import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Special
import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Special.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem zl {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h

/-- The sizes of a rounded value. -/
private theorem rn_size {σ z : ℝ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ) (h2 : |z - σ| ≤ 31 / 2 ^ 59 * σ) :
    |Model.roundAt fmt z - σ| ≤ ulp σ ∧ 2 ^ (-902 : ℤ) ≤ Model.roundAt fmt z := by
  have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  have hu := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos σ0] at hu
  refine ⟨faithful (h2.trans (by linarith only [hu, σ0])), ?_⟩
  have g : OnGrid ((2 : ℝ) ^ (-902 : ℤ)) := by
    have := onGrid_of_int 1 (-902) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  refine rn_ge g ?_
  have e : (2 : ℝ) ^ (-900 : ℤ) = 4 * 2 ^ (-902 : ℤ) := by
    rw [show (-900 : ℤ) = 2 + -902 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have := (abs_le.1 h2).1
  have p := two_zpow_pos (-902)
  linarith only [this, h1, e, p, σ0]

/-- A rounded value times `2^k`, for a positive one. -/
private theorem round_back {σ z : ℝ} {k : ℤ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ σ) (h2 : |z - σ| ≤ 31 / 2 ^ 59 * σ) :
    |Model.roundAt fmt (Model.roundAt fmt z * 2 ^ k) - σ * 2 ^ k| ≤ ulp (σ * 2 ^ k) := by
  have p := two_zpow_pos k
  have σ0 : 0 < σ := lt_of_lt_of_le (two_zpow_pos _) h1
  obtain ⟨hR, hRl⟩ := rn_size h1 h2
  have gR := onGrid_roundAt z
  have hu := ulp_ge σ
  set R := Model.roundAt fmt z
  have R0 : 0 < R := lt_of_lt_of_le (two_zpow_pos _) hRl
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ R := (zl (by norm_num)).trans hRl
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ := (zl (by norm_num)).trans h1
  have hs0 : 0 < σ * 2 ^ k := mul_pos σ0 p
  have hRk : |R * 2 ^ k - σ * 2 ^ k| ≤ ulp σ * 2 ^ k := by
    rw [← sub_mul, abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_right hR p.le
  have umin := ulp64_ge_min (σ * 2 ^ k)
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have p75 := two_zpow_pos (-1075)
  -- a value below the normal range is scaled down
  have kneg : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (-1022 : ℤ) ≤ v → v * 2 ^ k < 2 ^ (-1022 : ℤ) → k ≤ -1 := by
    intro v v0 hv h
    by_contra hc
    have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) (by omega)
    have h5 := mul_le_mul_of_nonneg_left h4 v0.le
    linarith only [h, hv, h5]
  -- there the first error is at most half the least ulp
  have small : σ * 2 ^ k < 2 ^ (-1022 : ℤ) → |R * 2 ^ k - σ * 2 ^ k| ≤ 2 ^ (-1075 : ℤ) := by
    intro h
    have h3 : |σ| < 2 ^ (-1022 - k) := by
      rw [abs_of_pos σ0, zpow_sub₀ (by norm_num), lt_div_iff₀ p]; exact h
    have hk1 := kneg σ σ0 n2 h
    have := ulp_le_of_lt σ0.ne' (by omega) h3
    refine hRk.trans ((mul_le_mul_of_nonneg_right this p.le).trans (le_of_eq ?_))
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  by_cases hN : (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ k
  · have e : Model.roundAt fmt (R * 2 ^ k) = R * 2 ^ k := by
      rw [roundAt_mul_two_zpow k (by rw [abs_of_pos R0]; exact n1)
        (by rw [abs_of_pos (mul_pos R0 p)]; exact hN), roundAt_of_onGrid gR]
    rw [e]
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · rw [ulp_mul_two_zpow k (by rw [abs_of_pos σ0]; exact n2) (by rw [abs_of_pos hs0]; exact hS)]
      exact hRk
    · have := small (not_le.1 hS)
      linarith only [this, umin, e74, p75]
  · refine faithful ?_
    by_cases hS : (2 : ℝ) ^ (-1022 : ℤ) ≤ σ * 2 ^ k
    · -- `R` fell just below the power of two `P`, so `z` is near it
      have hk1 := kneg R R0 n1 (not_le.1 hN)
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-1022 - k) := ⟨_, rfl⟩
      have hPk : P * 2 ^ k = 2 ^ (-1022 : ℤ) := by
        rw [hP, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have gP : OnGrid P := by
        have := onGrid_of_int 1 (-1022 - k) (by norm_num) (by omega)
        rwa [Int.cast_one, one_mul, ← hP] at this
      have hRP : R < P := by
        by_contra hc
        exact hN (hPk ▸ mul_le_mul_of_nonneg_right (not_lt.1 hc) p.le)
      have hσP : P ≤ σ := by
        by_contra hc
        have := mul_lt_mul_of_pos_right (not_le.1 hc) p
        rw [hPk] at this; exact absurd hS (not_le.2 this)
      have hzP : z < P := by
        by_contra hc
        exact absurd (rn_ge gP (not_lt.1 hc)) (not_le.2 hRP)
      have hn := round_nearest gP z
      rw [abs_of_pos (by linarith only [hzP] : 0 < P - z)] at hn
      have h4 := (abs_le.1 h2).1
      have h5 : σ ≤ 101 / 100 * P := by linarith only [h4, hzP, σ0]
      have h3 : |R - σ| ≤ 8 / 2 ^ 56 * P := by
        have := abs_sub_le R z σ
        linarith only [this, hn, h2, h4, hσP, h5]
      rw [← sub_mul, abs_mul, abs_of_pos p]
      have h6 := mul_le_mul_of_nonneg_right h3 p.le
      have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [mul_assoc, hPk, e22] at h6
      generalize (2 : ℝ) ^ (-1075 : ℤ) = η' at *
      linarith only [h6, umin, e74, p75]
    · have := small (not_le.1 hS)
      linarith only [this, umin, e74]

/-- **A rounded value times `2^k`**, `k ≤ -200`, with an absolute error of `2^(-1081 - k)`. -/
theorem back_abs {R C : Binary64} {σ z : ℝ} {k : ℤ} (fR : Fin64 R) (hR : |val R| ≤ 2 ^ (1000 : ℤ)) (fC : Fin64 C) (vC : val C = 2 ^ k)
    (vR : val R = Model.roundAt fmt z) (hk : k ≤ -200) (h0 : 0 < σ)
    (h : |z - σ| ≤ 29 / 2 ^ 59 * σ + 2 ^ (-1081 - k)) : Close64 (R * C) (σ * 2 ^ k) 0 := by
  have p := two_zpow_pos k
  have k1 : (2 : ℝ) ^ k ≤ 1 := by simpa using zl (show k ≤ 0 by omega)
  have f : Fin64 (R * C) := mul_fin fR fC (by
    rw [vC, abs_mul, abs_of_pos p]
    exact (mul_le_of_le_one_right (abs_nonneg _) k1).trans (hR.trans (zl (by norm_num))))
  refine .inl ⟨f, ?_⟩
  rw [zpow_zero, one_mul, mul_val f, vC, vR]
  have e : (2 : ℝ) ^ (-1081 - k) * 2 ^ k = 2 ^ (-1081 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  by_cases c : (2 : ℝ) ^ (-1081 - k) ≤ 2 / 2 ^ 59 * σ
  · refine round_back ?_ (h.trans (by linarith only [c]))
    have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-1081 - k) := zl (by omega)
    have h2 : (2 : ℝ) / 2 ^ 59 * σ ≤ 1 * σ := mul_le_mul_of_nonneg_right (by norm_num) h0.le
    linarith only [h1, h2, c]
  · -- the result is subnormal, and the errors before the last rounding are below half its ulp
    refine faithful ?_
    have u0 := ulp64_ge_min (σ * 2 ^ k)
    have c' : 2 / 2 ^ 59 * (σ * 2 ^ k) ≤ 2 ^ (-1081 : ℤ) := by
      have := mul_le_mul_of_nonneg_right (not_le.1 c).le p.le
      rw [e, mul_assoc] at this; exact this
    have a1 : |z - σ| * 2 ^ k ≤ 29 / 2 ^ 59 * (σ * 2 ^ k) + 2 ^ (-1081 : ℤ) := by
      have := mul_le_mul_of_nonneg_right h p.le
      rw [add_mul, e, mul_assoc] at this; exact this
    have r : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 2 ^ (-1075 : ℤ) := by
      have := roundAt_err z
      rwa [show u = 1 / 2 ^ 53 by norm_num] at this
    have a2 : |Model.roundAt fmt z - z| * 2 ^ k ≤ 1 / 2 ^ 53 * (|z| * 2 ^ k) + 2 ^ (-1200 : ℤ) := by
      have := mul_le_mul_of_nonneg_right r p.le
      refine this.trans ?_
      have h1 : (2 : ℝ) ^ (-1075 : ℤ) * 2 ^ k ≤ 2 ^ (-1200 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; exact zl (by omega)
      rw [add_mul, mul_assoc]
      exact add_le_add le_rfl h1
    have a3 : |z| * 2 ^ k ≤ σ * 2 ^ k + |z - σ| * 2 ^ k := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      have := abs_add_le (z - σ) σ
      rw [sub_add_cancel, abs_of_pos h0] at this; linarith only [this]
    have t := abs_sub_le (Model.roundAt fmt z * 2 ^ k) (z * 2 ^ k) (σ * 2 ^ k)
    rw [show Model.roundAt fmt z * 2 ^ k - z * 2 ^ k = (Model.roundAt fmt z - z) * 2 ^ k by ring,
      show z * 2 ^ k - σ * 2 ^ k = (z - σ) * 2 ^ k by ring, abs_mul, abs_mul, abs_of_pos p] at t
    have e1 : (2 : ℝ) ^ (-1074 : ℤ) = 128 * 2 ^ (-1081 : ℤ) := by
      rw [show (-1074 : ℤ) = 7 + -1081 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have e2 : (2 : ℝ) ^ (-1200 : ℤ) ≤ 1 / 2 ^ 20 * 2 ^ (-1081 : ℤ) := by
      rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zl (by norm_num)
    rw [e1] at u0
    have q := two_zpow_pos (-1081)
    have s0 : 0 < σ * 2 ^ k := mul_pos h0 p
    generalize (2 : ℝ) ^ (-1081 : ℤ) = Q at *
    generalize σ * 2 ^ k = S at *
    generalize |z - σ| * 2 ^ k = D at *
    generalize |z| * 2 ^ k = Z at *
    generalize |Model.roundAt fmt z - z| * 2 ^ k = N at *
    linarith only [t, a1, a2, a3, c', e2, u0, q, s0]

/-- **The same without a scaling**, for `σ ≥ 1`. -/
theorem back_one {R C : Binary64} {σ z : ℝ} (fR : Fin64 R) (hR : |val R| ≤ 2 ^ (1000 : ℤ)) (fC : Fin64 C) (vC : val C = 1)
    (vR : val R = Model.roundAt fmt z) (h0 : 1 ≤ σ) (h : |z - σ| ≤ 31 / 2 ^ 59 * σ) : Close64 (R * C) σ 0 := by
  have g : OnGrid (val R * val C) := by rw [vC, mul_one]; exact onGrid_val fR
  have f : Fin64 (R * C) := mul_fin fR fC (by rw [vC, mul_one]; exact hR.trans (zl (by norm_num)))
  refine .inl ⟨f, ?_⟩
  rw [zpow_zero, one_mul, mul_exact f g, vC, mul_one, vR]
  refine faithful (h.trans ?_)
  have hu := ulp_ge σ
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (by linarith only [h0])] at hu
  linarith only [hu, h0]

end Mathri.Special.F64
