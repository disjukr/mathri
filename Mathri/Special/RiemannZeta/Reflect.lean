/-
`ζ(s)` far below 0, from the functional equation: for `s < 0`

    ζ(s) = 2·(2π)^(s-1)·sin(πs/2)·Γ(1-s)·ζ(1-s),

so `ζ` has the sign of `sin(πs/2)` (`zetaR_sign_pos`, `zetaR_sign_neg`), and where that sine is at least
`2^-17` in magnitude and `s ≤ -80`, `|ζ(s)| > 2^130` (`zetaR_big`).
-/
module

public import Mathri.Special.RiemannZeta.Check
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.RiemannZeta

open _root_.Real
open scoped Nat

theorem zetaR_reflect {s : ℝ} (hs : s < 0) :
    zetaR s = 2 * (2 * π) ^ (-(1 - s)) * Gamma (1 - s) * sin (π * s / 2) * zetaR (1 - s) := by
  have h := riemannZeta_one_sub (s := ((1 - s : ℝ) : ℂ)) (fun n h => by
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at this
    linarith only [this, hs, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (fun h => by
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith only [this, hs])
  have h1 : (1 : ℂ) - ((1 - s : ℝ) : ℂ) = (s : ℂ) := by push_cast; ring
  have h2 : riemannZeta ((1 - s : ℝ) : ℂ) = ((zetaR (1 - s) : ℝ) : ℂ) := by
    rw [zetaR]
    refine Complex.ext (by simp) ?_
    rw [Complex.ofReal_im]
    exact riemannZeta_im_eq_zero_of_one_lt (by linarith only [hs])
  have h3 : (2 * (π : ℂ)) ^ (-((1 - s : ℝ) : ℂ)) = (((2 * π) ^ (-(1 - s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have h4 : Complex.cos ((π : ℂ) * ((1 - s : ℝ) : ℂ) / 2) = ((sin (π * s / 2) : ℝ) : ℂ) := by
    rw [← Real.cos_pi_div_two_sub, Complex.ofReal_cos]; congr 1; push_cast; ring
  rw [h1, h2, h3, h4, Complex.Gamma_ofReal] at h
  unfold zetaR at h ⊢
  rw [h]
  norm_cast

private theorem fac_pos {s : ℝ} (hs : s < 0) :
    0 < 2 * (2 * π) ^ (-(1 - s)) * Gamma (1 - s) ∧ 1 ≤ zetaR (1 - s) :=
  ⟨mul_pos (by positivity) (Gamma_pos_of_pos (by linarith only [hs])), one_le_zetaR (by linarith only [hs])⟩

theorem zetaR_sign_pos {s : ℝ} (hs : s < 0) (h : 0 < sin (π * s / 2)) : 0 < zetaR s := by
  obtain ⟨h1, h2⟩ := fac_pos hs
  rw [zetaR_reflect hs]
  exact mul_pos (mul_pos h1 h) (by linarith only [h2])

theorem zetaR_sign_neg {s : ℝ} (hs : s < 0) (h : sin (π * s / 2) < 0) : zetaR s < 0 := by
  obtain ⟨h1, h2⟩ := fac_pos hs
  rw [zetaR_reflect hs]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h) (by linarith only [h2])

private theorem fac_big : ∀ n : ℕ, (2 : ℝ) ^ 150 * 7 ^ (n + 82) ≤ ((n + 80)! : ℕ)
  | 0 => by
    have : 2 ^ 150 * 7 ^ 82 ≤ (80)! := by decide +kernel
    exact_mod_cast this
  | n + 1 => by
    have h := fac_big n
    rw [show n + 1 + 80 = (n + 80) + 1 by ring, Nat.factorial_succ, show n + 1 + 82 = (n + 82) + 1 by ring, pow_succ (7 : ℝ)]
    push_cast
    have h1 : (7 : ℝ) ≤ n + 80 + 1 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 := mul_le_mul h1 h (by positivity) (by positivity)
    linarith only [h2]

theorem zetaR_big {s : ℝ} (hs : s ≤ -80) (h : 1 / 2 ^ 17 ≤ |sin (π * s / 2)|) : 2 ^ 130 < |zetaR s| := by
  have hs0 : s < 0 := by linarith only [hs]
  obtain ⟨h1, h2⟩ := fac_pos hs0
  rw [zetaR_reflect hs0, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos (by linarith only [h2] : 0 < zetaR (1 - s))]
  -- `n + 81 ≤ 1 - s < n + 82`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊1 - s⌋₊ = n + 81 := by
    have : 81 ≤ ⌊1 - s⌋₊ := Nat.le_floor (by push_cast; linarith only [hs])
    exact ⟨⌊1 - s⌋₊ - 81, by omega⟩
  have b1 : ((n + 81 : ℕ) : ℝ) ≤ 1 - s := by rw [← hn]; exact Nat.floor_le (by linarith only [hs0])
  have b2 : 1 - s < ((n + 81 : ℕ) : ℝ) + 1 := by rw [← hn]; exact Nat.lt_floor_add_one _
  have hG : ((n + 80)! : ℝ) ≤ Gamma (1 - s) := by
    have e : Gamma ((n + 81 : ℕ) : ℝ) = (n + 80)! := by
      have := Real.Gamma_nat_eq_factorial (n + 80)
      rw [← this]; congr 1; push_cast; ring
    rw [← e]
    refine Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ b1 <;> simp only [Set.mem_Ici]
    · push_cast; linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · linarith only [hs]
  have h7 : 2 * π ≤ 7 := by linarith only [pi_lt_d2]
  have hP : 1 / (7 : ℝ) ^ (n + 82) ≤ (2 * π) ^ (-(1 - s)) := by
    rw [rpow_neg (by positivity), ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine (rpow_le_rpow (by positivity) h7 (by linarith only [hs0])).trans ?_
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast at b2 ⊢; linarith only [b2])
  have hF := fac_big n
  have k1 : (2 : ℝ) ^ 150 ≤ (2 * π) ^ (-(1 - s)) * Gamma (1 - s) := by
    have := mul_le_mul hP (hF.trans hG) (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have k2 : 2 ^ 151 ≤ 2 * (2 * π) ^ (-(1 - s)) * Gamma (1 - s) := by linarith only [k1]
  have k3 := mul_le_mul k2 h (by positivity) h1.le
  have k4 := mul_le_mul k3 h2 (by norm_num) (mul_nonneg h1.le (abs_nonneg _))
  refine lt_of_lt_of_le ?_ k4
  norm_num

/-- `sin(πs/2) ≥ t` for `s = 4a + t`, `0 ≤ t ≤ 1`, and at `4a + 2 - t`. -/
theorem sin_ge {s t : ℝ} {a : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : s = 4 * a + t ∨ s = 4 * a + 2 - t) :
    t ≤ sin (π * s / 2) := by
  have h2 := Real.mul_le_sin (x := π * t / 2) (by positivity) (by nlinarith only [h1, pi_pos])
  have e : 2 / π * (π * t / 2) = t := by field_simp
  rw [e] at h2
  rcases h with rfl | rfl
  · rw [show π * (4 * a + t) / 2 = π * t / 2 + a * (2 * π) by ring, Real.sin_add_int_mul_two_pi]; exact h2
  · rw [show π * (4 * a + 2 - t) / 2 = π - π * t / 2 + a * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
      Real.sin_pi_sub]; exact h2

/-- `ζ(s) - 1 ≤ 2^(2-s)`. -/
theorem zetaR_sub_one_le {s : ℝ} (hs : 2 ≤ s) : zetaR s - 1 ≤ 2 ^ (2 - s) := by
  have h := FloatLib.Numerics.hasSum_zeta (by linarith only [hs] : 1 < s) one_pos
  have h2 := FloatLib.Numerics.hasSum_zeta (by norm_num : (1 : ℝ) < 2) one_pos
  have e : FloatLib.Numerics.zeta s 1 = zetaR s :=
    FloatLib.Numerics.zeta_one_eq_riemannZeta (by linarith only [hs])
  have e2 : FloatLib.Numerics.zeta 2 1 = zetaR 2 := FloatLib.Numerics.zeta_one_eq_riemannZeta (by norm_num)
  rw [e] at h
  rw [e2] at h2
  have z2 : zetaR 2 ≤ 2 := by
    have : zetaR 2 = π ^ 2 / 6 := by
      unfold zetaR
      rw [Complex.ofReal_ofNat, riemannZeta_two]; norm_cast
    rw [this]; nlinarith only [pi_lt_d2, pi_pos]
  have t := (hasSum_nat_add_iff' 1).2 h
  have t2 := ((hasSum_nat_add_iff' 1).2 h2).mul_left ((2 : ℝ) ^ (2 - s))
  have le := hasSum_le (fun n => ?_) t t2
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_rpow] at le
    have p0 : (0 : ℝ) < 2 ^ (2 - s) := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith only [z2] : zetaR 2 - 1 ≤ 1) p0.le
    linarith only [le, this]
  · have hn : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    generalize ((n + 1 : ℕ) : ℝ) + 1 = m at hn ⊢
    have m0 : 0 < m := by linarith only [hn]
    rw [show -s = (2 - s) + -2 by ring, rpow_add m0]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos two_pos hn (by linarith only [hs])) (by positivity)

end Mathri.Special.RiemannZeta
