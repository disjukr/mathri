/-
Small facts for the check of a row: `2^64·π` as an integer (`pz_near`), the polynomials in `w` (`comp_t`) the effect of
the rounding of `t` (`rnd`), the error of `π·H` (`piH_near`) and the row close to 0 (`zero_near`).
-/
module

public import Mathri.Special.BesselN.F32.RowsCell
import Mathri.Special.BesselN.F32.RowsNum
import Mathri.Real.PiBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselK Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

theorem pz_near : |2 ^ 64 * Real.pi - pz| ≤ 1 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [pz, abs_le]; push_cast
  norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

theorem near_abs {x c d : ℝ} (h : |x - c| ≤ d) : |x| ≤ |c| + d ∧ max 0 (|c| - d) ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub x c
  have h2 := abs_sub_abs_le_abs_sub c x
  rw [abs_sub_comm c x] at h2
  exact ⟨by linarith only [h, h1], max_le (abs_nonneg x) (by linarith only [h, h2])⟩

theorem comp_t (p : List ℤ) (w : ℝ) : ev (comp 0 (-1) 2 p) w = ev p (2 * w - 1) := by
  have := ev_comp 0 (-1) 2 w p
  rw [Nat.zero_mul, pow_zero, one_mul, one_mul, div_one] at this
  rw [this]; congr 1; push_cast; ring

/-- The errors of the evaluation: `c/2^48` of the sum of the magnitudes, and `6·2^-53` in the argument. -/
theorem rnd {P : ℕ} (hP : P ≤ 900) {ws : List ℕ} {Q : List ℤ} (hw : wordsOK P ws Q = true) (c : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ∀ t', |t'| ≤ 1 → |t' - t| ≤ 6 / 2 ^ 53 → |pvF (fls ws) t' - pvF (fls ws) t| + c / 2 ^ 48 * absF (fls ws) + 1 / 2 ^ 900 ≤
      ((c * l1 Q / 2 ^ 48 + 6 * dl Q / 2 ^ 53 + 3 : ℕ) : ℝ) / 2 ^ P := by
  intro t' h1 h2
  obtain ⟨-, w2, w3⟩ := wordsOK_spec hw
  have U0 : (0 : ℝ) < 2 ^ P := by positivity
  rw [le_div_iff₀ U0]
  have d := (dl_spec Q h1 ht).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  rw [← w2, ← w2, ← mul_sub, abs_mul, abs_of_pos U0] at d
  have k1 := div_near (c * l1 Q) (2 ^ 48) (by positivity)
  have k2 := div_near (6 * dl Q) (2 ^ 53) (by positivity)
  have k3 : 1 / 2 ^ 900 * (2 : ℝ) ^ P ≤ 1 := by
    rw [one_div_mul_eq_div]; exact (div_le_one (by positivity)).2 (pow_le_pow_right₀ (by norm_num) hP)
  simp only [Nat.cast_mul, Nat.cast_add, ← w3, Nat.cast_ofNat, Nat.cast_pow] at k1 k2 ⊢
  calc _ = 2 ^ P * |pvF (fls ws) t' - pvF (fls ws) t| + c * (2 ^ P * absF (fls ws)) / 2 ^ 48 + 1 / 2 ^ 900 * 2 ^ P := by ring
    _ ≤ _ := by linarith only [d, k1, k2, k3]

/-- The error of `π·H`, from its bound in integers. -/
theorem piH_near {P Y n N b : ℕ} {iH : List ℤ} {w p : ℝ} (hl : |ev iH (2 * w - 1)| ≤ l1 iH) (hp : 2 ^ P * p = ev iH (2 * w - 1))
    (g3 : |2 ^ (P + 64) * hR n (w * Y) - ev (serK P Y n N) w| ≤ errK P Y n N)
    (r4 : |ev (add (smul pz (comp 0 (-1) 2 iH)) (serK P Y n N)) w - ((0 : ℤ) : ℝ)| ≤ b) :
    2 ^ P * 2 ^ 64 * |Real.pi * p + hR n (w * Y)| ≤ b + ((l1 iH + errK P Y n N : ℕ) : ℝ) := by
  have W0 : (0 : ℝ) < 2 ^ P * 2 ^ 64 := by positivity
  rw [Int.cast_zero, sub_zero, ev_add, ev_smul, comp_t] at r4
  generalize ev iH (2 * w - 1) = pH at *
  generalize ev (serK P Y n N) w = K at *
  generalize l1 iH = lH at *
  generalize errK P Y n N = eK at *
  have hz := pz_near
  rw [← abs_of_pos W0, ← abs_mul]
  rw [pow_add] at g3
  have m1 : |(2 ^ 64 * Real.pi - pz) * pH| ≤ (lH : ℝ) := by
    rw [abs_mul]; exact (mul_le_mul hz hl (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  push_cast at r4 ⊢
  rw [show 2 ^ P * 2 ^ 64 * (Real.pi * p + hR n (w * Y)) =
    (2 ^ 64 * Real.pi - pz) * pH + (pz * pH + K) + (2 ^ P * 2 ^ 64 * hR n (w * Y) - K) by rw [← hp]; ring]
  have a1 := abs_add_le ((2 ^ 64 * Real.pi - pz) * pH + (pz * pH + K)) (2 ^ P * 2 ^ 64 * hR n (w * Y) - K)
  have a2 := abs_add_le ((2 ^ 64 * Real.pi - pz) * pH) (pz * pH + K)
  linarith only [a1, a2, m1, r4, g3]

/-- `RowZ` from the bounds in integers, in units of `2^-(P + 64)`. -/
theorem zero_near {P n ck rk bk eK lH rH : ℕ} {hs : List Binary64} {t y K : ℝ} (g3 : |2 ^ (P + 64) * hR n y - K| ≤ eK)
    (b : |K - ((ck : ℤ) : ℝ)| ≤ rk) (b' : 2 ^ P * 2 ^ 64 * |Real.pi * pvF hs t + hR n y| ≤ bk + ((lH + eK : ℕ) : ℝ))
    (x2 : ∀ t', |t'| ≤ 1 → |t' - t| ≤ 6 / 2 ^ 53 →
      |pvF hs t' - pvF hs t| + ((8 : ℕ) : ℝ) / 2 ^ 48 * absF hs + 1 / 2 ^ 900 ≤ (rH : ℝ) / 2 ^ P)
    (k2 : rk + eK + 2 * 2 ^ (P + 64) ≤ ck) (k3 : rk + eK + 8 * (bk + (lH + eK)) ≤ ck) (k4 : rk + eK + 8 * (rH * 2 ^ 64) ≤ ck) :
    RowZ n hs t y := by
  have U0 : (0 : ℝ) < 2 ^ P := by positivity
  have W0 : (0 : ℝ) < 2 ^ P * 2 ^ 64 := by positivity
  have k2' := (Nat.cast_le (α := ℝ)).2 k2
  have k3' := (Nat.cast_le (α := ℝ)).2 k3
  have k4' := (Nat.cast_le (α := ℝ)).2 k4
  simp only [Nat.cast_add _ (8 * _), Nat.cast_mul 8, Nat.cast_add _ (lH + _)] at k3' k4'
  push_cast at k2' k3' k4' b'
  rw [Int.cast_natCast] at b
  have hh : (ck : ℝ) - rk - eK ≤ 2 ^ P * 2 ^ 64 * hR n y := by
    rw [pow_add] at g3
    linarith only [(abs_le.1 b).1, (abs_le.1 g3).1]
  refine ⟨?_, ?_, fun t' h1 h2 => ?_⟩
  · refine le_of_mul_le_mul_left ?_ W0
    rw [pow_add] at k2'
    linarith only [hh, k2']
  · refine le_of_mul_le_mul_left ?_ W0
    linarith only [hh, k3', b']
  · have x := x2 t' h1 h2
    rw [le_div_iff₀ U0] at x
    refine le_of_mul_le_mul_left ?_ W0
    have := mul_le_mul_of_nonneg_right x (by positivity : (0 : ℝ) ≤ 2 ^ 64)
    push_cast at this
    linarith only [hh, k4', this]

end Mathri.Special.BesselN.F32
