/-
The binary32 numbers up to 1/2 by their words, and the points between them (`hv`): what the slow path bisects.
-/
module

public import Mathri.F32.Interval
public import Mathri.F32.Cmp
import Mathri.F32.EFT
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of 1/2, twice. -/
def cap : ℕ := 0x7e000000

/-- The number of the word `n/2`, or for an odd `n` the middle to the next one. -/
noncomputable def hv (n : ℕ) : ℝ := (wordVal (n / 2) + wordVal ((n + 1) / 2)) / 2

/-- A word and the next: `m` and `m + 1` units. -/
theorem word_step {w : ℕ} (h : w < 0x3f000000) : ∃ m : ℕ, ∃ c : ℤ, -149 ≤ c ∧ c ≤ -25 ∧ m < 2 ^ 24 ∧ (2 ^ 23 ≤ m ∨ c = -149) ∧ wordVal w = m * 2 ^ c ∧
    wordVal (w + 1) = (m + 1) * 2 ^ c := by
  rcases Nat.lt_or_ge w (2 ^ 23) with h1 | h1
  · refine ⟨w, -149, le_rfl, by norm_num, by omega, .inr rfl, by unfold wordVal; rw [ite_eq_left h1], ?_⟩
    unfold wordVal
    by_cases h2 : w + 1 < 2 ^ 23
    · rw [ite_eq_left h2]; push_cast; ring
    · have e : w + 1 = 2 ^ 23 := by omega
      have e' : (w : ℝ) + 1 = 2 ^ 23 := by exact_mod_cast e
      rw [ite_eq_right h2, e, e']; unfold wordAbs32; norm_num
  · refine ⟨2 ^ 23 + w % 2 ^ 23, ((w / 2 ^ 23 : ℕ) : ℤ) - 150, by omega, by omega, by omega, .inl (by omega), by unfold wordVal; rw [ite_eq_right (by omega)]; rfl, ?_⟩
    unfold wordVal
    rw [ite_eq_right (by omega)]
    unfold wordAbs32
    by_cases h2 : w % 2 ^ 23 + 1 < 2 ^ 23
    · rw [show (w + 1) % 2 ^ 23 = w % 2 ^ 23 + 1 by omega, show (w + 1) / 2 ^ 23 = w / 2 ^ 23 by omega]; push_cast; ring
    · have e : w % 2 ^ 23 = 2 ^ 23 - 1 := by omega
      rw [show (w + 1) % 2 ^ 23 = 0 by omega, show (w + 1) / 2 ^ 23 = w / 2 ^ 23 + 1 by omega, e,
        show (((w / 2 ^ 23 + 1 : ℕ) : ℤ) - 150) = ((w / 2 ^ 23 : ℕ) : ℤ) - 150 + 1 by push_cast; ring, zpow_add₀ (by norm_num)]
      norm_num; ring

theorem hv_lt {n : ℕ} : hv n < hv (n + 1) := by
  unfold hv
  have := wordVal_lt (show n / 2 < (n + 2) / 2 by omega)
  rw [show (n + 1 + 1) / 2 = (n + 2) / 2 from rfl]; linarith only [this]

theorem hv_cap : hv cap = 1 / 2 := by
  have : wordVal 0x3f000000 = 1 / 2 := by unfold wordVal wordAbs32; norm_num
  unfold hv cap; norm_num [this]

theorem hv_mono {n m : ℕ} (h : n ≤ m) : hv n ≤ hv m := monotone_nat_of_le_succ (f := hv) (fun _ => hv_lt.le) h

/-- The points have 25 bits. -/
theorem hv_grid {n : ℕ} (h1 : 2 ≤ n) (h : n ≤ cap) : (∃ m e : ℤ, hv n = m * 2 ^ e ∧ |m| ≤ 2 ^ 25 ∧ -150 ≤ e) ∧ 1 / 2 ^ 149 ≤ hv n ∧ hv n ≤ 1 / 2 := by
  refine ⟨?_, ?_, by rw [← hv_cap]; exact hv_mono h⟩
  · rcases eq_or_lt_of_le h with h | h
    · exact ⟨1, -1, by rw [h, hv_cap]; norm_num, by norm_num, by norm_num⟩
    · obtain ⟨m, c, c0, -, m1, -, e1, e2⟩ := word_step (w := n / 2) (by unfold cap at h; omega)
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · refine ⟨m, c, ?_, by push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast m1.le.trans (by norm_num), by omega⟩
        unfold hv
        rw [show (2 * k + 1) / 2 = 2 * k / 2 by omega, e1]; push_cast; ring
      · refine ⟨2 * m + 1, c - 1, ?_, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 2 * m + 1 ≤ 2 ^ 25), by omega⟩
        unfold hv
        rw [show (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 by omega, e1, e2, zpow_sub₀ (by norm_num)]; push_cast; ring
  · refine le_trans (le_of_eq ?_) (hv_mono h1)
    unfold hv wordVal; norm_num

section
variable {n : ℕ} {X : ℝ}

/-- **Rounding from the last interval.** -/
theorem hv_ulp (h0 : 1 ≤ n) (h : n < cap) (X0 : 0 < X) (h1 : n = 1 ∨ hv n * (1 - 3 / 2 / 2 ^ 26) ≤ X) (h2 : X ≤ hv (n + 1) * (1 + 3 / 2 / 2 ^ 26)) :
    |wordVal ((n + 1) / 2) - X| ≤ ulp X ∧ |wordVal ((n + 1) / 2) - X| ≤ 7 / 8 / 2 ^ 25 := by
  obtain ⟨m, c, c0, c1, m1, m2, e1, e2⟩ := word_step (w := n / 2) (by unfold cap at h; omega)
  have u0 : (0 : ℝ) < 2 ^ c := by positivity
  have uu : (2 : ℝ) ^ c ≤ 1 / 2 ^ 25 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) c1; norm_num at this ⊢; exact this
  have U : m * (2 : ℝ) ^ c ≤ X → (2 : ℝ) ^ c ≤ ulp X := fun k => by
    rcases m2 with m2 | m2
    · have : (2 : ℝ) ^ (c + 23) ≤ |X| := by
        rw [abs_of_pos X0]; refine le_trans ?_ k
        rw [zpow_add₀ (by norm_num), mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast m2) u0.le
      have := ulp_ge_pow this
      rwa [show c + 23 - 23 = c by ring] at this
    · obtain ⟨d, hd, hu, -, -⟩ := ulp_spec X
      rw [m2, hu]; exact zpow_le_zpow_right₀ (by norm_num) hd
  have G := ulp_ge X
  rw [abs_of_pos X0] at G
  have mM : (m : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast m1
  have mu := mul_le_mul_of_nonneg_right mM u0.le
  have m0 : (0 : ℝ) ≤ m * 2 ^ c := by positivity
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · -- a number
    have hv1 : hv n = m * 2 ^ c := by unfold hv; rw [show (n + 1) / 2 = n / 2 by omega, e1]; ring
    have hv2 : hv (n + 1) = (m + 1 / 2) * 2 ^ c := by unfold hv; rw [show (n + 1) / 2 = n / 2 by omega, show (n + 1 + 1) / 2 = n / 2 + 1 by omega, e1, e2]; ring
    rw [show (n + 1) / 2 = n / 2 by omega, e1]
    rw [hv1] at h1
    rw [hv2] at h2
    have h1 := h1.resolve_left (by omega)
    set u := (2 : ℝ) ^ c with hu
    rcases le_total (m * u) X with k | k
    · have := U k
      rw [abs_of_nonpos (by linarith only [k])]
      norm_num at h2 mu uu ⊢; constructor <;> linarith only [h2, mu, uu, this, u0]
    · rw [abs_of_nonneg (by linarith only [k])]
      norm_num at h1 mu uu G ⊢; constructor <;> linarith only [h1, mu, uu, G, u0, m0]
  · have hv1 : hv n = (m + 1 / 2) * 2 ^ c := by unfold hv; rw [show (n + 1) / 2 = n / 2 + 1 by omega, e1, e2]; ring
    have hv2 : hv (n + 1) = (m + 1) * 2 ^ c := by
      unfold hv; rw [show (n + 1) / 2 = n / 2 + 1 by omega, show (n + 1 + 1) / 2 = n / 2 + 1 by omega, e2]; ring
    rw [show (n + 1) / 2 = n / 2 + 1 by omega, e2]
    rw [hv2] at h2
    rw [hv1] at h1
    set u := (2 : ℝ) ^ c with hu
    rcases h1 with h1 | h1
    · have m00 : (m : ℝ) * u = 0 := by rw [← e1, h1]; unfold wordVal; norm_num
      have := U (by rw [m00]; exact X0.le)
      have c' : c = -149 := by
        rcases m2 with m2 | m2
        · exfalso; have : (0 : ℝ) < m * u := mul_pos (by exact_mod_cast (by omega : 0 < m)) u0
          linarith only [this, m00]
        · exact m2
      have u2 : u ≤ 1 / 2 ^ 140 := by rw [hu, c']; norm_num
      rw [add_mul, m00] at h2 ⊢
      rw [abs_le, abs_le]; norm_num at h2 u2 ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [h2, u2, this, X0, u0]
    · have := U (by norm_num at h1 mu; linarith only [h1, mu, u0])
      rw [abs_le, abs_le]; norm_num at h1 h2 mu uu ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [h1, h2, mu, uu, this, u0]

/-- The same for `1 - X`, `y` the difference in binary64. -/
theorem compl_ulp {y : ℝ} (hy : |y - (1 - wordVal ((n + 1) / 2))| ≤ 1 / 2 ^ 52) (hy1 : wordVal ((n + 1) / 2) = 1 / 2 → y = 1 / 2) (h0 : 1 ≤ n) (h : n < cap) (X0 : 0 < X) (h1 : n = 1 ∨ hv n * (1 - 3 / 2 / 2 ^ 26) ≤ X) (h2 : X ≤ hv (n + 1) * (1 + 3 / 2 / 2 ^ 26)) :
    |Model.roundAt fmt y - (1 - X)| ≤ ulp (1 - X) := by
  rcases le_or_gt X (1 / 2) with k | k
  · refine faithful ?_
    have := (hv_ulp h0 h X0 h1 h2).2
    have u := ulp_ge_pow (v := 1 - X) (E := -1) (by rw [abs_of_nonneg (by linarith only [k])]; norm_num; linarith only [k])
    have t := abs_sub_le y (1 - wordVal ((n + 1) / 2)) (1 - X)
    rw [show 1 - wordVal ((n + 1) / 2) - (1 - X) = -(wordVal ((n + 1) / 2) - X) by ring, abs_neg] at t
    norm_num at this u hy ⊢; linarith only [this, u, hy, t]
  · have hc : n + 1 = cap := by
      by_contra c
      have a1 := hv_mono (show n + 1 ≤ cap - 1 by omega)
      have a2 : hv (cap - 1) = 1 / 2 - 1 / 2 ^ 26 := by unfold hv wordVal wordAbs32 cap; norm_num
      rw [a2] at a1
      norm_num at a1 h2; linarith only [a1, h2, k]
    have e : wordVal ((n + 1) / 2) = 1 / 2 := by rw [hc]; unfold wordVal wordAbs32 cap; norm_num
    rw [hc, hv_cap] at h2
    have g : Model.roundAt fmt (1 / 2 : ℝ) = 1 / 2 :=
      roundAt_of_onGrid (by have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this)
    rw [hy1 e, g]
    have := ulp_ge (1 - X)
    rw [abs_of_nonneg (by norm_num at h2; linarith only [h2])] at this
    rw [abs_le]; norm_num at h2 this ⊢; constructor <;> linarith only [h2, this, k]

theorem cap_ulp (h1 : 1 / 2 * (1 - 3 / 2 / 2 ^ 26) ≤ X) (h2 : X ≤ 1 / 2 * (1 + 3 / 2 / 2 ^ 26)) : |1 / 2 - X| ≤ ulp X := by
  have := ulp_ge X
  rw [abs_of_nonneg (by norm_num at h1; linarith only [h1])] at this
  rw [abs_le]; norm_num at *; constructor <;> linarith only [h1, h2, this]
end

end Mathri.Special.BetaincInv.F32
