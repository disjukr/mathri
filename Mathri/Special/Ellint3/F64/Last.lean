/-
The last addition of a pair and the product by a power of two (`last_ok`): within `ulp Π + 2^-53·D` where the pair is within half of it,
an underflow or an overflow included.
-/
module

public import Mathri.Promise.Cond
import Mathri.Complex.Sinh.F64.Last
import Mathri.Special.F64.RootFaithful
import Mathri.Special.F64.RootScale
import Mathri.Complex.Sinh.Special
import Mathri.F64.Tight
import Mathri.F64.Scale
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RootFaithful (onGrid_scale_down onGrid_scale_up)

set_option exponentiation.threshold 2000

variable {P V g D : ℝ} {m : ℤ}

/-- An ulp, scaled. -/
theorem ulp_scale (h : m ≤ 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V|) : ulp V * 2 ^ m ≤ ulp (V * 2 ^ m) := by
  have t : ∀ v, (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := fun v => by
    obtain ⟨c, hc, e, -⟩ := ulp_spec v
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) hc
  by_cases v0 : V = 0
  · rcases h with h | h
    · rw [v0, zero_mul]
      exact mul_le_of_le_one_right ((by positivity : (0 : ℝ) ≤ _).trans (t 0)) (zpow_le_one_of_nonpos₀ (by norm_num) h)
    · rw [v0, abs_zero] at h; exact absurd h (not_le.2 (by positivity))
  obtain ⟨E, e1, e2⟩ := exists_mem_Ico_zpow (abs_pos.2 v0) (by norm_num : (1 : ℝ) < 2)
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  rcases le_or_gt (-1022) E with c | c
  · have a := ulp_le_of_lt v0 (by omega) e2
    have b := ulp_ge_pow (v := V * 2 ^ m) (E := E + m) (by
      rw [abs_mul, abs_of_pos m0, zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right e1 m0.le)
    refine (mul_le_mul_of_nonneg_right a m0.le).trans (le_trans (le_of_eq ?_) b)
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  · have l : |V| < 2 ^ (-1022 : ℤ) := e2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h := h.resolve_right (not_le.2 l)
    have a := ulp_le_of_lt v0 (E := -1021) le_rfl (l.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
    exact (mul_le_of_le_one_right ((by positivity : (0 : ℝ) ≤ _).trans (t V)) (zpow_le_one_of_nonpos₀ (by norm_num) h)).trans (a.trans (t _))

/-- **The addition.** -/
theorem last_add (g0 : 0 ≤ g) (h : |P - V| ≤ (4998 / 10000 * |V| + g / 2) / 2 ^ 53) : |Model.roundAt fmt P - V| ≤ ulp V + g / 2 ^ 53 := by
  have u := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  have v := abs_nonneg V
  have g1 : 0 ≤ g / 2 ^ 53 := by positivity
  have k : |P - V| ≤ (ulp V + g / 2 ^ 53) / 2 := h.trans (by norm_num at u ⊢; linarith only [u, v])
  have := rn_twice k (by linarith only [g1])
  linarith only [this]

/-- What the scaling leaves of it. -/
private theorem last_sc (hD : g * 2 ^ m ≤ D) (hm : m ≤ 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| ∨ (g + 1 / 2 ^ 1000) * 2 ^ m ≤ D) :
    (ulp V + g / 2 ^ 53) * 2 ^ m ≤ ulp (V * 2 ^ m) + D / 2 ^ 53 := by
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  have fin : (m ≤ 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V|) → (ulp V + g / 2 ^ 53) * 2 ^ m ≤ ulp (V * 2 ^ m) + D / 2 ^ 53 := fun t => by
    have a := ulp_scale t
    have b := div_le_div_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    rw [add_mul, div_mul_eq_mul_div]; exact add_le_add a b
  rcases hm with t | t | t
  · exact fin (.inl t)
  · exact fin (.inr t)
  by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V|
  · exact fin (.inr c)
  obtain ⟨d, -, e, -, -⟩ := ulp_spec (V * 2 ^ m)
  have z : ulp V ≤ 1 / 2 ^ 1000 / 2 ^ 53 := by
    refine (Model.ulpAt_mono fmt ((not_le.1 c).le.trans (le_abs_self _)) : ulp V ≤ ulp (2 ^ (-1022 : ℤ))).trans ?_
    refine (ulp_le_of_lt (by positivity) (E := -1021) le_rfl (by
      rw [abs_of_pos (by positivity)]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))).trans ?_
    rw [show (1 : ℝ) / 2 ^ 1000 / 2 ^ 53 = 2 ^ (-1053 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p : 0 ≤ ulp (V * 2 ^ m) := by rw [e]; positivity
  have b := div_le_div_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have a := mul_le_mul_of_nonneg_right z m0.le
  have : (g + 1 / 2 ^ 1000) * 2 ^ m / 2 ^ 53 = g / 2 ^ 53 * 2 ^ m + 1 / 2 ^ 1000 / 2 ^ 53 * 2 ^ m := by ring
  rw [add_mul]; linarith only [a, b, p, this]

/-- An underflow: three roundings, of which the second is on a grid half as wide. -/
private theorem last_sub (g0 : 0 ≤ g) (hD : g * 2 ^ m ≤ D) (hm : m < 0) (h : |P - V| ≤ (4998 / 10000 * |V| + g / 2) / 2 ^ 53)
    (c : |Model.roundAt fmt P * 2 ^ m| < 2 ^ (-1022 : ℤ)) :
    |Model.roundAt fmt (Model.roundAt fmt P * 2 ^ m) - V * 2 ^ m| ≤ ulp (V * 2 ^ m) + D / 2 ^ 53 := by
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  have half : ∀ {v : ℝ} {E : ℤ}, -1021 ≤ E → |v| < 2 ^ E → |Model.roundAt fmt v - v| ≤ 2 ^ (E - 53) / 2 := fun {v E} hE hv => by
    by_cases v0 : v = 0
    · rw [v0, Model.roundAt_zero, sub_self, abs_zero]; positivity
    · refine (Mathri.Special.RootFaithful.roundAt_sub_le_half_ulp v0 hE hv).trans (le_of_eq ?_)
      rw [show E - 53 = 1 + (E - 54) by ring, zpow_add₀ (by norm_num), zpow_one, mul_div_cancel_left₀ _ (by norm_num)]
  have r1 := half (E := -1021) le_rfl (c.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  -- `P` itself
  have hP : |P| < 2 ^ (-1022 - m) := by
    by_contra q
    have q := not_lt.1 q
    have G : OnGrid ((2 : ℝ) ^ (-1022 - m)) := by
      have := onGrid_of_int 1 (-1022 - m) (by norm_num) (by omega); rwa [Int.cast_one, one_mul] at this
    have k : (2 : ℝ) ^ (-1022 - m) ≤ |Model.roundAt fmt P| := by
      rcases abs_cases P with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e] at q
        have := Model.roundAt_mono fmt q
        rw [roundAt_of_onGrid G] at this; exact this.trans (le_abs_self _)
      · rw [e] at q
        have := Model.roundAt_mono fmt q
        rw [roundAt_of_onGrid G, Model.roundAt_neg] at this; exact this.trans (neg_le_abs _)
    have := mul_le_mul_of_nonneg_right k m0.le
    rw [← zpow_add₀ (by norm_num), sub_add_cancel, ← abs_of_pos m0, ← abs_mul] at this
    exact absurd c (not_lt.2 this)
  have r2 := mul_le_mul_of_nonneg_right (half (by omega) hP) m0.le
  have z1 : (2 : ℝ) ^ (-1022 - m - 53) * 2 ^ m = 2 ^ (-1075 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have z2 : (2 : ℝ) ^ (-1022 - m) * 2 ^ m = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
    rw [← zpow_add₀ (by norm_num), show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have z3 : (2 : ℝ) ^ (-1021 - 53 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
    rw [show (-1021 - 53 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  obtain ⟨d, hd, e, -, -⟩ := ulp_spec (V * 2 ^ m)
  have U : 2 * 2 ^ (-1075 : ℤ) ≤ ulp (V * 2 ^ m) := by rw [e, ← z3]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hV := abs_sub_abs_le_abs_sub V P
  rw [abs_sub_comm] at hV
  have t0 : |Model.roundAt fmt (Model.roundAt fmt P * 2 ^ m) - V * 2 ^ m| ≤ |Model.roundAt fmt (Model.roundAt fmt P * 2 ^ m) - Model.roundAt fmt P * 2 ^ m| +
      |Model.roundAt fmt P - P| * 2 ^ m + |P - V| * 2 ^ m := by
    rw [← abs_of_pos m0, ← abs_mul, ← abs_mul, abs_of_pos m0, show Model.roundAt fmt (Model.roundAt fmt P * 2 ^ m) - V * 2 ^ m =
      Model.roundAt fmt (Model.roundAt fmt P * 2 ^ m) - Model.roundAt fmt P * 2 ^ m + (Model.roundAt fmt P - P) * 2 ^ m + (P - V) * 2 ^ m by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have w1 := mul_le_mul_of_nonneg_right h m0.le
  have w2 := mul_le_mul_of_nonneg_right (hV.trans h) m0.le
  have w3 := mul_le_mul_of_nonneg_right hP.le m0.le
  have w4 := mul_nonneg g0 m0.le
  have w5 := mul_nonneg (abs_nonneg V) m0.le
  rw [z3] at r1
  rw [div_mul_eq_mul_div, z1] at r2
  rw [z2] at w3
  have q0 : (0 : ℝ) < 2 ^ (-1075 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-1075 : ℤ) = q at *
  rw [show (4998 / 10000 * |V| + g / 2) / 2 ^ 53 * 2 ^ m = (4998 / 10000 * (|V| * 2 ^ m) + g * 2 ^ m / 2) / 2 ^ 53 by ring] at w1 w2
  rw [sub_mul] at w2
  refine t0.trans ?_
  generalize |V| * 2 ^ m = v at *
  generalize g * 2 ^ m = G at *
  generalize |P| * 2 ^ m = p at *
  generalize |P - V| * 2 ^ m = a1 at *
  generalize |Model.roundAt fmt P - P| * 2 ^ m = a2 at *
  generalize |Model.roundAt fmt (Model.roundAt fmt P * 2 ^ m) - Model.roundAt fmt P * 2 ^ m| = a3 at *
  clear t0 hV
  norm_num at w1 w2 w3 r1 r2 ⊢
  linarith only [w1, w2, w3, w4, w5, r1, r2, U, hD, q0]

/-- **The rounded sum times `2^m`.** -/
theorem last_ok {s K : Binary64} (fs : Fin64 s) (hs : val s = Model.roundAt fmt P) (fK : Fin64 K) (vK : val K = 2 ^ m) (g0 : 0 ≤ g)
    (h : |P - V| ≤ (4998 / 10000 * |V| + g / 2) / 2 ^ 53) (hD : g * 2 ^ m ≤ D)
    (hm : m ≤ 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| ∨ (g + 1 / 2 ^ 1000) * 2 ^ m ≤ D) : CondClose (s * K) (V * 2 ^ m) D 0 := by
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  have D0 : 0 ≤ D := (mul_nonneg g0 m0.le).trans hD
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have a := (mul_le_mul_of_nonneg_right (last_add g0 h) m0.le).trans (last_sc hD hm)
  rw [← abs_of_pos m0, ← abs_mul, abs_of_pos m0, sub_mul, ← hs] at a
  have mx : max64 = (2 : ℝ) ^ 1024 - 2 ^ 971 := by rw [max64_def]
  unfold CondClose
  rw [zpow_zero, one_mul, e53, one_div_mul_eq_div]
  rcases Mathri.Complex.mul_ovf' fs fK with ⟨f, v⟩ | ⟨f, v⟩
  · refine .inl ⟨f, ?_⟩
    rw [v, vK]
    by_cases c : 0 ≤ m
    · rwa [roundAt_of_onGrid (onGrid_scale_up (onGrid_val fs) c)]
    by_cases c2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val s * 2 ^ m|
    · have k : (2 : ℝ) ^ (-1022 - m) ≤ |val s| := by
        rw [abs_mul, abs_of_pos m0, ← div_le_iff₀ m0, ← zpow_sub₀ (by norm_num)] at c2; exact c2
      rwa [roundAt_of_onGrid (onGrid_scale_down (onGrid_val fs) k (by omega))]
    · rw [hs] at c2 ⊢
      exact last_sub g0 hD (not_le.1 c) h (not_le.1 c2)
  · rw [vK, mx] at v
    rw [vK] at f
    obtain ⟨a1, a2⟩ := abs_le.1 a
    have big : (0 : ℝ) < 2 ^ 1024 - 2 ^ 971 := by norm_num
    rcases abs_cases (val s * 2 ^ m) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at v
    · refine .inr (.inl ⟨by rw [f, Mathri.Complex.infOf64_pos (big.trans v)], ?_⟩)
      linarith only [a2, v]
    · refine .inr (.inr ⟨by rw [f, Mathri.Complex.infOf64_neg (by linarith only [big, v])], ?_⟩)
      linarith only [a1, v]

end Mathri.Special.Ellint3.F64
