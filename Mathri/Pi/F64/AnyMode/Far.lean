/-
No binary64 lies within `2^-118·πa` of `πa` for a binary64 `0 < a < 2^-60` (`pix_far`): the
statement of the axiom `Mathri.TMD.pix_in_tmd`, proved here from two consecutive convergents of
`π`. With `q = 1952799169684491` and `q' = 9627687726852338 > 2^53`, `|nπ - m| ≥ |qπ - p| ≥
2^-54` for every `0 < n < q'` and every integer `m` (`pi_int_far`), while `a = n·2^e` and a
binary64 near `πa` is `m·2^e`.
-/
module

public import Mathri.Pi.F64.CR.Tiny
public import Mathri.F64.Mode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `nπ` is not close to an integer, for `0 < n < q'`. -/
theorem pi_int_far {n m : ℤ} (hn0 : 0 < n) (hn : n < 9627687726852338) :
    1 / 2 ^ 54 ≤ |(n : ℝ) * Real.pi - m| := by
  obtain ⟨hlo, hhi⟩ := piC_bounds
  have d0 : (1 : ℝ) / 2 ^ 54 ≤ 1952799169684491 * Real.pi - 6134899525417045 := by
    have h : (1 : ℝ) / 2 ^ 54 ≤
        1952799169684491 * ((piC : ℝ) / 2 ^ 126) - 6134899525417045 := by
      unfold piC; norm_num
    have : (piC : ℝ) / 2 ^ 126 ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]; exact hlo
    linarith only [h, this]
  have d1 : 9627687726852338 * Real.pi - 30246273033735921 ≤ 0 := by
    have h : 9627687726852338 * (((piC : ℝ) + 1) / 2 ^ 126) - 30246273033735921 ≤ 0 := by
      unfold piC; norm_num
    have : Real.pi ≤ ((piC : ℝ) + 1) / 2 ^ 126 := by
      rw [le_div_iff₀ (by positivity)]; exact hhi.le
    linarith only [h, this]
  set a : ℤ := n * 30246273033735921 - m * 9627687726852338 with ha
  set b : ℤ := m * 1952799169684491 - n * 6134899525417045 with hb
  have en : n = a * 1952799169684491 + b * 9627687726852338 := by rw [ha, hb]; ring
  have em : m = a * 6134899525417045 + b * 30246273033735921 := by rw [ha, hb]; ring
  have e : (n : ℝ) * Real.pi - m =
      a * (1952799169684491 * Real.pi - 6134899525417045) +
        b * (9627687726852338 * Real.pi - 30246273033735921) := by
    have h1 : (n : ℝ) = a * 1952799169684491 + b * 9627687726852338 := by exact_mod_cast en
    have h2 : (m : ℝ) = a * 6134899525417045 + b * 30246273033735921 := by exact_mod_cast em
    rw [h1, h2]; ring
  have key : (1 ≤ a ∧ b ≤ 0) ∨ (a ≤ -1 ∧ 0 ≤ b) := by
    rcases lt_trichotomy a 0 with h | h | h
    · have h1 : a ≤ -1 := by linarith only [Int.add_one_le_of_lt h]
      refine .inr ⟨h1, not_lt.1 fun h' => ?_⟩
      have h2 : b ≤ -1 := by linarith only [Int.add_one_le_of_lt h']
      linarith only [en, hn0, h1, h2]
    · exfalso
      rw [h, zero_mul, zero_add] at en
      rcases le_or_gt b 0 with h' | h'
      · linarith only [en, hn0, h']
      · have : 1 ≤ b := by linarith only [Int.add_one_le_of_lt h']
        linarith only [en, hn, this]
    · have h1 : 1 ≤ a := by linarith only [Int.add_one_le_of_lt h]
      refine .inl ⟨h1, not_lt.1 fun h' => ?_⟩
      have h2 : 1 ≤ b := by linarith only [Int.add_one_le_of_lt h']
      linarith only [en, hn, h1, h2]
  rw [e]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have b1 : (b : ℝ) ≤ 0 := by exact_mod_cast h2
    refine le_trans ?_ (le_abs_self _)
    have t1 := mul_le_mul a1 d0 (by positivity) (by linarith only [a1])
    have t2 := mul_nonneg_of_nonpos_of_nonpos b1 d1
    linarith only [t1, t2]
  · have a1 : (a : ℝ) ≤ -1 := by exact_mod_cast h1
    have b1 : (0 : ℝ) ≤ b := by exact_mod_cast h2
    refine le_trans ?_ (neg_le_abs _)
    have t1 := mul_le_mul (by linarith only [a1] : (1 : ℝ) ≤ -a) d0 (by positivity)
      (by linarith only [a1])
    have t2 := mul_nonpos_of_nonneg_of_nonpos b1 d1
    linarith only [t1, t2]

/-- **No binary64 near `πa`**, `0 < a < 2^-60`. -/
theorem pix_far (x : Binary64) (hx : Fin64 x) (h0 : 0 < val x) (_ : val x < 1 / 2 ^ 60)
    (y : Binary64) (hy : Fin64 y) :
    Real.pi * val x / 2 ^ 118 < |val y - Real.pi * val x| := by
  have hd := val_tM hx
  set X := ExecFloat.Binary.toNatBits x
  obtain ⟨hm53, hn, hz, -⟩ := tM_facts X
  set n := tM X with hnd
  set e : ℤ := (tEE X : ℤ) - 1075 with he
  have hpe : (0 : ℝ) < 2 ^ e := by positivity
  have hsg : (if X / 2 ^ 63 = 1 then (-1 : ℝ) else 1) = 1 := by
    split_ifs at hd ⊢ with h
    · have : (0 : ℝ) ≤ (n : ℝ) * 2 ^ e := by positivity
      rw [hd] at h0; linarith only [h0, this]
    · rfl
  rw [hsg, one_mul] at hd
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [hd, h] at h0; simp at h0
    · exact h
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  by_contra hc
  have hc' := not_lt.1 hc
  have hylo : 2 * val x < val y := by
    have := (abs_le.1 hc').1
    have h1 := mul_le_mul_of_nonneg_right hpi3.le h0.le
    have h2 : Real.pi * val x / 2 ^ 118 ≤ Real.pi * val x / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    linarith only [this, h1, h2, h0]
  -- `val y` is a multiple of `2^e`
  have hym : ∃ m : ℤ, val y = m * 2 ^ e := by
    obtain ⟨M, f, hf, hM, hf1⟩ := onGrid_val hy
    by_cases hef : e ≤ f
    · refine ⟨M * 2 ^ (f - e).toNat, ?_⟩
      rw [hf]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 3; omega
    exfalso
    have hMr : (M : ℝ) < 2 ^ 53 := by
      exact_mod_cast lt_of_le_of_lt (le_abs_self M) hM
    have h2f : (2 : ℝ) ^ f * 2 ≤ 2 ^ e := by
      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn52 : tE X ≠ 0 := by
      intro h
      have := (hz h).2
      omega
    have hn' : (2 : ℝ) ^ 52 ≤ n := by exact_mod_cast hn hn52
    have hy1 : val y ≤ 2 ^ 53 * 2 ^ f := by
      rw [hf]; exact mul_le_mul_of_nonneg_right hMr.le (by positivity)
    have hx1 : 2 ^ 52 * 2 ^ e ≤ val x := by
      rw [hd]; exact mul_le_mul_of_nonneg_right hn' hpe.le
    linarith only [hylo, hy1, hx1, h2f, h0]
  obtain ⟨m, hm⟩ := hym
  have far := pi_int_far (n := n) (m := m) (by exact_mod_cast hn0)
    (by have : (n : ℤ) < 2 ^ 53 := by exact_mod_cast hm53
        omega)
  have e1 : |val y - Real.pi * val x| = 2 ^ e * |((n : ℤ) : ℝ) * Real.pi - m| := by
    have h : val y - Real.pi * val x = 2 ^ e * (m - (n : ℝ) * Real.pi) := by rw [hm, hd]; ring
    rw [h, abs_mul, abs_of_pos hpe, abs_sub_comm, Int.cast_natCast]
  have e2 : Real.pi * val x / 2 ^ 118 < 2 ^ e * (1 / 2 ^ 54) := by
    have hnr : (n : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hm53.le
    have h1 : Real.pi * val x ≤ 4 * (2 ^ 53 * 2 ^ e) := by
      rw [hd]
      exact mul_le_mul hpi4 (mul_le_mul_of_nonneg_right hnr hpe.le) (by positivity) (by norm_num)
    linarith only [h1, hpe]
  have := mul_le_mul_of_nonneg_left far hpe.le
  linarith only [this, e1, e2, hc']

end Mathri.Pi
