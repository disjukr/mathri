/-
The last rounding: a value within `0.99·rlim v K` of `v` rounds to one within `ulp v + K` (`rnd_lim`), where `K = 2^-53·|x·f'|` in the promise.

Where the value is in the next binade, whose grid is twice as wide, the rounding adds up to `ulp v`, not half of it. `ulp v/2 + K` before the rounding is thus
not enough just below a power of two; `rlim v K = max ((2^-53·|v| + K)/2) K` is.
`rnd_twice` is the same for a value that is rounded, multiplied by `2^m` and rounded again, as where the result may be subnormal.
-/
module

public import Mathri.F64.EFT
import Mathri.F64.Quick
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The bound of the error before the last rounding. -/
noncomputable def rlim (v K : ℝ) : ℝ := max ((1 / 2 ^ 53 * |v| + K) / 2) K

/-- `r` is as near to `z` as every point of the grids of spacing `2^c` and more. -/
private def Nr (c : ℤ) (r z : ℝ) : Prop := ∀ c' : ℤ, c ≤ c' → ∀ n : ℤ, |n| ≤ 2 ^ 53 → |r - z| ≤ |n * 2 ^ c' - z|

private theorem nr_round {c : ℤ} (hc : -1074 ≤ c) (z : ℝ) : Nr c (Model.roundAt fmt z) z :=
  fun c' h n hn => round_nearest (onGrid_of_int_le n c' hn (hc.trans h)) z

/-- Half the spacing of a grid that reaches `z`. -/
private theorem Nr.half {c c' : ℤ} {r z : ℝ} (H : Nr c r z) (hc : c ≤ c') (h : |z| ≤ 2 ^ 53 * 2 ^ c') : |r - z| ≤ 2 ^ c' / 2 := by
  have u0 : (0 : ℝ) < 2 ^ c' := by positivity
  set n := round (z / 2 ^ c') with hn
  have a := abs_sub_round (z / 2 ^ c')
  rw [← hn] at a
  have b : |z / 2 ^ c'| ≤ 2 ^ 53 := by rwa [abs_div, abs_of_pos u0, div_le_iff₀ u0]
  have m : |n| ≤ 2 ^ 53 := by
    have h1 : |(n : ℝ)| < 2 ^ 53 + 1 := by
      have t := abs_sub_abs_le_abs_sub (n : ℝ) (z / 2 ^ c')
      rw [abs_sub_comm] at t
      linarith only [t, a, b]
    have h2 : |n| < 2 ^ 53 + 1 := by exact_mod_cast h1
    omega
  refine (H c' hc n m).trans ?_
  have e : (n : ℝ) * 2 ^ c' - z = -((z / 2 ^ c' - n) * 2 ^ c') := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos u0]
  calc _ ≤ 1 / 2 * (2 : ℝ) ^ c' := mul_le_mul_of_nonneg_right a u0.le
    _ = _ := by ring

/-- The end of a grid. -/
private theorem Nr.far {c c' : ℤ} {r z : ℝ} (H : Nr c r z) (hc : c ≤ c') (q : 2 ^ 53 * 2 ^ c' ≤ |z|) : |r - z| ≤ |z| - 2 ^ 53 * 2 ^ c' := by
  rcases le_total 0 z with s | s
  · have g := H c' hc (2 ^ 53) (by norm_num)
    push_cast at g
    rw [abs_of_nonneg s] at q ⊢
    refine g.trans (le_of_eq ?_)
    rw [abs_of_nonpos (by linarith only [q])]; ring
  · have g := H c' hc (-2 ^ 53) (by norm_num)
    push_cast at g
    rw [abs_of_nonpos s] at q ⊢
    refine g.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith only [q])]; ring

private theorem lim_core {r z v K : ℝ} {c : ℤ} (e : ulp v = 2 ^ c) (hv : |v| < 2 ^ 53 * 2 ^ c) (H : Nr c r z)
    (h : |z - v| ≤ 99 / 100 * rlim v K) (K0 : 0 ≤ K) : |r - v| ≤ ulp v + K := by
  have ug := ulp_ge v
  rw [e] at ug ⊢
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at ug
  have u0 : (0 : ℝ) < 2 ^ c := by positivity
  have t := abs_sub_le r z v
  have zv := abs_sub_abs_le_abs_sub z v
  have cs : |z - v| ≤ (2 ^ c + K) / 2 ∨ |z - v| ≤ 99 / 100 * K := by
    rw [rlim] at h
    rcases le_total ((1 / 2 ^ 53 * |v| + K) / 2) K with d | d
    · rw [max_eq_right d] at h; exact .inr h
    · rw [max_eq_left d] at h; left; linarith only [h, ug, K0, u0]
  rcases cs with d | d
  · rcases le_total |z| (2 ^ 53 * 2 ^ c) with q | q
    · linarith only [t, d, H.half le_rfl q, K0, u0]
    · linarith only [t, d, H.far le_rfl q, zv, hv]
  · rcases le_total |z| (2 ^ 53 * 2 ^ (c + 1)) with q | q
    · have g := H.half (by omega) q
      rw [zpow_add_one₀ two_ne_zero] at g
      linarith only [t, d, g, K0]
    · -- far beyond: the rounding is negligible against `K`
      have z0 : 0 < |z| := lt_of_lt_of_le (by positivity) q
      obtain ⟨k, k1, k2⟩ := exists_mem_Ioc_zpow (x := |z| / 2 ^ 53) (y := (2 : ℝ)) (by positivity) (by norm_num)
      rw [lt_div_iff₀ (by positivity)] at k1
      rw [div_le_iff₀ (by positivity)] at k2
      have ck : c + 1 ≤ k + 1 := by
        have : (2 : ℝ) ^ (c + 1) ≤ 2 ^ (k + 1) := by
          refine le_of_mul_le_mul_right ((le_of_eq ?_).trans (q.trans k2)) (by positivity : (0 : ℝ) < 2 ^ 53)
          ring
        exact (zpow_le_zpow_iff_right₀ (by norm_num)).1 this
      have g := H.half (c' := k + 1) (by omega) (by rw [mul_comm]; exact k2)
      rw [zpow_add_one₀ two_ne_zero] at g q
      linarith only [t, d, g, k1, zv, q, hv, u0]

/-- **The last rounding.** -/
theorem rnd_lim {z v K : ℝ} (h : |z - v| ≤ 99 / 100 * rlim v K) (K0 : 0 ≤ K) : |Model.roundAt fmt z - v| ≤ ulp v + K := by
  obtain ⟨c, hc, e, hv, -⟩ := ulp_spec v
  rw [show c + 53 = 53 + c by ring, zpow_add₀ two_ne_zero] at hv
  exact lim_core e (by exact_mod_cast hv) (nr_round hc z) h K0

/-- `2^m·RN(a)` is on the grid, or it is below `2^-1022` and within `2^-1076` of `2^m·a`. -/
private theorem scale_cases (a : ℝ) (m : ℤ) : OnGrid (2 ^ m * Model.roundAt fmt a) ∨
    |2 ^ m * Model.roundAt fmt a| ≤ 2 ^ (-1022 : ℤ) ∧ |2 ^ m * Model.roundAt fmt a - 2 ^ m * a| ≤ 2 ^ (-1076 : ℤ) := by
  obtain ⟨n, e, hb, hn, he⟩ := onGrid_roundAt a
  have N : ∀ c, -1074 ≤ c → Nr c (Model.roundAt fmt a) a := fun c hc => nr_round hc a
  set b := Model.roundAt fmt a
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  have hs : (2 : ℝ) ^ m * b = n * 2 ^ (e + m) := by rw [hb, zpow_add₀ two_ne_zero]; ring
  rcases le_or_gt (-1074) (e + m) with h | h
  · left; rw [hs]; exact onGrid_of_int n _ hn h
  have n1 : |(n : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hn.le
  have sb : |2 ^ m * b| ≤ 2 ^ (-1022 : ℤ) := by
    rw [hs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + m))]
    calc _ ≤ (2 : ℝ) ^ 53 * 2 ^ (-1075 : ℤ) := mul_le_mul n1 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = _ := by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
  -- the grid of `RN(a)` below `2^(-1022 - m)`
  obtain ⟨c, hc⟩ : ∃ c, c = -1075 - m := ⟨_, rfl⟩
  have k2 : (2 : ℝ) ^ m * (2 ^ 53 * 2 ^ c) = 2 ^ (-1022 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; rw [hc]; push_cast; ring
  rcases le_total |a| (2 ^ 53 * 2 ^ c) with q | q
  · refine .inr ⟨sb, ?_⟩
    have r := (N c (by omega)).half le_rfl q
    rw [← mul_sub, abs_mul, abs_of_pos m0]
    calc _ ≤ (2 : ℝ) ^ m * (2 ^ c / 2) := mul_le_mul_of_nonneg_left r m0.le
      _ = 2 ^ (m + c - 1) := by rw [zpow_sub_one₀ two_ne_zero, zpow_add₀ two_ne_zero]; ring
      _ = _ := by congr 1; rw [hc]; ring
  · -- it is `±2^-1022`
    left
    have g := (N c (by omega)).far le_rfl q
    have t := abs_sub_abs_le_abs_sub a b
    rw [abs_sub_comm] at t
    have b1 : |2 ^ m * b| = 2 ^ (-1022 : ℤ) := by
      refine le_antisymm sb ?_
      rw [abs_mul, abs_of_pos m0, ← k2]
      exact mul_le_mul_of_nonneg_left (by linarith only [g, t]) m0.le
    rcases abs_choice (2 ^ m * b) with x | x
    · rw [← x, b1]; simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
    · rw [← neg_neg (2 ^ m * b), ← x, b1]; simpa using onGrid_of_int (-1) (-1022) (by norm_num) (by norm_num)

/-- **A value rounded, multiplied by `2^m` and rounded again**; `2^m` may be large only for a large `v`. -/
theorem rnd_twice {a v K : ℝ} {m : ℤ} (h : |2 ^ m * a - v| ≤ 99 / 100 * rlim v K) (K0 : 0 ≤ K) (hm : m ≤ 0 ∨ (2 : ℝ) ^ (m - 1074) ≤ ulp v) :
    |Model.roundAt fmt (2 ^ m * Model.roundAt fmt a) - v| ≤ ulp v + K := by
  obtain ⟨c, hc, e, hv, -⟩ := ulp_spec v
  rw [show c + 53 = 53 + c by ring, zpow_add₀ two_ne_zero] at hv
  have hv : |v| < 2 ^ 53 * 2 ^ c := by exact_mod_cast hv
  have cm : -1074 ≤ c - m := by
    rcases hm with g | g
    · omega
    · rw [e] at g
      have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 g
      omega
  have m0 : (0 : ℝ) < 2 ^ m := by positivity
  rcases scale_cases a m with s | ⟨s1, s2⟩
  · rw [roundAt_of_onGrid s]
    refine lim_core e hv (fun c' h' n hn => ?_) h K0
    have g := nr_round cm a (c' - m) (by omega) n hn
    have e2 : (n : ℝ) * 2 ^ c' - 2 ^ m * a = 2 ^ m * (n * 2 ^ (c' - m) - a) := by
      rw [zpow_sub₀ two_ne_zero]; field_simp
    rw [e2, ← mul_sub, abs_mul, abs_mul, abs_of_pos m0]
    exact mul_le_mul_of_nonneg_left g m0.le
  · set w := 2 ^ m * Model.roundAt fmt a
    have p22 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 54 * 2 ^ (-1076 : ℤ) := by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
    have p75 : (2 : ℝ) ^ (-1074 : ℤ) = 4 * 2 ^ (-1076 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
    set q : ℝ := 2 ^ (-1076 : ℤ)
    have q0 : 0 < q := by positivity
    have r := (nr_round le_rfl w).half le_rfl (by rw [p75]; linarith only [s1, p22, q0])
    rw [p75] at r
    have u1 : 4 * q ≤ ulp v := by rw [← p75, e]; exact zpow_le_zpow_right₀ (by norm_num) hc
    have t1 := abs_sub_le (Model.roundAt fmt w) w v
    have t2 := abs_sub_le w (2 ^ m * a) v
    have t3 := abs_sub_abs_le_abs_sub v w
    rw [abs_sub_comm v w] at t3
    rw [rlim] at h
    rcases le_total ((1 / 2 ^ 53 * |v| + K) / 2) K with d | d
    · rw [max_eq_right d] at h; linarith only [h, r, u1, t1, t2, s2, K0, q0]
    · rw [max_eq_left d] at h
      rw [p22] at s1
      linarith only [h, r, u1, t1, t2, t3, s1, s2, K0, q0]

end Mathri.Special.BesselN.F64
