/-
`x·y + z` by an FMA or by two operations, with errors counted as in `Mathri.Special.GammaInc.Rel` (`ab_ma`).
-/
module

public import Mathri.F64.MulAdd
public import Mathri.Special.GammaInc.Rel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc

/-- **A multiply-add.** -/
theorem ab_ma (f : Bool) {n m l N : ℕ} {X Y Z : Binary64} {x y z b d e : ℝ} (hX : Ab n X x b) (hY : Ab m Y y d) (hZ : Ab l Z z e)
    (h1 : Mid (b * d)) (h : Mid (b * d + e)) (hN : n + m + 1 ≤ N) (hl : l ≤ N) (hM : N ≤ 2 ^ 22) :
    Ab (N + 1) (ma f X Y Z) (x * y + z) (b * d + e) := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans hZ.2.1
  have b0 : 0 ≤ b := (abs_nonneg _).trans hX.2.1
  have d0 : 0 ≤ d := (abs_nonneg _).trans hY.2.1
  have hxy : |x * y| ≤ b * d := by rw [abs_mul]; exact mul_le_mul hX.2.1 hY.2.1 (abs_nonneg _) b0
  have hs : |x * y + z| ≤ b * d + e := (abs_add_le _ _).trans (add_le_add hxy hZ.2.1)
  cases f with
  | false =>
    have p := (hX.mul hY h1 (by omega)).mono hN le_rfl
    have k := Ab.addK (K := 1) p (hZ.mono hl le_rfl) h hs (by push_cast; linarith only []) (by omega)
    rwa [one_mul] at k
  | true =>
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (n : ℝ) ≤ 2 ^ 22 := by exact_mod_cast (by omega : n ≤ 2 ^ 22)
    have m1 : (m : ℝ) ≤ 2 ^ 22 := by exact_mod_cast (by omega : m ≤ 2 ^ 22)
    have N1 : (N : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hM
    have nN : (n : ℝ) + m + 1 ≤ N := by exact_mod_cast hN
    have lN : (l : ℝ) ≤ N := by exact_mod_cast hl
    have p := h1.pos
    have s0 := h.pos
    have k : |val X * val Y + val Z - (x * y + z)| ≤ N / 2 ^ 52 * (b * d + e) := by
      have a1 : |(val X - x) * y| ≤ n / 2 ^ 52 * b * d := by
        rw [abs_mul]; exact mul_le_mul hX.2.2 hY.2.1 (abs_nonneg _) (by positivity)
      have a2 : |x * (val Y - y)| ≤ b * (m / 2 ^ 52 * d) := by
        rw [abs_mul]; exact mul_le_mul hX.2.1 hY.2.2 (abs_nonneg _) b0
      have a3 : |(val X - x) * (val Y - y)| ≤ n / 2 ^ 52 * b * (m / 2 ^ 52 * d) := by
        rw [abs_mul]; exact mul_le_mul hX.2.2 hY.2.2 (abs_nonneg _) (by positivity)
      have a4 := abs_add_three ((val X - x) * y) (x * (val Y - y)) ((val X - x) * (val Y - y))
      have a5 := abs_add_le ((val X - x) * y + x * (val Y - y) + (val X - x) * (val Y - y)) (val Z - z)
      rw [show (val X - x) * y + x * (val Y - y) + (val X - x) * (val Y - y) + (val Z - z) = val X * val Y + val Z - (x * y + z) by ring] at a5
      have a6 : (n : ℝ) * m * (b * d) ≤ 2 ^ 22 * 2 ^ 22 * (b * d) := mul_le_mul_of_nonneg_right (mul_le_mul n1 m1 m0 (by norm_num)) p.le
      have a7 := mul_le_mul_of_nonneg_right nN p.le
      have a8 := mul_le_mul_of_nonneg_right lN e0
      rw [show n / 2 ^ 52 * b * (m / 2 ^ 52 * d) = 1 / 2 ^ 104 * ((n : ℝ) * m * (b * d)) by ring] at a3
      have a9 := hZ.2.2
      rw [show (N : ℝ) / 2 ^ 52 * (b * d + e) = 1 / 2 ^ 52 * (N * (b * d)) + 1 / 2 ^ 52 * (N * e) by ring]
      rw [show (l : ℝ) / 2 ^ 52 * e = 1 / 2 ^ 52 * (l * e) by ring] at a9
      rw [show n / 2 ^ 52 * b * d = 1 / 2 ^ 52 * (n * (b * d)) by ring] at a1
      rw [show b * (m / 2 ^ 52 * d) = 1 / 2 ^ 52 * (m * (b * d)) by ring] at a2
      linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, p]
    have q : (N : ℝ) / 2 ^ 52 * (b * d + e) ≤ 1 / 2 ^ 30 * (b * d + e) :=
      mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [N1]) s0.le
    have r := abs_sub_abs_le_abs_sub (val X * val Y + val Z) (x * y + z)
    have big : |val X * val Y + val Z| ≤ 2 * (b * d + e) := by linarith only [r, k, q, hs, s0]
    have top : 2 * (b * d + e) ≤ 2 ^ (1023 : ℤ) := by
      refine (mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans ?_
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have F := fma_fin hX.1 hY.1 hZ.1 (big.trans top)
    refine ⟨F, hs, ?_⟩
    change |val (ExecFloat.Binary.fma X Y Z) - _| ≤ _
    rw [fma_val F]
    have E := roundAt_err (val X * val Y + val Z)
    have t := abs_sub_le (Model.roundAt fmt (val X * val Y + val Z)) (val X * val Y + val Z) (x * y + z)
    have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
    have η0 : η ≤ 1 / 2 ^ 60 * (b * d + e) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (by positivity))
      rw [one_div_mul_one_div, ← pow_add]; norm_num [η]
    rw [u0] at E
    push_cast
    rw [show ((N : ℝ) + 1) / 2 ^ 52 * (b * d + e) = N / 2 ^ 52 * (b * d + e) + 1 / 2 ^ 52 * (b * d + e) by ring]
    have r2 : |val X * val Y + val Z| ≤ (1 + 1 / 2 ^ 30) * (b * d + e) := by linarith only [r, k, q, hs]
    linarith only [E, t, k, r2, η0, s0]

end Mathri.Special.BetaincReg.F32
