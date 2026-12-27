/-
The reduction of the binary64 powers without FMA in any rounding mode: `z·R - 1` with `z` split in two
(`Mathri.Pow.F64.AnyMode.spM`), every step exact (`spM_val`).
-/
module

public import Mathri.Pow.F64.AnyMode.Fn
import Mathri.F64.Hi26
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The split product is exact** in every mode: `z` in `[1/2, 2]`, `R` with 9 bits after the point. -/
theorem spM_val (m : Mode) {z R c : Binary64} (fz : Fin64 z) (fR : Fin64 R) (fc : Fin64 c) {N : ℤ}
    (z1 : 1 / 2 ≤ val z) (z2 : val z ≤ 2) (hR : val R = N / 2 ^ 9) (hN : |N| < 2 ^ 10) (hc : val c = -1)
    (hg : OnGrid (val z * val R + val c)) :
    Fin64 (spM m false z R c) ∧ val (spM m false z R c) = val z * val R + val c := by
  obtain ⟨M, E, vz, m0, m1, -, -, fh, vh⟩ := hi26_spec fz
    (le_trans (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2) z1)
  rw [show Mathri.F64.hi26 z = Mathri.Pow.F64.hi26 z from rfl] at fh vh
  have pE := two_zpow_pos E
  have m0' : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast m0
  have m1' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast m1
  have hE1 : E ≤ -51 := by
    by_contra h
    have h1 := mul_le_mul m0' (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (-50 : ℤ) ≤ E))
      (by positivity) (Nat.cast_nonneg M)
    have h2 : (2 : ℝ) < 2 ^ 52 * 2 ^ (-50 : ℤ) := by norm_num
    linarith only [h1, h2, vz, z2]
  have hE0 : -54 ≤ E := by
    by_contra h
    have h1 := mul_lt_mul_of_pos_right m1' pE
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : E ≤ -55)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    rw [show (2 : ℝ) ^ 53 * 2 ^ (-55 : ℤ) = 1 / 4 by norm_num] at h3
    linarith only [h1, h3, vz, z1]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, -(E + 18) = t := ⟨(-(E + 18)).toNat, by omega⟩
  have tb : t ≤ 36 := by omega
  set K := M / 2 ^ 27 with hK
  set L := M % 2 ^ 27 with hL
  have hM : M = 2 ^ 27 * K + L := (Nat.div_add_mod M (2 ^ 27)).symm
  have K1 : K < 2 ^ 26 := by omega
  have L1 : L < 2 ^ 27 := Nat.mod_lt _ (by norm_num)
  have vl : val z - val (Mathri.Pow.F64.hi26 z) = (L : ℝ) * 2 ^ E := by
    rw [vh, vz, zpow_add₀ (by norm_num), hM]; push_cast
    rw [show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_num]; ring
  have grid : ∀ {n j : ℤ}, |n| < 2 ^ 53 → -1000 ≤ j → j ≤ 100 → |(n : ℝ) * 2 ^ j| ≤ 2 ^ (1023 : ℤ) ∧
      OnGrid ((n : ℝ) * 2 ^ j) := fun {n j} h h0 h1 => by
    refine ⟨?_, onGrid_of_int _ _ h (by omega)⟩
    rw [abs_mul, abs_of_pos (two_zpow_pos j), ← Int.cast_abs]
    have a : ((|n| : ℤ) : ℝ) ≤ 2 ^ (53 : ℤ) := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) by norm_num]; exact_mod_cast h.le
    refine (mul_le_mul a (zpow_le_zpow_right₀ (by norm_num) h1) (two_zpow_pos j).le (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have KN : |(K : ℤ) * N| ≤ 2 ^ 36 := by
    rw [abs_mul, Nat.abs_cast]
    calc (K : ℤ) * |N| ≤ 2 ^ 26 * 2 ^ 10 := mul_le_mul (by exact_mod_cast K1.le) hN.le (abs_nonneg _) (by norm_num)
      _ = 2 ^ 36 := by norm_num
  have LN : |(L : ℤ) * N| ≤ 2 ^ 37 := by
    rw [abs_mul, Nat.abs_cast]
    calc (L : ℤ) * |N| ≤ 2 ^ 27 * 2 ^ 10 := mul_le_mul (by exact_mod_cast L1.le) hN.le (abs_nonneg _) (by norm_num)
      _ = 2 ^ 37 := by norm_num
  -- `zh·R`
  have gh : val (Mathri.Pow.F64.hi26 z) * val R = (((K : ℤ) * N : ℤ) : ℝ) * 2 ^ (E + 18) := by
    rw [vh, hR, show E + 27 = E + 18 + 9 by ring, zpow_add₀ (by norm_num) (E + 18) 9,
      show (2 : ℝ) ^ (9 : ℤ) = 2 ^ 9 by norm_num]; push_cast; ring
  obtain ⟨b1, g1⟩ := grid (n := (K : ℤ) * N) (j := E + 18) (KN.trans_lt (by norm_num)) (by omega) (by omega)
  obtain ⟨f1, v1⟩ := mulM_exact m fh fR (gh ▸ b1) (gh ▸ g1)
  -- `zh·R - 1`
  have e1 : (2 : ℝ) ^ t * 2 ^ (E + 18) = 1 := by
    rw [← zpow_natCast, ← ht, ← zpow_add₀ (by norm_num)]; norm_num
  have gs : val (ExecFloat.Binary.mul (Mathri.Pow.F64.hi26 z) R m) + val c =
      (((K : ℤ) * N - 2 ^ t : ℤ) : ℝ) * 2 ^ (E + 18) := by
    rw [v1, gh, hc]; push_cast; rw [sub_mul, e1]; ring
  have b2 : |(K : ℤ) * N - 2 ^ t| < 2 ^ 53 := by
    have p : (2 : ℤ) ^ t ≤ 2 ^ 36 := pow_le_pow_right₀ (by norm_num) tb
    have a := abs_sub ((K : ℤ) * N) (2 ^ t)
    rw [abs_of_pos (by positivity : (0 : ℤ) < 2 ^ t)] at a
    linarith only [a, p, KN, show (2 : ℤ) ^ 36 + 2 ^ 36 < 2 ^ 53 by norm_num]
  obtain ⟨b3, g3⟩ := grid (n := (K : ℤ) * N - 2 ^ t) (j := E + 18) b2 (by omega) (by omega)
  obtain ⟨f2, v2⟩ := addM_exact m f1 fc (gs ▸ b3) (gs ▸ g3)
  -- `zl` and `zl·R`
  obtain ⟨b4, g4⟩ := grid (n := (L : ℤ)) (j := E) (by rw [Nat.abs_cast]; exact_mod_cast L1.trans (by norm_num))
    (by omega) (by omega)
  have vl' : val z - val (Mathri.Pow.F64.hi26 z) = ((L : ℤ) : ℝ) * 2 ^ E := by rw [vl]; norm_cast
  obtain ⟨f3, v3⟩ := subM_exact m fz fh (vl' ▸ b4) (vl' ▸ g4)
  have gl : val (ExecFloat.Binary.sub z (Mathri.Pow.F64.hi26 z) m) * val R =
      (((L : ℤ) * N : ℤ) : ℝ) * 2 ^ (E - 9) := by
    rw [v3, vl', hR, zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (9 : ℤ) = 2 ^ 9 by norm_num]; push_cast; ring
  obtain ⟨b5, g5⟩ := grid (n := (L : ℤ) * N) (j := E - 9) (LN.trans_lt (by norm_num)) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mulM_exact m f3 fR (gl ▸ b5) (gl ▸ g5)
  -- the sum
  have sum : val (ExecFloat.Binary.add (ExecFloat.Binary.mul (Mathri.Pow.F64.hi26 z) R m) c m) +
      val (ExecFloat.Binary.mul (ExecFloat.Binary.sub z (Mathri.Pow.F64.hi26 z) m) R m) =
      val z * val R + val c := by
    rw [v2, v1, v4, v3]; ring
  have big : |val z * val R + val c| ≤ 2 ^ (1023 : ℤ) := by
    have a : |val R| ≤ 2 := by
      rw [hR, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 9), div_le_iff₀ (by positivity), ← Int.cast_abs]
      exact_mod_cast (by omega : |N| ≤ 2 * 2 ^ 9)
    have b := pm (show |val z| ≤ 2 by rw [abs_of_pos (by linarith only [z1])]; exact z2) a
    have d := abs_add_le (val z * val R) (val c)
    rw [hc, abs_neg, abs_one] at d
    rw [hc]
    refine (show |val z * val R + -1| ≤ 5 by linarith only [b, d]).trans ?_
    exact (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f5, v5⟩ := addM_exact m f2 f4 (sum ▸ big) (sum ▸ hg)
  exact ⟨f5, v5.trans sum⟩

end Mathri.Pow.F64.AnyMode
