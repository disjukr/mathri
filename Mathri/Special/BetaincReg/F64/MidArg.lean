/-
The three doubles the program's table takes (`mdS0`, `mdS1`, `mdS2`), from the double `B`, a double near `N` and a pair near `T`, and the program
at them (`mdPr`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidErr
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The three arguments. -/
def mdS0 (B : Binary64) : Binary64 := d64 0x4000000000000000 * B - d64 0x3ff0000000000000
def mdS1 (n : Binary64) : Binary64 := d64 0x405c000000000000 * n - d64 0x3ff0000000000000
def mdS2 (t : Pair) : Binary64 := d64 0x4010000000000000 * ((t.1 - d64 0x3fd9400000000000) + t.2)

/-- `F` at the doubles `B`, `n` and the pair `t`. -/
def mdPr (b : Bool) (B n : Binary64) (t : Pair) : Pair := mdF b (mdS0 B) (mdS1 n) (mdS2 t)

private theorem c112 : Fin64 (d64 0x405c000000000000) ∧ val (d64 0x405c000000000000) = 112 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x405c000000000000) (q := 112) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
private theorem c4 : Fin64 (d64 0x4010000000000000) ∧ val (d64 0x4010000000000000) = 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩
private theorem cc : Fin64 (d64 0x3fd9400000000000) ∧ val (d64 0x3fd9400000000000) = 101 / 256 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fd9400000000000) (q := 101 / 256) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩

private theorem big1 : (16 : ℝ) ≤ 2 ^ 1000 := by norm_num
private theorem tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num

variable {B n : Binary64} {t : Pair} {N T : ℝ}

theorem mdS0_ok (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) : s0A.Good 1 (mdS0 B) (2 * val B - 1) := by
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f2, v2⟩ := d64_two
  obtain ⟨f3, v3, -⟩ := op_mul f2 fB (by rw [v2, abs_of_pos (by linarith only [B0])]; linarith only [B1, big1])
  rw [v2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fB))] at v3
  have a : |2 * val B - 1| ≤ 1 := abs_le.2 ⟨by linarith only [B0], by linarith only [B1]⟩
  obtain ⟨f4, r4, -⟩ := op_sub f3 f1 (by rw [v3, v1]; linarith only [a, big1])
  refine avB_good f4 (a.trans (by norm_num)) ?_
  change |val (d64 0x4000000000000000 * B - d64 0x3ff0000000000000) - _| ≤ _
  rcases le_total (1 / 4) (val B) with h | h
  · obtain ⟨-, e⟩ := sub_sterb f3 f1 (by rw [v3, v1]; linarith only [B1]) (by rw [v3, v1]; linarith only [h]) (by rw [v3]; norm_num; linarith only [B1])
    rw [e, v3, v1, sub_self, abs_zero]; positivity
  · rw [r4, v3, v1]
    have e : |2 * val B - 1| = 1 - 2 * val B := by rw [abs_of_neg (by linarith only [h])]; ring
    have := (round_near (2 * val B - 1) (-1) (by norm_num) (by rw [e]; norm_num; linarith only [h]) (by rw [e]; norm_num; linarith only [B0])).1
    exact this.trans (by norm_num)

theorem mdS1_ok (fn : Fin64 n) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225) (hn : |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60) : s1A.Good 1 (mdS1 n) (112 * N - 1) := by
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f2, v2⟩ := c112
  have hn' : |val n - N| ≤ 1 / 2 ^ 51 / 45 := hn.trans (by norm_num; linarith only [N1])
  obtain ⟨a1, a2⟩ := abs_le.1 hn'
  have b1 : |112 * val n| ≤ 2 := by norm_num at a1 a2; exact abs_le.2 ⟨by linarith only [a1, N0], by linarith only [a2, N1]⟩
  obtain ⟨f3, -, e3⟩ := op_mul f2 fn (by rw [v2]; linarith only [b1, big1])
  rw [v2] at e3
  have e3' : |val (d64 0x405c000000000000 * n) - 112 * val n| ≤ 1 / 2 ^ 51 / 2 + 1 / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    norm_num at this e3 ⊢; linarith only [this, e3]
  obtain ⟨m, hm⟩ : ∃ m, m = val (d64 0x405c000000000000 * n) := ⟨_, rfl⟩
  rw [← hm] at e3'
  obtain ⟨c1, c2⟩ := abs_le.1 e3'
  have b2 : |m - 1| ≤ 5 / 4 := by norm_num at a1 a2 c1 c2; exact abs_le.2 ⟨by linarith only [a1, N0, c1], by linarith only [a2, N1, c2]⟩
  obtain ⟨f4, -, e4⟩ := op_sub f3 f1 (by rw [v1, ← hm]; linarith only [b2, big1])
  rw [v1, ← hm] at e4
  have e4' : |val (mdS1 n) - (m - 1)| ≤ 1 / 2 ^ 51 / 2 := by
    have := mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    refine e4.trans ?_
    norm_num at this ⊢; linarith only [this]
  refine avB_good f4 ((abs_le.2 ⟨by linarith only [N0], by linarith only [N1]⟩ : |112 * N - 1| ≤ 1).trans (by norm_num)) ?_
  obtain ⟨d1, d2⟩ := abs_le.1 e4'
  have hn2 := abs_le.1 (hn.trans (add_le_add_left (mul_le_mul_of_nonneg_left N1 (by norm_num)) _))
  norm_num at c1 c2 d1 d2 hn2 ⊢
  exact abs_le.2 ⟨by linarith only [c1, d1, hn2.1], by linarith only [c2, d2, hn2.2]⟩

/-- The error of `s2` in `2^-53`: two roundings below `t = 1/5`, one above. -/
noncomputable def sg (T : ℝ) : ℝ := if T < 1 / 5 then 22 / 10 else 11 / 10

theorem mdS2_ok (ht : Da (1 / 2 ^ 88) t T) (T0 : 1 / 8 ≤ T) (T1 : T ≤ 667 / 1000) :
    Fin64 (mdS2 t) ∧ |val (mdS2 t) - (4 * T - 101 / 64)| ≤ sg T / 2 ^ 53 := by
  obtain ⟨fc, vc⟩ := cc
  obtain ⟨f4, v4⟩ := c4
  have hd := Da.head ht (by rw [abs_of_pos (by linarith only [T0])]; norm_num; linarith only [T0])
  obtain ⟨h, eh⟩ : ∃ h, h = val t.1 := ⟨_, rfl⟩
  obtain ⟨l, el⟩ : ∃ l, l = val t.2 := ⟨_, rfl⟩
  have e0 := ht.err
  have s0 := ht.sh
  rw [← eh] at hd
  rw [← eh, ← el] at e0 s0
  rw [abs_of_pos (by linarith only [T0] : 0 < T)] at hd
  obtain ⟨g1, g2⟩ := abs_le.1 hd.2.2
  have h0 : 0 < h := by norm_num at g1; linarith only [g1, T0]
  have hT : h - T ≤ 1 / 2 ^ 49 ∧ -(1 / 2 ^ 49) ≤ h - T := by norm_num at g1 g2 ⊢; exact ⟨by linarith only [g2, T1], by linarith only [g1, T1]⟩
  rw [abs_of_pos h0] at s0
  have hl : |l| ≤ 1 / 2 ^ 50 := s0.trans (by have := hT.1; norm_num at this ⊢; linarith only [this, T1])
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨q1, q2⟩ := abs_le.1 e0
  -- the first difference
  obtain ⟨r, hr0, hr, hr2⟩ : ∃ r : ℝ, r = (if T < 1 / 5 then 27 / 100 else 0) ∧ Fin64 (t.1 - d64 0x3fd9400000000000) ∧
      |val (t.1 - d64 0x3fd9400000000000) - (h - 101 / 256)| ≤ r / 2 ^ 53 := by
    refine ⟨_, rfl, ?_⟩
    norm_num at hT
    split_ifs with c
    · have a : |h - 101 / 256| ≤ 2696 / 10000 := abs_le.2 ⟨by linarith only [hT.2, T0], by linarith only [hT.1, c]⟩
      obtain ⟨f, -, e⟩ := op_sub ht.fh fc (by rw [vc, ← eh]; linarith only [a, big1])
      rw [vc, ← eh] at e
      refine ⟨f, e.trans ?_⟩
      have := mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have t := tiny
      norm_num at this t ⊢; linarith only [this, t]
    · obtain ⟨f, e⟩ := sub_sterb ht.fh fc (by rw [vc, ← eh]; linarith only [hT.1, T1]) (by rw [vc, ← eh]; linarith only [hT.2, c])
        (by rw [← eh]; norm_num; linarith only [hT.1, T1])
      exact ⟨f, by rw [e, vc, ← eh, sub_self, abs_zero]; norm_num⟩
  obtain ⟨d, ed⟩ : ∃ d, d = val (t.1 - d64 0x3fd9400000000000) := ⟨_, rfl⟩
  rw [← ed] at hr2
  have r1 : r / 2 ^ 53 ≤ 1 / 2 ^ 53 := by rw [hr0]; split_ifs <;> norm_num
  obtain ⟨i1, i2⟩ := abs_le.1 hr2
  have a2 : |d + l| ≤ 2726 / 10000 := by
    norm_num at i1 i2 hT l1 l2 r1; exact abs_le.2 ⟨by linarith only [i1, hT.2, l1, T0, r1], by linarith only [i2, hT.1, l2, T1, r1]⟩
  obtain ⟨f5, -, e5⟩ := op_add hr ht.fl (by rw [← ed, ← el]; linarith only [a2, big1])
  rw [← ed, ← el] at e5
  obtain ⟨z, ez⟩ : ∃ z, z = val (t.1 - d64 0x3fd9400000000000 + t.2) := ⟨_, rfl⟩
  rw [← ez] at e5
  have e5' : |z - (d + l)| ≤ 2727 / 10000 / 2 ^ 53 := by
    refine e5.trans ?_
    have := mul_le_mul_of_nonneg_left a2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have t := tiny
    norm_num at this t ⊢; linarith only [this, t]
  obtain ⟨j1, j2⟩ := abs_le.1 e5'
  have a3 : |z| ≤ 1 := by
    obtain ⟨k1, k2⟩ := abs_le.1 a2
    norm_num at j1 j2; exact abs_le.2 ⟨by linarith only [j1, k1], by linarith only [j2, k2]⟩
  obtain ⟨f6, e6, -⟩ := op_mul f4 f5 (by rw [v4, ← ez, abs_mul, abs_of_pos (by norm_num)]; linarith only [a3, big1])
  have e7 : val (mdS2 t) = 4 * z := by
    refine e6.trans ?_
    rw [v4, ← ez, show (4 : ℝ) * z = 2 * (2 * z) by ring]
    exact roundAt_of_onGrid (onGrid_two_mul (onGrid_two_mul (ez ▸ onGrid_val f5)))
  refine ⟨f6, ?_⟩
  rw [e7]
  have k : r + 2727 / 10000 + 1 / 10000 ≤ sg T / 4 := by rw [hr0, sg]; split_ifs <;> norm_num
  have k' : (r + 2727 / 10000 + 1 / 10000) / 2 ^ 53 ≤ sg T / 4 / 2 ^ 53 := by gcongr
  norm_num at i1 i2 j1 j2 q1 q2 k' ⊢
  exact abs_le.2 ⟨by linarith only [i1, j1, q1, k'], by linarith only [i2, j2, q2, k']⟩

end Mathri.Special.BetaincReg.F64
