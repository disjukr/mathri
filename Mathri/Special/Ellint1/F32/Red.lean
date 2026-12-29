/-
The multiple of `π` nearest to the amplitude of `ellint_1f` (`nF`), as a binary64 value: of the parity that the sign of
the cosine tells, so exact below `2^40` though `x/π` is only rounded, and good to `2^-36` beyond (`nF_spec`).
-/
module

public import Mathri.F64.Ops
public import Mathri.IR
import Mathri.Tgamma.F64.Red
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `p` is `1` for a negative cosine, else `0`: `2·rint((X/π - p)/2) + p`. -/
def nF (X p : Binary64) : Binary64 :=
  d64 0x4000000000000000 * ((X * d64 0x3fd45f306dc9c883 - p) * d64 0x3fe0000000000000 + d64 0x4338000000000000 - d64 0x4338000000000000) + p

/-- On `[p, X]`. -/
def nIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .add64 (.mul64 (.f64 0x4000000000000000) (.sub64 (.add64 (.mul64 (.sub64 (.mul64 (v# 1) (.f64 0x3fd45f306dc9c883)) (v# 0))
    (.f64 0x3fe0000000000000)) (.f64 0x4338000000000000)) (.f64 0x4338000000000000))) (v# 0)

private theorem bg {z : ℝ} (h : |z| ≤ 2 ^ 200) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The reduced amplitude. -/
theorem red_real (X : ℝ) : ∃ (n : ℤ) (r : ℝ), X = n * Real.pi + r ∧ |r| ≤ Real.pi / 2 ∧
    (Real.cos X < 0 → n % 2 = 1 ∧ Real.sin r = -Real.sin X) ∧ (0 < Real.cos X → n % 2 = 0 ∧ Real.sin r = Real.sin X) := by
  have hp := Real.pi_pos
  set n := round (X / Real.pi)
  have h := abs_sub_round (X / Real.pi)
  have hr : |X - n * Real.pi| ≤ Real.pi / 2 := by
    rw [show X - n * Real.pi = (X / Real.pi - n) * Real.pi by field_simp, abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_right h hp.le
    linarith only [this]
  refine ⟨n, X - n * Real.pi, by ring, hr, ?_⟩
  have c0 := Real.cos_nonneg_of_mem_Icc (abs_le.1 hr |>.imp_left (by intro h; linarith only [h]))
  have c1 := Real.cos_sub_int_mul_pi X n
  have s1 := Real.sin_sub_int_mul_pi X n
  rcases Int.emod_two_eq_zero_or_one n with e | e
  · have : (-1 : ℝ) ^ n = 1 := (Int.even_iff.2 e).neg_one_zpow
    rw [this, one_mul] at c1 s1
    rw [c1] at c0
    exact ⟨fun h => absurd c0 (not_le.2 h), fun _ => ⟨e, s1⟩⟩
  · have : (-1 : ℝ) ^ n = -1 := (Int.odd_iff.2 e).neg_one_zpow
    rw [this, neg_one_mul] at c1 s1
    rw [c1] at c0
    exact ⟨fun _ => ⟨e, s1⟩, fun h => absurd c0 (not_le.2 (by linarith only [h]))⟩

private theorem consts : (Fin64 (d64 0x3fd45f306dc9c883) ∧ |val (d64 0x3fd45f306dc9c883) - 1 / Real.pi| ≤ 1 / 2 ^ 50) ∧
    (Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2) ∧
    (Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2) ∧
    (Fin64 (d64 0x4338000000000000) ∧ val (d64 0x4338000000000000) = 6755399441055744) := by
  obtain ⟨a, b⟩ := of_decodes (w := 0x3fd45f306dc9c883) (q := 5734161139222659 / 18014398509481984) (by decide +kernel)
  obtain ⟨c, d⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  obtain ⟨e, f⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  obtain ⟨g, h⟩ := of_decodes (w := 0x4338000000000000) (q := 6755399441055744) (by decide +kernel)
  refine ⟨⟨a, ?_⟩, ⟨c, by exact_mod_cast d⟩, ⟨e, by rw [show d64 0x3fe0000000000000 = ExecFloat.Binary.ofNatBits 0x3fe0000000000000 from rfl, f]; norm_num⟩, ⟨g, by exact_mod_cast h⟩⟩
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  rw [show d64 0x3fd45f306dc9c883 = ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 from rfl, b, abs_le]
  push_cast
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hp]; norm_num at p1 ⊢; linarith only [p1]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp]; norm_num at p2 ⊢; linarith only [p2]

/-- **The multiple of `π`.** -/
theorem nF_spec {X p : Binary64} (fX : Fin64 X) (hX : |val X| ≤ 2 ^ 128) {n : ℤ} (hn : |val X / Real.pi - n| ≤ 1 / 2) (n0 : n ≠ 0)
    (fp : Fin64 p) {P : ℤ} (hp : val p = P) (hP : P = n % 2) :
    Fin64 (nF X p) ∧ |val (nF X p) - n| ≤ 1 / 2 ^ 36 * |(n : ℝ)| := by
  obtain ⟨⟨fi, ei⟩, ⟨f2, e2⟩, ⟨fh, eh⟩, ⟨fm, em⟩⟩ := consts
  have hpi := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have P01 : P = 0 ∨ P = 1 := by omega
  have P0 : (0 : ℝ) ≤ P ∧ (P : ℝ) ≤ 1 := by rcases P01 with h | h <;> rw [h] <;> norm_num
  set x := val X
  set y := x / Real.pi with hy
  have hxy : x = y * Real.pi := by rw [hy]; field_simp
  have y128 : |y| ≤ 2 ^ 128 := by
    rw [hy, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ Real.pi by linarith only [pi3]) (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    linarith only [this, hX]
  have y0 := abs_nonneg y
  have big : (2 : ℝ) ^ 128 * 8 + 2 ^ 60 ≤ 2 ^ 200 := by norm_num
  -- the quotient
  have k1 : |x * val (d64 0x3fd45f306dc9c883) - y| ≤ 1 / 2 ^ 48 * |y| := by
    rw [show x * val (d64 0x3fd45f306dc9c883) - y = y * (Real.pi * (val (d64 0x3fd45f306dc9c883) - 1 / Real.pi)) by
      rw [hxy]; field_simp, abs_mul, abs_mul, abs_of_pos hpi, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ y0
    have := mul_le_mul Real.pi_le_four ei (abs_nonneg _) (by norm_num)
    linarith only [this]
  have a1 := abs_sub_abs_le_abs_sub (x * val (d64 0x3fd45f306dc9c883)) y
  have g1 : Fin64 (X * d64 0x3fd45f306dc9c883) := mul_fin fX fi (bg (by linarith only [a1, k1, y128, big, y0]))
  have r1 := rn_err (x * val (d64 0x3fd45f306dc9c883))
  rw [← mul_val g1] at r1
  set q1 := X * d64 0x3fd45f306dc9c883
  have s1 : |val q1 - y| ≤ 1 / 2 ^ 47 * |y| + 1 / 2 ^ 200 := by
    refine (abs_sub_le _ (x * val (d64 0x3fd45f306dc9c883)) _).trans ?_
    linarith only [r1, k1, a1, y0]
  have a1' := abs_sub_abs_le_abs_sub (val q1) y
  have c200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
  -- less the parity
  have p1 : |val q1 - val p| ≤ |val q1| + 1 := (abs_sub _ _).trans (by rw [hp, abs_of_nonneg P0.1]; linarith only [P0.2])
  have g2 : Fin64 (q1 - p) := sub_fin g1 fp (bg (by linarith only [p1, a1', s1, y128, big, y0, c200]))
  have r2 := rn_err (val q1 - val p)
  rw [← sub_val g2] at r2
  set q2 := q1 - p
  have s2 : |val q2 - (y - P)| ≤ 1 / 2 ^ 46 * |y| + 1 / 2 ^ 50 := by
    have : |val q1 - val p - (y - P)| = |val q1 - y| := by rw [hp]; congr 1; ring
    refine (abs_sub_le _ (val q1 - val p) _).trans ?_
    linarith only [r2, this, s1, p1, a1', y0, c200]
  -- halved
  have b2 : |val q2| ≤ 2 * |y| + 2 := by
    have := abs_sub_abs_le_abs_sub (val q2) (y - P)
    have := abs_sub y P
    rw [abs_of_nonneg P0.1] at this
    linarith only [‹|val q2| - |y - P| ≤ _›, this, s2, y0, P0.2]
  have g3 : Fin64 (q2 * d64 0x3fe0000000000000) := mul_fin g2 fh (bg (by
    rw [eh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [b2, y128, big]))
  have r3 := rn_err (val q2 * (1 / 2))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at r3
  have v3 := mul_val g3
  rw [eh] at v3
  rw [← v3] at r3
  set q3 := q2 * d64 0x3fe0000000000000
  have s3 : |val q3 - (y - P) / 2| ≤ 1 / 2 ^ 46 * |y| + 1 / 2 ^ 49 := by
    have : |val q2 * (1 / 2) - (y - P) / 2| = |val q2 - (y - P)| * (1 / 2) := by
      rw [show val q2 * (1 / 2) - (y - P) / 2 = (val q2 - (y - P)) * (1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (abs_sub_le _ (val q2 * (1 / 2)) _).trans ?_
    linarith only [r3, this, s2, b2, y0, c200]
  have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  have yn : |y| ≤ |(n : ℝ)| + 1 / 2 := by have := abs_sub_abs_le_abs_sub y n; linarith only [this, hn]
  have b3 : |val q3| ≤ |y| + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (val q3) ((y - P) / 2)
    have h2 := abs_sub y P
    rw [abs_of_nonneg P0.1] at h2
    rw [abs_div, abs_two] at h1
    linarith only [h1, h2, s3, y0, P0.2]
  unfold nF
  by_cases hs : |y| ≤ 2 ^ 40
  · -- exact
    obtain ⟨M, hM, -, -, f5, v5⟩ := Mathri.Tgamma.tg_rint g3 (by linarith only [b3, hs, show (2 : ℝ) ^ 40 + 1 ≤ 2 ^ 51 by norm_num])
    obtain ⟨t, ht⟩ : ∃ t : ℤ, n = 2 * t + P := ⟨n / 2, by omega⟩
    have hMt : M = t := by
      have h1 := abs_le.1 hM
      have h2 := abs_le.1 s3
      have h3 := abs_le.1 hn
      have ht' : (n : ℝ) = 2 * t + P := by exact_mod_cast ht
      rw [ht'] at h3
      have u : (1 : ℝ) / 2 ^ 46 * |y| ≤ 1 / 2 ^ 6 := (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by norm_num)
      have l1 : (M : ℝ) - t < 1 := by linarith only [h1.1, h2.2, h3.2, u]
      have l2 : (-1 : ℝ) < M - t := by linarith only [h1.2, h2.1, h3.1, u]
      have l1' : M - t < 1 := by exact_mod_cast l1
      have l2' : -1 < M - t := by exact_mod_cast l2
      omega
    have n40 : |(n : ℝ)| ≤ 2 ^ 41 := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) y
      rw [abs_sub_comm] at this
      linarith only [this, hn, hs]
    have n40' : |n| ≤ 2 ^ 41 := by exact_mod_cast n40
    change Fin64 (d64 0x4000000000000000 * (q3 + d64 0x4338000000000000 - d64 0x4338000000000000) + p) ∧ _
    change Fin64 (q3 + d64 0x4338000000000000 - d64 0x4338000000000000) at f5
    change val (q3 + d64 0x4338000000000000 - d64 0x4338000000000000) = M at v5
    set q5 := q3 + d64 0x4338000000000000 - d64 0x4338000000000000
    have e6 : val (d64 0x4000000000000000) * val q5 = ((2 * t : ℤ) : ℝ) := by rw [e2, v5, hMt]; push_cast; ring
    have ht2 : |2 * t| < 2 ^ 53 := by rw [abs_le] at n40'; rw [abs_lt]; omega
    have t2 : |((2 * t : ℤ) : ℝ)| ≤ 2 ^ 64 := by
      have : |((2 * t : ℤ) : ℝ)| < 2 ^ 53 := by exact_mod_cast ht2
      exact this.le.trans (by norm_num)
    obtain ⟨f6, v6⟩ := mul_ok f2 f5 (by rw [e6]; exact t2)
    rw [e6, roundAt_of_onGrid (onGrid_int _ ht2)] at v6
    have e7 : val (d64 0x4000000000000000 * q5) + val p = (n : ℝ) := by rw [v6, hp, ht]; push_cast; ring
    obtain ⟨f7, v7⟩ := add_ok f6 fp (by rw [e7]; exact n40.trans (by norm_num))
    rw [e7, roundAt_of_onGrid (onGrid_int _ (lt_of_le_of_lt n40' (by norm_num)))] at v7
    refine ⟨f7, ?_⟩
    change |val (d64 0x4000000000000000 * q5 + p) - n| ≤ _
    rw [v7, sub_self, abs_zero]; positivity
  · have hs := (not_le.1 hs).le
    change Fin64 (d64 0x4000000000000000 * (q3 + d64 0x4338000000000000 - d64 0x4338000000000000) + p) ∧
      |val (d64 0x4000000000000000 * (q3 + d64 0x4338000000000000 - d64 0x4338000000000000) + p) - n| ≤ _
    have t4 := abs_add_le (val q3) 6755399441055744
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)] at t4
    have g4 : Fin64 (q3 + d64 0x4338000000000000) := add_fin g3 fm (bg (by rw [em]; norm_num at t4 b3 y128 ⊢; linarith only [t4, b3, y128]))
    have r4 := rn_err (val q3 + 6755399441055744)
    have v4 := add_val g4
    rw [em] at v4
    rw [← v4] at r4
    set q4 := q3 + d64 0x4338000000000000
    have d4 : |val q4 - 6755399441055744 - val q3| ≤ 1 / 2 ^ 53 * |y| + 1 := by
      rw [show val q4 - 6755399441055744 - val q3 = val q4 - (val q3 + 6755399441055744) by ring]
      norm_num at r4 t4 b3 ⊢; linarith only [r4, t4, b3]
    have t5 := abs_sub_abs_le_abs_sub (val q4 - 6755399441055744) (val q3)
    have g5 : Fin64 (q4 - d64 0x4338000000000000) := sub_fin g4 fm (bg (by rw [em]; norm_num at t5 d4 b3 y128 ⊢; linarith only [t5, d4, b3, y128, y0]))
    have r5 := rn_err (val q4 - 6755399441055744)
    have v5 := sub_val g5
    rw [em] at v5
    rw [← v5] at r5
    set q5 := q4 - d64 0x4338000000000000
    have d5 : |val q5 - val q3| ≤ 1 / 2 ^ 51 * |y| + 2 := by
      refine (abs_sub_le _ (val q4 - 6755399441055744) _).trans ?_
      linarith only [r5, d4, t5, b3, y0, c200]
    have b5 := abs_sub_abs_le_abs_sub (val q5) (val q3)
    have t6 : |2 * val q5| = 2 * |val q5| := by rw [abs_mul, abs_two]
    have g6 : Fin64 (d64 0x4000000000000000 * q5) := mul_fin f2 g5 (bg (by rw [e2, t6]; linarith only [b5, d5, b3, y128, big, y0]))
    have r6 := rn_err (2 * val q5)
    have v6 := mul_val g6
    rw [e2] at v6
    rw [← v6, t6] at r6
    set q6 := d64 0x4000000000000000 * q5
    have d6 : |val q6 - (y - P)| ≤ 1 / 2 ^ 44 * |y| + 8 := by
      have h1 : |2 * val q5 - 2 * val q3| = 2 * |val q5 - val q3| := by rw [← mul_sub, abs_mul, abs_two]
      have h2 : |2 * val q3 - (y - P)| = 2 * |val q3 - (y - P) / 2| := by
        rw [show 2 * val q3 - (y - P) = 2 * (val q3 - (y - P) / 2) by ring, abs_mul, abs_two]
      refine (abs_sub_le _ (2 * val q5) _).trans ((add_le_add_right (abs_sub_le _ (2 * val q3) _) _).trans ?_)
      linarith only [r6, h1, h2, d5, s3, b5, b3, y0, c200]
    have e7 : val q6 + val p - y = val q6 - (y - P) := by rw [hp]; ring
    have t7 := abs_sub_abs_le_abs_sub (val q6 + val p) y
    rw [e7] at t7
    have g7 : Fin64 (q6 + p) := add_fin g6 fp (bg (by linarith only [t7, d6, y128, big, y0]))
    refine ⟨g7, ?_⟩
    have r7 := rn_err (val q6 + val p)
    rw [← add_val g7] at r7
    have z1 := abs_sub_le (val (q6 + p)) (val q6 + val p) n
    have z2 := abs_sub_le (val q6 + val p) y n
    rw [e7] at z2
    norm_num at hs
    norm_num at r7 t7 d6 c200 z1 z2 hn yn ⊢
    linarith only [r7, t7, d6, c200, z1, z2, hn, yn, hs]

end Mathri.Special.Ellint1.F32
