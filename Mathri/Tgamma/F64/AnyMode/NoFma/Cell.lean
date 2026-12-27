/-
The cell of the quick kernel of the binary64 `tgamma` (`Mathri.Lgamma.qCell`) without FMA in any
rounding mode (`qCellM_spec`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Tail

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Lgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-- **A cell at `z`** in the mode `m`. -/
theorem qCellM_spec (m : Mode) {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℕ} {z : Binary64}
    {A0 A1 B4 B5 B6 B7 B8 B9 B10 B11 B12 : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1 / 64)
    (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val z|)
    (f0 : Fin64 (fw w0)) (f1 : Fin64 (fw w1)) (f2 : Fin64 (fw w2)) (f3 : Fin64 (fw w3))
    (f4 : Fin64 (fw w4) ∧ |val (fw w4)| ≤ B4) (f5 : Fin64 (fw w5) ∧ |val (fw w5)| ≤ B5)
    (f6 : Fin64 (fw w6) ∧ |val (fw w6)| ≤ B6) (f7 : Fin64 (fw w7) ∧ |val (fw w7)| ≤ B7)
    (f8 : Fin64 (fw w8) ∧ |val (fw w8)| ≤ B8) (f9 : Fin64 (fw w9) ∧ |val (fw w9)| ≤ B9)
    (f10 : Fin64 (fw w10) ∧ |val (fw w10)| ≤ B10) (f11 : Fin64 (fw w11) ∧ |val (fw w11)| ≤ B11)
    (f12 : Fin64 (fw w12) ∧ |val (fw w12)| ≤ B12)
    (hS : B4 + B5 + B6 + B7 + B8 + B9 + B10 + B11 + B12 ≤ 2 ^ 20)
    (hhi : cellS 0 0 0 0 B8 B9 B10 B11 B12 ≤ cellS B4 B5 B6 B7 B8 B9 B10 B11 B12 / 1000)
    (h0 : |val (fw w0)| ≤ A0) (h1 : |val (fw w1)| ≤ (A0 + A1) / 2 ^ 40) (h2 : |val (fw w2)| ≤ A1)
    (h3 : |val (fw w3)| ≤ A1 / 2 ^ 52) (a0 : A0 ≤ 2 ^ 20) (a1 : A1 ≤ 2 ^ 20)
    (c0l : 1 / 4 ≤ |val (fw w0)|) (c0h : A1 / 63 ≤ |val (fw w0)|)
    (c2z : val (fw w2) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val (fw w2)|) :
    let c := qCellM m [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] z
    let S := cellS B4 B5 B6 B7 B8 B9 B10 B11 B12
    Fin64 c.1 ∧ Fin64 c.2 ∧
      |val c.1 + val c.2 - qPv [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] (val z)| ≤
        1 / 2 ^ 12 * (23 * S) / 2 ^ 53 + (A0 + A1) / 2 ^ 89 + 1 / 2 ^ 600 ∧
      |val c.2| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 12 * S + (A0 + A1) / 2 ^ 38 + 1 / 2 ^ 270 ∧
      |val c.1 - val (fw w0)| ≤ A1 / 63 + A0 / 2 ^ 50 + 1 / 2 ^ 270 := by
  intro c S
  have b4 : 0 ≤ B4 := (abs_nonneg _).trans f4.2
  have b5 : 0 ≤ B5 := (abs_nonneg _).trans f5.2
  have b6 : 0 ≤ B6 := (abs_nonneg _).trans f6.2
  have b7 : 0 ≤ B7 := (abs_nonneg _).trans f7.2
  have b8 : 0 ≤ B8 := (abs_nonneg _).trans f8.2
  have b9 : 0 ≤ B9 := (abs_nonneg _).trans f9.2
  have b10 : 0 ≤ B10 := (abs_nonneg _).trans f10.2
  have b11 : 0 ≤ B11 := (abs_nonneg _).trans f11.2
  have b12 : 0 ≤ B12 := (abs_nonneg _).trans f12.2
  have S0 : 0 ≤ S := by
    change 0 ≤ cellS B4 B5 B6 B7 B8 B9 B10 B11 B12
    unfold cellS; positivity
  have Sle : S ≤ 2 ^ 20 := by
    change cellS B4 B5 B6 B7 B8 B9 B10 B11 B12 ≤ _
    refine le_trans ?_ hS
    unfold cellS
    have d : ∀ (b : ℝ) (k : ℕ), 0 ≤ b → b / 64 ^ k ≤ b := fun b k hb =>
      div_le_self hb (one_le_pow₀ (by norm_num))
    have h5 := d B5 1 b5
    rw [pow_one] at h5
    linarith only [h5, d B6 2 b6, d B7 3 b7, d B8 4 b8, d B9 5 b9, d B10 6 b10, d B11 7 b11,
      d B12 8 b12]
  have A00 : 0 ≤ A0 := (abs_nonneg _).trans h0
  have A10 : 0 ≤ A1 := (abs_nonneg _).trans h2
  have A0l : 1 / 4 ≤ A0 := c0l.trans h0
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have big' : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fq, eqt, kq⟩ := tail m fz hz f4 f5 f6 f7 f8 f9 f10 f11 f12 hS
  set z2 := ExecFloat.Binary.mul z z m with hz2
  set z4 := ExecFloat.Binary.mul z2 z2 m with hz4
  set q := maM m false
    (maM m false (fw w12) z4 (maM m false (maM m false (fw w11) z (fw w10)) z2
      (maM m false (fw w9) z (fw w8)))) z4
    (maM m false (maM m false (fw w7) z (fw w6)) z2 (maM m false (fw w5) z (fw w4))) with hqd
  set Q := val (fw w4) + val z * (val (fw w5) + val z * (val (fw w6) + val z * (val (fw w7) +
    val z * (val (fw w8) + val z * (val (fw w9) + val z * (val (fw w10) + val z * (val (fw w11) +
    val z * val (fw w12)))))))) with hQd
  change |val q - Q| ≤ (13 / 2 * S + 6 * cellS 0 0 0 0 B8 B9 B10 B11 B12) / 2 ^ 52 +
    1 / 2 ^ 700 at eqt
  change |Q| ≤ S at kq
  change cellS 0 0 0 0 B8 B9 B10 B11 B12 ≤ S / 1000 at hhi
  have eq0 : |val q - Q| ≤ 651 / 100 / 2 ^ 52 * S + 1 / 2 ^ 700 := by
    refine eqt.trans (add_le_add ?_ le_rfl)
    have h : 13 / 2 * S + 6 * cellS 0 0 0 0 B8 B9 B10 B11 B12 ≤ 651 / 100 * S := by
      linarith only [hhi, S0]
    exact (div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 52 by positivity)).trans
      (le_of_eq (by ring))
  have zero : ∀ x : ℝ, |x - x| ≤ 0 := fun x => by rw [sub_self, abs_zero]
  have eq1 : 651 / 100 / 2 ^ 52 * S + 1 / 2 ^ 700 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left Sle (show (0 : ℝ) ≤ 651 / 100 / 2 ^ 52 by positivity)
    exact (add_le_add h le_rfl).trans (by norm_num)
  -- `a = z·q + c₃`
  have c3b : |val (fw w3)| ≤ A1 / 2 ^ 52 := h3
  have c3u : A1 / 2 ^ 52 ≤ 2 ^ 29 := (div_le_self A10 (by norm_num)).trans (a1.trans (by norm_num))
  obtain ⟨fa, ea, ka⟩ := node m (A := val z) (W := Q) (B := val (fw w3)) (Ma := 1 / 64) (ea := 0)
    (eb := 0) fz fq f3 hz kq c3b (zero _) eq0 (zero _) (by norm_num) eq1 (by norm_num) (by norm_num)
    (Sle.trans (by norm_num)) c3u
  set a := maM m false z q (fw w3) with had
  set aI := val z * Q + val (fw w3) with haI
  have ea1 : |val a - aI| ≤ 1 / 64 * (9 / 2 ^ 52 * S) + (A1 / 2 ^ 52) / 2 ^ 52 + 1 / 2 ^ 650 := by
    refine ea.trans ?_
    have n : (1 + 3 / 2 ^ 52) * (1 / 64 * (1 / 2 ^ 700)) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 650 := by norm_num
    have m1 := mul_nonneg S0 (show (0 : ℝ) ≤ 9 / 2 ^ 52 / 64 - (1 + 3 / 2 ^ 52) * (651 / 100 / 2 ^ 52) / 64 -
      2001 / 1000 / 64 / 2 ^ 52 by norm_num)
    linarith only [n, m1]
  -- `p`, and the Fast2Sum
  have zc : |val z * val (fw w2)| ≤ A1 / 64 := by
    rw [abs_mul]; exact (mul_le_mul hz h2 (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  have zc1 : |val z * val (fw w2)| ≤ 2 ^ 20 := by linarith only [zc, a1, A10]
  have h484 : ∀ x : ℝ, x ≤ 2 ^ 20 → x ≤ 2 ^ (500 : ℤ) := fun x h => h.trans (by
    rw [show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fp, fpe, vpe⟩ := dkPM_spec m fz f2 hz0 (h484 _ (hz.trans (by norm_num))) c2z
    (h484 _ (h2.trans a1))
  obtain ⟨-, ep⟩ := mulM_err m fz f2 (zc1.trans (le_trans (by norm_num) big'))
  rw [u0] at ep
  set p := ExecFloat.Binary.mul z (fw w2) m with hpd
  set pe := dkPM m z (fw w2) p with hped
  have hp : |val p| ≤ (1 + 1 / 2 ^ 52) * (A1 / 64) + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub ep
    have h := mul_le_mul_of_nonneg_left zc (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by positivity)
    linarith only [this, zc, e0, h]
  have pc : |val p| ≤ |val (fw w0)| := by
    have m1 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 63 - (1 + 1 / 2 ^ 52) / 64 by norm_num)
    rcases le_total 1 A1 with h | h
    · have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 63 - (1 + 1 / 2 ^ 52) / 64 := by norm_num
      have m2 := mul_le_mul_of_nonneg_left h
        (show (0 : ℝ) ≤ 1 / 63 - (1 + 1 / 2 ^ 52) / 64 by norm_num)
      linarith only [hp, c0h, m2, n]
    · have m2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 52) / 64 by positivity)
      have n : (1 + 1 / 2 ^ 52) / 64 + 1 / 2 ^ 1000 ≤ (1 : ℝ) / 4 := by norm_num
      linarith only [hp, c0l, m2, n]
  obtain ⟨g1, g2, gs, gt, gv⟩ := f2sM_spec m f0 fp (h0.trans (a0.trans (by norm_num))) pc
    (le_trans (by norm_num) c0l)
  set s := f2sM m (fw w0) p with hsd
  have hsum : |val (fw w0) + val p| ≤ A0 + A1 / 63 + 1 / 2 ^ 1000 := by
    have m1 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 63 - (1 + 1 / 2 ^ 52) / 64 by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [h0, hp, m1])
  have S1 : |val s.2 + val pe| ≤ (A0 + A1) / 2 ^ 50 + 1 / 2 ^ 900 := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |val pe| ≤ 1 / 2 ^ 52 * (A1 / 64) + 1 / 2 ^ 1000 := by
      rw [vpe, abs_sub_comm]
      exact ep.trans (add_le_add (mul_le_mul_of_nonneg_left zc (by positivity)) e0)
    have h2' := gt.trans (add_le_add (mul_le_mul_of_nonneg_left hsum
      (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)) le_rfl)
    have n : (1 : ℝ) / 2 ^ 998 + 1 / 2 ^ 1000 + 1 / 2 ^ 51 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 900 := by norm_num
    have m1 := mul_nonneg A00 (show (0 : ℝ) ≤ 1 / 2 ^ 50 - 1 / 2 ^ 51 by norm_num)
    have m2 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 2 ^ 50 - 1 / 2 ^ 51 / 63 - 1 / 2 ^ 52 / 64 by
      norm_num)
    linarith only [h1, h2', n, m1, m2]
  have AA : (A0 + A1) / 2 ^ 50 ≤ 1 := by
    have : A0 + A1 ≤ 2 ^ 50 := by
      have n : (2 : ℝ) ^ 20 + 2 ^ 20 ≤ 2 ^ 50 := by norm_num
      linarith only [n, a0, a1]
    exact (div_le_one (by positivity)).2 this
  obtain ⟨fw1, ew1⟩ := addM_err m g2 fpe (S1.trans (le_trans
    (show (A0 + A1) / 2 ^ 50 + 1 / 2 ^ 900 ≤ 2 ^ 64 by
      have n : (1 : ℝ) + 1 / 2 ^ 900 ≤ 2 ^ 64 := by norm_num
      linarith only [AA, n]) big'))
  rw [u0] at ew1
  set w1' := ExecFloat.Binary.add s.2 pe m with hw1
  have hw1b : |val w1'| ≤ (A0 + A1) / 2 ^ 49 + 1 / 2 ^ 899 := by
    have h := abs_le_of_sub ew1
    have h' := mul_le_mul_of_nonneg_left S1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have m1 := mul_nonneg (add_nonneg A00 A10)
      (show (0 : ℝ) ≤ 1 / 2 ^ 49 - 1 / 2 ^ 50 - 1 / 2 ^ 102 by norm_num)
    have n : (1 : ℝ) / 2 ^ 900 + 1 / 2 ^ 52 * (1 / 2 ^ 900) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 899 := by norm_num
    linarith only [h, h', S1, m1, n, e0]
  have hl2 : |val w1' + val (fw w1)| ≤ (A0 + A1) / 2 ^ 39 * (1 - 1 / 2 ^ 30) := by
    refine (abs_add_le _ _).trans ?_
    have m1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 4 ≤ A0 + A1 by linarith only [A0l, A10])
      (show (0 : ℝ) ≤ 1 / 2 ^ 39 * (1 - 1 / 2 ^ 30) - 1 / 2 ^ 40 - 1 / 2 ^ 49 by norm_num)
    have n : (1 : ℝ) / 2 ^ 899 ≤ (1 / 2 ^ 39 * (1 - 1 / 2 ^ 30) - 1 / 2 ^ 40 - 1 / 2 ^ 49) * (1 / 4) := by
      norm_num
    linarith only [hw1b, h1, m1, n]
  have AA2 : (A0 + A1) / 2 ^ 39 ≤ 1 := by
    have : A0 + A1 ≤ 2 ^ 39 := by
      have n : (2 : ℝ) ^ 20 + 2 ^ 20 ≤ 2 ^ 39 := by norm_num
      linarith only [n, a0, a1]
    exact (div_le_one (by positivity)).2 this
  have AA3 : 0 ≤ (A0 + A1) / 2 ^ 39 := div_nonneg (add_nonneg A00 A10) (by positivity)
  have hl2' : |val w1' + val (fw w1)| ≤ (A0 + A1) / 2 ^ 39 := by
    have := mul_nonneg AA3 (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)
    linarith only [hl2, this]
  obtain ⟨fw2, ew2⟩ := addM_err m fw1 f1 (hl2'.trans (AA2.trans (le_trans (by norm_num) big')))
  rw [u0] at ew2
  set w2' := ExecFloat.Binary.add w1' (fw w1) m with hw2
  have hw2b : |val w2'| ≤ (A0 + A1) / 2 ^ 39 := by
    have h := abs_le_of_sub ew2
    have h' := mul_le_mul_of_nonneg_left hl2' (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have m1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 4 ≤ A0 + A1 by linarith only [A0l, A10])
      (show (0 : ℝ) ≤ 1 / 2 ^ 39 * (1 / 2 ^ 30 - 1 / 2 ^ 52) by norm_num)
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 39 * (1 / 2 ^ 30 - 1 / 2 ^ 52) * (1 / 4) := by norm_num
    linarith only [h, h', hl2, m1, n, e0]
  -- `l`
  have aIb : |aI| ≤ 1 / 64 * S + A1 / 2 ^ 52 := ka
  have aIu : 1 / 64 * S + A1 / 2 ^ 52 ≤ 2 ^ 29 := by
    have h := mul_le_mul_of_nonneg_left Sle (show (0 : ℝ) ≤ 1 / 64 by positivity)
    have h2' := div_le_div_of_nonneg_right a1 (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    exact (add_le_add h h2').trans (by norm_num)
  have ea1u : 1 / 64 * (9 / 2 ^ 52 * S) + (A1 / 2 ^ 52) / 2 ^ 52 + 1 / 2 ^ 650 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left Sle (show (0 : ℝ) ≤ 1 / 64 * (9 / 2 ^ 52) by positivity)
    have h2' := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right a1 (show (0 : ℝ) ≤ 2 ^ 52 by positivity))
      (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    have n : 1 / 64 * (9 / 2 ^ 52) * 2 ^ 20 + (2 ^ 20 / 2 ^ 52) / 2 ^ 52 + 1 / 2 ^ 650 ≤ (1 : ℝ) := by
      norm_num
    linarith only [h, h2', n]
  obtain ⟨fl, el, kl⟩ := node m (A := val z) (W := aI) (B := val w2') (Ma := 1 / 64) (ea := 0)
    (eb := 0) (Mb := (A0 + A1) / 2 ^ 39) fz fa fw2 hz aIb hw2b (zero _) ea1 (zero _) (by norm_num)
    ea1u (by norm_num) (by norm_num) aIu (AA2.trans (by norm_num))
  set l := maM m false z a w2' with hld
  have rc : c = (s.1, l) := by
    change qCellM m [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] z = _
    unfold qCellM
    simp only [List.getD_cons_zero, List.getD_cons_succ, ← hz2, ← hz4, ← hqd, ← had, ← hpd, ← hsd,
      ← hped, ← hw1, ← hw2, ← hld]
  have r1 : c.1 = s.1 := by rw [rc]
  have r2 : c.2 = l := by rw [rc]
  rw [r1, r2]
  have el1 : |val l - (val z * aI + val w2')| ≤
      1 / 2 ^ 12 * (221 / 10 * S) / 2 ^ 53 + (A0 + A1) / 2 ^ 90 + 1 / 2 ^ 640 := by
    refine el.trans ?_
    have n : (1 + 3 / 2 ^ 52) * (1 / 64 * (1 / 2 ^ 650)) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 640 := by norm_num
    have m1 := mul_nonneg S0 (show (0 : ℝ) ≤ 1 / 2 ^ 12 * (221 / 10) / 2 ^ 53 -
      (1 + 3 / 2 ^ 52) * (1 / 64 * (1 / 64 * (9 / 2 ^ 52))) - 2001 / 1000 / 4096 / 2 ^ 52 by norm_num)
    have m2 := mul_nonneg A00 (show (0 : ℝ) ≤ 1 / 2 ^ 90 - 1 / 2 ^ 39 / 2 ^ 52 by norm_num)
    have m3 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 2 ^ 90 - 1 / 2 ^ 39 / 2 ^ 52 -
      (1 + 3 / 2 ^ 52) * (1 / 64 * (1 / 2 ^ 52 / 2 ^ 52)) - 2001 / 1000 / 64 / 2 ^ 52 / 2 ^ 52 by
      norm_num)
    linarith only [n, m1, m2, m3]
  refine ⟨g1, fl, ?_, ?_, ?_⟩
  · have eP : qPv [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] (val z) =
        (val (fw w0) + val (fw w1)) + val z * ((val (fw w2) + val (fw w3)) + val z * Q) := by
      unfold qPv
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
        List.map_cons, List.map_nil, rv, hQd, mul_zero, add_zero]
    have e : val s.1 + val l - qPv [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] (val z) =
        (val l - (val z * aI + val w2')) + (val w2' - (val w1' + val (fw w1))) +
          (val w1' - (val s.2 + val pe)) + (val s.1 + val s.2 - (val (fw w0) + val p)) := by
      rw [eP, vpe, haI]; ring
    rw [e]
    have t1 := abs_add_le ((val l - (val z * aI + val w2')) + (val w2' - (val w1' + val (fw w1))) +
          (val w1' - (val s.2 + val pe))) (val s.1 + val s.2 - (val (fw w0) + val p))
    have t2 := abs_add_le ((val l - (val z * aI + val w2')) + (val w2' - (val w1' + val (fw w1))))
          (val w1' - (val s.2 + val pe))
    have t3 := abs_add_le (val l - (val z * aI + val w2')) (val w2' - (val w1' + val (fw w1)))
    have u1 := ew2.trans (add_le_add (mul_le_mul_of_nonneg_left hl2'
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) e0)
    have u2 := ew1.trans (add_le_add (mul_le_mul_of_nonneg_left S1
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) e0)
    have u3 := gv.trans (add_le_add (mul_le_mul_of_nonneg_left hsum
      (show (0 : ℝ) ≤ 1 / 2 ^ 103 by positivity)) le_rfl)
    have m1 := mul_nonneg S0 (show (0 : ℝ) ≤ 1 / 2 ^ 12 * 23 / 2 ^ 53 - 1 / 2 ^ 12 * (221 / 10) / 2 ^ 53 by
      norm_num)
    have m2 := mul_nonneg A00 (show (0 : ℝ) ≤ 1 / 2 ^ 89 - 1 / 2 ^ 90 - 1 / 2 ^ 39 / 2 ^ 52 -
      1 / 2 ^ 50 / 2 ^ 52 - 1 / 2 ^ 103 by norm_num)
    have m3 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 2 ^ 89 - 1 / 2 ^ 90 - 1 / 2 ^ 39 / 2 ^ 52 -
      1 / 2 ^ 50 / 2 ^ 52 - 1 / 2 ^ 103 / 63 by norm_num)
    have n : (1 : ℝ) / 2 ^ 640 + 1 / 2 ^ 52 * (1 / 2 ^ 900) + 1 / 2 ^ 1000 + 1 / 2 ^ 1000 + 1 / 2 ^ 999 +
        1 / 2 ^ 103 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 600 := by norm_num
    linarith only [t1, t2, t3, el1, u1, u2, u3, m1, m2, m3, n]
  · have h := abs_le_of_sub el1
    have k := kl
    have h2' : |val z * aI| ≤ 1 / 64 * (1 / 64 * S + A1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul hz aIb (abs_nonneg _) (by norm_num)
    have t := abs_add_le (val z * aI) (val w2')
    have m1 := mul_nonneg S0 (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 20) / 2 ^ 12 - 1 / 4096 -
      1 / 2 ^ 12 * (221 / 10) / 2 ^ 53 by norm_num)
    have m2 := mul_nonneg A00 (show (0 : ℝ) ≤ 1 / 2 ^ 38 - 1 / 2 ^ 39 - 1 / 2 ^ 90 by norm_num)
    have m3 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 2 ^ 38 - 1 / 2 ^ 39 - 1 / 2 ^ 90 -
      1 / 64 / 2 ^ 52 by norm_num)
    have n : (1 : ℝ) / 2 ^ 640 ≤ 1 / 2 ^ 270 := by norm_num
    linarith only [h, t, h2', hw2b, m1, m2, m3, n]
  · have e : val s.1 - val (fw w0) = (val s.1 - (val (fw w0) + val p)) + val p := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := gs.trans (add_le_add (mul_le_mul_of_nonneg_left hsum
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) le_rfl)
    have m1 := mul_nonneg A00 (show (0 : ℝ) ≤ 1 / 2 ^ 50 - 1 / 2 ^ 52 by norm_num)
    have m3 := mul_nonneg A10 (show (0 : ℝ) ≤ 1 / 63 - 1 / 2 ^ 52 / 63 - (1 + 1 / 2 ^ 52) / 64 by
      norm_num)
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 + 1 / 2 ^ 52 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 270 := by norm_num
    linarith only [h1, hp, m1, m3, n]

end Mathri.Tgamma.F64.AnyMode.NoFma
