/-
Differences `h - (a + c)` of a double and a pair, `pAd2 (h, 0) (-a, -c)`: near `h`, `a` is on the grid of the difference and all is
exact (`diff_near`); away from it nothing cancels (`diff_far`).
-/
module

public import Mathri.Special.CompEllint3.F64.EndK
import Mathri.F64.TwoSum
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {h a c : Binary64} {n : ℕ}

theorem zero64 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- `0 + y` is `y`. -/
theorem zero_add64 {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 1000) : Fin64 (d64 0 + y) ∧ val (d64 0 + y) = val y := by
  obtain ⟨f0, v0⟩ := zero64
  obtain ⟨f, v, -⟩ := op_add f0 fy (by rw [v0, zero_add]; exact hy)
  exact ⟨f, by rw [v, v0, zero_add, roundAt_of_onGrid (onGrid_val fy)]⟩

theorem diff_near (fh : Fin64 h) (fa : Fin64 a) (fc : Fin64 c) {E : ℤ} (hE : (2 : ℝ) ^ E ≤ val a) (hc : |val c| ≤ 2 ^ (E - 53)) (h1 : val a < val h)
    (h2 : val h ≤ 2 * val a) (h8 : val h ≤ 8) (n1 : 1 / 2 ^ n ≤ val h - (val a + val c)) (hn3 : 4 ≤ n) (hn : n ≤ 800) :
    Wp 0 (9 / 8) n (pAd2 (h, d64 0) (-a, -c)) (val h - (val a + val c)) := by
  have pE : (0 : ℝ) < 2 ^ E := by positivity
  have p52 : (0 : ℝ) < 2 ^ (E - 52) := by positivity
  have a0 : 0 < val a := pE.trans_le hE
  have h0 : 0 < val h := a0.trans h1
  obtain ⟨i, hi⟩ := exists_int_of_le (onGrid_val fa) E (hE.trans (le_abs_self _))
  obtain ⟨j, hj⟩ := exists_int_of_le (onGrid_val fh) E ((hE.trans h1.le).trans (le_abs_self _))
  have ij : (1 : ℝ) ≤ j - i := by
    have : (i : ℝ) < j := by rw [hi, hj] at h1; exact lt_of_mul_lt_mul_right h1 p52.le
    have : i < j := by exact_mod_cast this
    exact_mod_cast (by omega : 1 ≤ j - i)
  have gap : 2 ^ (E - 52) ≤ val h - val a := by
    rw [hi, hj, ← sub_mul]; have := mul_le_mul_of_nonneg_right ij p52.le; linarith only [this]
  have e53 : (2 : ℝ) ^ (E - 53) = 2 ^ (E - 52) / 2 := by
    rw [show E - 53 = (E - 52) - 1 by ring, zpow_sub_one₀ (by norm_num)]; rfl
  have big : (8 : ℝ) ≤ 2 ^ 900 := by norm_num
  have va := val_neg fa
  have vc := val_neg fc
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fh (neg_fin fa) (by rw [abs_of_pos h0]; linarith only [h8, big]) (by rw [va, abs_neg, abs_of_pos a0]; linarith only [h8, h1, big])
  have ex : Model.roundAt fmt (val h + val (-a)) = val h - val a := by
    rw [va, ← sub_eq_add_neg]; exact sterbenz (onGrid_val fh) (onGrid_val fa) h2 (by linarith only [h1, h0])
  rw [ex] at v1
  have z2 : val (t2s h (-a)).2 = 0 := by rw [v1, va] at v2; linarith only [v2]
  have cb : |val c| ≤ 8 := by linarith only [hc, e53, gap, h8, a0, p52]
  have b8 : (8 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨g1, w1⟩ := zero_add64 (neg_fin fc) (by rw [vc, abs_neg]; exact cb.trans b8)
  rw [vc] at w1
  obtain ⟨g2, w2, -⟩ := op_add f2 g1 (by rw [z2, w1, zero_add, abs_neg]; exact cb.trans b8)
  have w2' : val ((t2s h (-a)).2 + (d64 0 + -c)) = -val c := by
    rw [w2, z2, w1, zero_add, ← vc, roundAt_of_onGrid (onGrid_val (neg_fin fc))]
  have s0 : 0 < val (t2s h (-a)).1 := by rw [v1]; linarith only [gap, p52]
  obtain ⟨r1, r2, e, t⟩ := wp_f2s f1 g2 (by rw [abs_of_pos s0, v1]; linarith only [h8, a0, big]) (by
    rw [w2', abs_neg, abs_of_pos s0, v1]; linarith only [hc, e53, gap, p52])
  have X0 : 0 < val h - (val a + val c) := lt_of_lt_of_le (by positivity) n1
  have aX := abs_of_pos X0
  have ee : val (t2s h (-a)).1 + val ((t2s h (-a)).2 + (d64 0 + -c)) = val h - (val a + val c) := by rw [v1, w2']; ring
  rw [ee] at e t
  refine ⟨r1, r2, .inr (by rw [aX]; exact n1), ?_, ?_, ?_⟩
  · rw [aX]
    have : (2 : ℝ) ^ 4 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn3
    have c' := abs_le.1 cb
    norm_num at this; linarith only [this, h8, a0, c'.1]
  · change |val (pF2 _ _).2| ≤ _
    refine t.trans ?_
    have w := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)).trans n1
    rw [aX] at t ⊢
    linarith only [w, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 800)), X0]
  · change |val (pF2 _ _).1 + val (pF2 _ _).2 - _| ≤ _
    rw [e]; simp

theorem diff_far (fh : Fin64 h) (fa : Fin64 a) (fc : Fin64 c) (h1 : val a ≤ val h / 2) (h2 : -val h ≤ val a) (hc : |val c| ≤ 1 / 2 ^ 50 * val h)
    (n1 : 1 / 2 ^ n ≤ val h / 4) (h8 : val h ≤ 8) (hn3 : 5 ≤ n) (hn : n ≤ 200) :
    Wp 1 (9 / 8) n (pAd2 (h, d64 0) (-a, -c)) (val h - (val a + val c)) := by
  have h0 : 0 < val h := by have : (0 : ℝ) < 1 / 2 ^ n := by positivity
                            linarith only [this, n1]
  have big : (8 : ℝ) ≤ 2 ^ 900 := by norm_num
  have b8 : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have va := val_neg fa
  have vc := val_neg fc
  have ab : |val a| ≤ val h := abs_le.2 ⟨h2, by linarith only [h1, h0]⟩
  have c' := abs_le.1 hc
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * val h := by
    have w := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)).trans n1
    linarith only [w, h0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 200))]
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fh (neg_fin fa) (by rw [abs_of_pos h0]; linarith only [h8, big]) (by rw [va, abs_neg]; linarith only [h8, ab, big])
  rw [va] at v1 v2
  have r := rerr (val h + -val a)
  rw [← v1] at r
  have m1 : |val h + -val a| ≤ 2 * val h := abs_le.2 ⟨by linarith only [h1, h0], by linarith only [h2]⟩
  have s2 : |val (t2s h (-a)).2| ≤ 3 / 2 ^ 53 * val h := by
    rw [show val (t2s h (-a)).2 = -(val (t2s h (-a)).1 - (val h + -val a)) by linarith only [v2], abs_neg]
    linarith only [r, m1, t0, h0]
  obtain ⟨g1, w1⟩ := zero_add64 (neg_fin fc) (by rw [vc, abs_neg]; linarith only [hc, h8, h0, b8])
  rw [vc] at w1
  have m2 : |val (t2s h (-a)).2 + val (d64 0 + -c)| ≤ 11 / 2 ^ 53 * val h := by
    rw [w1]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [s2, hc, h0]
  obtain ⟨g2, -, e2⟩ := op_add f2 g1 (m2.trans (by linarith only [h8, b8, h0]))
  have X4 : val h / 4 ≤ val h - (val a + val c) := by linarith only [h1, c'.2, h0]
  have X0 : 0 < val h - (val a + val c) := by linarith only [X4, h0]
  refine wp_wide f1 g2 X0 (n1.trans X4) ?_ (by omega) ?_ ?_ (by norm_num)
  · have : (2 : ℝ) ^ 5 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn3
    norm_num at this; linarith only [this, h8, h2, c'.1, h0]
  · have := abs_sub_abs_le_abs_sub (val ((t2s h (-a)).2 + (d64 0 + -c))) (val (t2s h (-a)).2 + val (d64 0 + -c))
    show |val ((t2s h (-a)).2 + (d64 0 + -c))| ≤ _
    linarith only [this, e2, m2, X4, h0, t0]
  · show |val (t2s h (-a)).1 + val ((t2s h (-a)).2 + (d64 0 + -c)) - _| ≤ _
    rw [show val (t2s h (-a)).1 + val ((t2s h (-a)).2 + (d64 0 + -c)) - (val h - (val a + val c)) =
      val ((t2s h (-a)).2 + (d64 0 + -c)) - (val (t2s h (-a)).2 + val (d64 0 + -c)) by rw [w1]; linarith only [v2]]
    linarith only [e2, m2, t0, X4, h0]

end Mathri.Special.CompEllint3.F64
