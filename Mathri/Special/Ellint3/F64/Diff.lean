/-
The difference of a double and a pair with a small second part (`pDf`, `pDf_ok`), with a relative error of `2^-95` however much cancels.
-/
module

public import Mathri.Special.F64.Wp
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `a - m`. -/
def pDf (a : Binary64) (m : Pair) : Pair :=
  let t := t2s a (-m.1)
  t2s t.1 (t.2 - m.2)

variable {a : Binary64} {m : Pair} {V : ℝ}

/-- The second part before the last sum, nearly exact. -/
private theorem df_low (fa : Fin64 a) (f1 : Fin64 m.1) (f2 : Fin64 m.2) (ha : |val a| ≤ 2 ^ 300) (m0 : 0 < val m.1) (m1 : val m.1 ≤ 1)
    (h2 : |val m.2| ≤ 1 / 2 ^ 53 * val m.1) (hV : V = val a - (val m.1 + val m.2)) (h0 : V = 0 ∨ 1 / 2 ^ 400 ≤ |V|) :
    Fin64 (t2s a (-m.1)).1 ∧ Fin64 ((t2s a (-m.1)).2 - m.2) ∧ |val (t2s a (-m.1)).1| ≤ 2 ^ 302 ∧ |val ((t2s a (-m.1)).2 - m.2)| ≤ 2 ^ 302 ∧
      |val (t2s a (-m.1)).1 + val ((t2s a (-m.1)).2 - m.2) - V| ≤ 1 / 2 ^ 96 * |V| := by
  have B1 : (2 : ℝ) ^ 300 * 2 ≤ 2 ^ 900 := by norm_num
  have B2 : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 1000 := by norm_num
  have B3 : (1 : ℝ) ≤ 2 ^ 300 := by norm_num
  have hn := val_neg f1
  have am := abs_of_pos m0
  obtain ⟨g1, g2, v1, v2⟩ := t2s_spec fa (neg_fin f1) (by linarith only [ha, B1, B3]) (by rw [hn, abs_neg, am]; linarith only [m1, B1, B3])
  rw [hn, ← sub_eq_add_neg] at v1 v2
  set s := val (t2s a (-m.1)).1 with hs
  set e := val (t2s a (-m.1)).2 with he
  have R := rerr (val a - val m.1)
  rw [← v1] at R
  have t : |val a - val m.1| ≤ 2 ^ 300 + 1 := (abs_sub (val a) (val m.1)).trans (add_le_add ha (am.le.trans m1))
  have e1 : |e| ≤ 1 / 2 ^ 53 * |val a - val m.1| + 1 / 2 ^ 1000 := by
    rw [show e = -(s - (val a - val m.1)) by linarith only [v2], abs_neg]; exact R
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have s1 : |s| ≤ 2 ^ 302 := by
    have := abs_add_le (s - (val a - val m.1)) (val a - val m.1)
    rw [sub_add_cancel] at this
    linarith only [this, R, t, B3, t1000]
  have b := abs_sub e (val m.2)
  have c : |e - val m.2| ≤ 2 ^ 301 := by linarith only [b, e1, t, h2, m1, B3, t1000]
  obtain ⟨g3, v3, e3⟩ := op_sub g2 f2 (c.trans (by norm_num))
  refine ⟨g1, g3, s1, ?_, ?_⟩
  · have := abs_add_le (val ((t2s a (-m.1)).2 - m.2) - (e - val m.2)) (e - val m.2)
    rw [sub_add_cancel] at this
    linarith only [this, e3, c, B3, t1000]
  by_cases st : val a ≤ 2 * val m.1 ∧ val m.1 ≤ 2 * val a
  · -- the first difference is exact, and all that follows
    have ex := (sub_sterb fa f1 st.1 st.2 (by linarith only [st.1, m1, (by norm_num : (2 : ℝ) ≤ 2 ^ 62)])).2
    rw [sub_val (sub_sterb fa f1 st.1 st.2 (by linarith only [st.1, m1, (by norm_num : (2 : ℝ) ≤ 2 ^ 62)])).1] at ex
    rw [ex] at v1
    have e0 : e = 0 := by linarith only [v1, v2]
    rw [← he, e0, zero_sub] at v3
    rw [roundAt_of_onGrid (onGrid_neg (onGrid_val f2))] at v3
    rw [v3, v1, hV, show val a - val m.1 + -val m.2 - (val a - (val m.1 + val m.2)) = 0 by ring, abs_zero]; positivity
  · have big : val m.1 ≤ 2 * |val a - val m.1| := by
      rw [not_and_or, not_le, not_le] at st
      rcases st with h | h
      · have := le_abs_self (val a - val m.1); linarith only [this, h, m0]
      · have := neg_le_abs (val a - val m.1); linarith only [this, h, m0]
    have V1 : |val a - val m.1| ≤ (1 + 1 / 2 ^ 50) * |V| := by
      have := abs_add_le V (val m.2)
      rw [show V + val m.2 = val a - val m.1 by rw [hV]; ring] at this
      linarith only [this, h2, big, abs_nonneg V]
    have V0 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 200 * |V| := by
      rcases h0 with h | h
      · exfalso; rw [h, abs_zero] at V1; linarith only [V1, big, m0]
      · linarith only [h, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 400))]
    rw [show s + val ((t2s a (-m.1)).2 - m.2) - V = val ((t2s a (-m.1)).2 - m.2) - (e - val m.2) by rw [hV]; linarith only [v2]]
    linarith only [e3, b, e1, h2, big, V1, V0, abs_nonneg V]

/-- **The difference.** -/
theorem pDf_ok (fa : Fin64 a) (f1 : Fin64 m.1) (f2 : Fin64 m.2) (ha : |val a| ≤ 2 ^ 300) (m0 : 0 < val m.1) (m1 : val m.1 ≤ 1)
    (h2 : |val m.2| ≤ 1 / 2 ^ 53 * val m.1) (hV : V = val a - (val m.1 + val m.2)) {n : ℕ} (hn : n ≤ 400) (h0 : V = 0 ∨ 1 / 2 ^ n ≤ |V|) (hi : |V| ≤ 2 ^ n) :
    Wp 16 2 n (pDf a m) V := by
  obtain ⟨g1, g2, s1, s2, E⟩ := df_low fa f1 f2 ha m0 m1 h2 hV (h0.imp_right fun h => (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)).trans h)
  have B : (2 : ℝ) ^ 302 ≤ 2 ^ 900 := by norm_num
  obtain ⟨f3, f4, v1, v2⟩ := t2s_spec g1 g2 (s1.trans B) (s2.trans B)
  have R := rerr (val (t2s a (-m.1)).1 + val ((t2s a (-m.1)).2 - m.2))
  rw [← v1] at R
  set W := val (t2s a (-m.1)).1 + val ((t2s a (-m.1)).2 - m.2) with hW
  have r : |W| ≤ (1 + 1 / 2 ^ 90) * |V| := by
    have := abs_add_le (W - V) V
    rw [sub_add_cancel] at this; linarith only [this, E, abs_nonneg V]
  refine ⟨f3, f4, h0, hi, ?_, ?_⟩
  · change |val (t2s (t2s a (-m.1)).1 ((t2s a (-m.1)).2 - m.2)).2| ≤ _
    rcases h0 with h | h
    · rw [h, abs_zero, mul_zero] at r ⊢
      have W0 : W = 0 := abs_eq_zero.1 (le_antisymm r (abs_nonneg _))
      rw [W0, roundAt_of_onGrid onGrid_zero] at v1
      rw [W0, v1, zero_add] at v2
      rw [v2, abs_zero]
    · have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * |V| := by
        have := (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ n) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)).trans h
        linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 400))]
      rw [show val (t2s (t2s a (-m.1)).1 ((t2s a (-m.1)).2 - m.2)).2 = -(val (t2s (t2s a (-m.1)).1 ((t2s a (-m.1)).2 - m.2)).1 - W) by linarith only [v2], abs_neg]
      linarith only [R, r, t, abs_nonneg V]
  · change |val (t2s (t2s a (-m.1)).1 ((t2s a (-m.1)).2 - m.2)).1 + val (t2s (t2s a (-m.1)).1 ((t2s a (-m.1)).2 - m.2)).2 - V| ≤ _
    rw [v2]; exact E.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg V))

end Mathri.Special.Ellint3.F64
