/-
The rounding errors of `ejK` and `eyK` on the six cells, checked by the kernel: `serJ_ok`, `serY_ok`.
-/
module

public import Mathri.Special.BesselN.F64.ExpArgs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpFit

open Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- The bounds of `10^5·g` and `10^5·w` on the cell `k`; the cell 3 also in two parts, 6 and 7. -/
def bxG (k : ℕ) : ℕ × ℕ := [(0, 3301), (3299, 5301), (5299, 7941), (3508, 8392), (4347, 8899), (5405, 10101), (3508, 8392), (3508, 8392)].getD k (0, 0)
def bxW (k : ℕ) : ℕ × ℕ := [(0, 100000), (0, 100000), (8000, 66300), (41700, 100000), (48800, 100000), (53500, 100000), (41700, 60000), (60000, 100000)].getD k (0, 0)

private def J (b : Bool) (k : ℕ) : Bool := serOK b false k (bxG k).1 (bxG k).2 (bxW k).1 (bxW k).2 28
private def Y (b : Bool) (k i e : ℕ) : Bool := serOK b true k (bxG i).1 (bxG i).2 (bxW i).1 (bxW i).2 e

private theorem jt0 : J true 0 = true := by decide +kernel
private theorem jt1 : J true 1 = true := by decide +kernel
private theorem jt2 : J true 2 = true := by decide +kernel
private theorem jt3 : J true 3 = true := by decide +kernel
private theorem jt4 : J true 4 = true := by decide +kernel
private theorem jt5 : J true 5 = true := by decide +kernel
private theorem jf0 : J false 0 = true := by decide +kernel
private theorem jf1 : J false 1 = true := by decide +kernel
private theorem jf2 : J false 2 = true := by decide +kernel
private theorem jf3 : J false 3 = true := by decide +kernel
private theorem jf4 : J false 4 = true := by decide +kernel
private theorem jf5 : J false 5 = true := by decide +kernel
private theorem yt0 : Y true 0 0 46 = true := by decide +kernel
private theorem yt1 : Y true 1 1 46 = true := by decide +kernel
private theorem yt2 : Y true 2 2 46 = true := by decide +kernel
private theorem yt3 : Y true 3 6 400 = true := by decide +kernel
private theorem yt4 : Y true 4 4 46 = true := by decide +kernel
private theorem yt5 : Y true 5 5 46 = true := by decide +kernel
private theorem yt6 : Y true 3 7 400 = true := by decide +kernel
private theorem yf0 : Y false 0 0 46 = true := by decide +kernel
private theorem yf1 : Y false 1 1 46 = true := by decide +kernel
private theorem yf2 : Y false 2 2 46 = true := by decide +kernel
private theorem yf3 : Y false 3 6 400 = true := by decide +kernel
private theorem yf4 : Y false 4 4 46 = true := by decide +kernel
private theorem yf5 : Y false 5 5 46 = true := by decide +kernel
private theorem yf6 : Y false 3 7 400 = true := by decide +kernel

private theorem J_ok : ∀ (b : Bool) (k : ℕ), k < 6 → J b k = true
  | true, 0, _ => jt0
  | true, 1, _ => jt1
  | true, 2, _ => jt2
  | true, 3, _ => jt3
  | true, 4, _ => jt4
  | true, 5, _ => jt5
  | false, 0, _ => jf0
  | false, 1, _ => jf1
  | false, 2, _ => jf2
  | false, 3, _ => jf3
  | false, 4, _ => jf4
  | false, 5, _ => jf5
  | _, _ + 6, h => absurd h (by omega)
private theorem Y_ok : ∀ (b : Bool) (k : ℕ), k < 6 → k ≠ 3 → Y b k k 46 = true
  | true, 0, _, _ => yt0
  | true, 1, _, _ => yt1
  | true, 2, _, _ => yt2
  | true, 3, _, h => absurd rfl h
  | true, 4, _, _ => yt4
  | true, 5, _, _ => yt5
  | false, 0, _, _ => yf0
  | false, 1, _, _ => yf1
  | false, 2, _, _ => yf2
  | false, 3, _, h => absurd rfl h
  | false, 4, _, _ => yf4
  | false, 5, _, _ => yf5
  | _, _ + 6, h, _ => absurd h (by omega)

/-- The box of the cell from its inequalities. -/
private theorem box {k : ℕ} (hk : k < 6) {w g : ℝ} (w0 : 0 < w) (w1 : w < 1) (g0 : 0 < g) (D : Dom (gLo k) (gHi k) (uLo k) (uHi k) w g) :
    ((bxG k).1 : ℝ) ≤ 10 ^ 5 * g ∧ 10 ^ 5 * g ≤ (bxG k).2 ∧ ((bxW k).1 : ℝ) ≤ 10 ^ 5 * w ∧ 10 ^ 5 * w ≤ (bxW k).2 := by
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := D
  have wg : w * g ≤ g := by linarith only [mul_le_mul_of_nonneg_right w1.le g0.le]
  -- `g` below `c` from `510 g² < 5w + 1` and `w·g < u`
  have up : ∀ c u : ℝ, 0 < c → 10 ^ 9 * (w * g) < u → 5 * (u / 10 ^ 9) + c ≤ 510 * c ^ 3 → g ≤ c := fun c u c0 h1 h2 => by
    by_contra h
    have h := not_le.1 h
    have a := mul_lt_mul_of_pos_right d5 g0
    have b := mul_pos (sub_pos.2 h) (by positivity : 0 < g ^ 2 + g * c + c ^ 2)
    have e := mul_pos (sub_pos.2 h) (by positivity : (0 : ℝ) < 510 * (g ^ 2 + g * c) )
    have t := pow_pos c0 2
    have m := mul_lt_mul_of_pos_right h (by linarith only [h2, mul_pos (sub_pos.2 h) c0, (by have := mul_pos w0 g0; linarith only [this, h1] : 0 < u), mul_pos c0 t, div_pos (by have := mul_pos w0 g0; linarith only [this, h1] : 0 < u) (by norm_num : (0 : ℝ) < 10 ^ 9), (by
      by_contra q
      have q := mul_le_mul_of_nonneg_left (not_lt.1 q) c0.le
      have := div_pos (by have := mul_pos w0 g0; linarith only [this, h1] : 0 < u) (by norm_num : (0 : ℝ) < 10 ^ 9)
      linarith only [q, h2, this] : 0 < 510 * c ^ 2 - 1)] : (0 : ℝ) < 510 * c ^ 2 - 1)
    have k := mul_pos (mul_pos g0 (sub_pos.2 h)) (add_pos g0 c0)
    linarith only [a, m, k, h1, h2]
  have lo : ∀ l c u : ℝ, 0 < c → g ≤ c → l * c ≤ u → u ≤ w * g → l ≤ w := fun l c u c0 h1 h2 h3 => by
    by_contra h
    have a := mul_le_mul_of_nonneg_left h1 w0.le
    have b := mul_lt_mul_of_pos_right (not_le.1 h) c0
    linarith only [a, b, h2, h3]
  interval_cases k <;> simp only [gLo, gHi, uLo, uHi, bxG, bxW, List.getD_cons_zero, List.getD_cons_succ] at * <;> push_cast at * <;> norm_num at d1 d3
  · exact ⟨by linarith only [g0], by linarith only [d2], by linarith only [w0], by linarith only [w1]⟩
  · exact ⟨by linarith only [d1], by linarith only [d2], by linarith only [w0], by linarith only [w1]⟩
  · have a := up (794 / 10000) _ (by norm_num) d4 (by norm_num)
    have b := mul_le_mul (show (52999999 : ℝ) / 10 ^ 9 ≤ g by linarith only [d1]) (show (52999999 : ℝ) / 10 ^ 9 ≤ g by linarith only [d1]) (by norm_num) g0.le
    have c := mul_le_mul_of_nonneg_left (show (52999999 : ℝ) / 10 ^ 9 ≤ g by linarith only [d1]) w0.le
    exact ⟨by linarith only [d1], by linarith only [a], by linarith only [b, d5], by linarith only [c, d4]⟩
  · have a := up (8391 / 100000) _ (by norm_num) d4 (by norm_num)
    have b := lo (417 / 1000) _ (35087718 / 10 ^ 9) (by norm_num) a (by norm_num) (by linarith only [d3])
    exact ⟨by linarith only [d3, wg], by linarith only [a], by linarith only [b], by linarith only [w1]⟩
  · have a := up (8898 / 100000) _ (by norm_num) d4 (by norm_num)
    have b := lo (488 / 1000) _ (43478259 / 10 ^ 9) (by norm_num) a (by norm_num) (by linarith only [d3])
    exact ⟨by linarith only [d3, wg], by linarith only [a], by linarith only [b], by linarith only [w1]⟩
  · have b := lo (535 / 1000) (101 / 1000) (54054053 / 10 ^ 9) (by norm_num) (by linarith only [d2]) (by norm_num) (by linarith only [d3])
    exact ⟨by linarith only [d3, wg], by linarith only [d2], by linarith only [b], by linarith only [w1]⟩

section
variable (b : Bool) {k : ℕ} (hk : k < 6) {w g : ℝ} (w0 : 0 < w) (w1 : w < 1) (g0 : 0 < g) (D : Dom (gLo k) (gHi k) (uLo k) (uHi k) w g) {gv wv : Binary64}
  (hg : Rl gv g (1005 / 100)) (hw : Rl wv w (502 / 100))
include hk w0 w1 g0 D hg hw

theorem serJ_ok : Fin64 (serV b false k gv wv) ∧ |1 + val (serV b false k gv wv) - (jT k).v w g| ≤ 28 / 100 / 2 ^ 53 := by
  obtain ⟨g1, g2, h1, h2⟩ := box hk w0 w1 g0 D
  have H := J_ok b k hk
  have t := ser_ok H hg hw g1 g2 h1 h2
  have e : (jT k).v w g = 1 + eP ejL (ejW k) ((g - vW (scW k 2)) * vW (scW k 3)) ((w - vW (scW k 0)) * vW (scW k 1)) := by rw [Tab.v, jT, tab, Mathri.Poly.forceZ_eq, Mathri.Poly.forceZ_eq]
  rw [e, add_sub_add_left_eq_sub]
  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true] at t
  exact ⟨t.1, t.2.trans (le_of_eq (by norm_num))⟩

theorem serY_ok : Fin64 (serV b true k gv wv) ∧ ∀ j m, |1 + val (serV b true k gv wv) - (yT k j m).v w g| ≤ (if k = 3 then 4 else 46 / 100) / 2 ^ 53 := by
  obtain ⟨g1, g2, h1, h2⟩ := box hk w0 w1 g0 D
  suffices t : Fin64 (serV b true k gv wv) ∧ |val (serV b true k gv wv) - eP eyL (eyW k) ((g - vW (scW k 2)) * vW (scW k 3)) ((w - vW (scW k 0)) * vW (scW k 1))| ≤ (if k = 3 then 4 else 46 / 100) / 2 ^ 53 by
    refine ⟨t.1, fun j m => ?_⟩
    rw [Tab.v, add_sub_add_left_eq_sub]
    simpa only [yT, tab, Mathri.Poly.forceZ_eq] using t.2
  by_cases c : k = 3
  · subst c
    rw [ite_eq_left rfl]
    rcases le_total w (3 / 5) with q | q
    · have H : Y b 3 6 400 = true := by cases b; exacts [yf3, yt3]
      have t := ser_ok H hg hw g1 g2 h1 (by show 10 ^ 5 * w ≤ ((60000 : ℕ) : ℝ); push_cast; linarith only [q])
      exact ⟨t.1, t.2.trans (le_of_eq (by norm_num))⟩
    · have H : Y b 3 7 400 = true := by cases b; exacts [yf6, yt6]
      have t := ser_ok H hg hw g1 g2 (by show ((60000 : ℕ) : ℝ) ≤ 10 ^ 5 * w; push_cast; linarith only [q]) h2
      exact ⟨t.1, t.2.trans (le_of_eq (by norm_num))⟩
  · rw [ite_eq_right c]
    have H := Y_ok b k hk c
    have t := ser_ok H hg hw g1 g2 h1 h2
    exact ⟨t.1, t.2.trans (le_of_eq (by norm_num))⟩

end

end Mathri.Special.BesselN.F64.ExpFit
