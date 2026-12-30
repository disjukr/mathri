/-
The front factor in the kernel: from `a`, `B`, the pairs of `y`, of `x = 1 - y` and of `log2(l·y)` to `x^a·y^B·Γ(A+B)/(Γ(A)·Γ(1+B))` (`frK_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerS
public import Mathri.Special.BetaincReg.F64.Front
public import Mathri.Special.BetaincReg.F64.SerJ
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a·|log2(1 - Y)|` is moderate where `a·Y` is. -/
theorem aX_le {a Y : ℝ} (a0 : 0 ≤ a) (Y0 : 0 < Y) (Y1 : Y < 1) (aY : a * Y ≤ 1501) (l : |Real.logb 2 (1 - Y)| ≤ 1200) : |Real.logb 2 (1 - Y)| * a ≤ 2 ^ 22 := by
  by_cases h : Y ≤ 1 / 2
  · have x0 : 0 < 1 - Y := by linarith only [Y1]
    have l0 := Mathri.Real.log2_pos
    have l2 : 69 / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have n : Real.logb 2 (1 - Y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [Real.log_le_sub_one_of_pos x0, Y0]) l0.le
    have i : (1 - Y)⁻¹ ≤ 1 + 2 * Y := by
      rw [inv_eq_one_div, div_le_iff₀ x0]
      have := mul_nonneg Y0.le (by linarith only [h] : 0 ≤ 1 - 2 * Y)
      linarith only [this]
    have u : |Real.logb 2 (1 - Y)| ≤ 3 * Y := by
      rw [abs_of_nonpos n, Real.logb, ← neg_div, div_le_iff₀ l0]
      have := mul_le_mul_of_nonneg_left l2 Y0.le
      linarith only [this, i, Real.one_sub_inv_le_log_of_pos x0, Y0]
    have := mul_le_mul_of_nonneg_right u a0
    linarith only [this, aY]
  · have : a ≤ 3002 := by linarith only [mul_le_mul_of_nonneg_left (not_le.1 h).le a0, aY]
    have := mul_le_mul l this a0 (by norm_num)
    linarith only [this]

/-- The exponent of the front factor. -/
noncomputable def frX (c : ℕ) (a B l x : ℝ) : ℝ := Real.logb 2 x * a + l * B - kcV c * (B - c - 1 / 2)

/-- **The exponent.** `S` is `log2(l·y)`. -/
theorem frK_exp (b xt : Bool) {c : ℕ} {C a B : Binary64} {y x lS : Pair} {k j Y S : ℝ} (hc : c < 8) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B)
    (B0 : 0 < val B) (cB : c ≤ val B) (Bc : val B < c + 1) (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 2 ^ 834)
    (hy : Dw k y Y) (ny : Nm y) (hx : Dw j x ((1 - Y) * s300 xt)) (nx : Nm x) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 8) (hj : j ≤ 2 ^ 4)
    (Y0 : 1 / 2 ^ 885 ≤ Y) (Y1 : Y < 1) (rX : Rg ((1 - Y) * s300 xt)) (aY : val a * Y ≤ 1501) (ht : xt = true → 1 - Y ≤ 1 / 2)
    (hS : Da (1 / 2 ^ 70) lS S) (hS2 : |S| ≤ 1200) (S2 : S ≤ 100) :
    Da (1 / 2 ^ 58) (frE b c C a B (lxP b xt y x) lS) (frX c (val a) (val B) S (1 - Y)) ∧ frX c (val a) (val B) S (1 - Y) ≤ 1000 := by
  have x0 : 0 < 1 - Y := by linarith only [Y1]
  have y0 : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have n : Real.logb 2 (1 - Y) ≤ 0 := Real.logb_nonpos (by norm_num) x0.le (by linarith only [y0])
  have l := (lg300_spec b xt hx nx x0 rX (hj.trans (by norm_num))).2
  have aX := aX_le a0.le y0 Y1 aY l
  have ht' : xt = true → 1 ≤ |Real.logb 2 (1 - Y)| := fun t => by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) x0 (ht t)
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
    rw [abs_of_nonpos n]; linarith only [this]
  obtain ⟨e, h1, h2, h3, h4⟩ := lxP_spec b xt hy ny hx nx k0 hk hj Y0 Y1 rX a0.le aY aX ht'
  refine ⟨frE_spec b hc fC hC fB B0 cB Bc fa a0 a1 h1 h4 (l.trans (by norm_num)) h2 aX h3 hS (hS2.trans (by norm_num)), ?_⟩
  obtain ⟨-, k1, k2, k3⟩ := kc_ok hc
  have c7 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hc
  have B8 : val B ≤ 8 := by linarith only [Bc, c7]
  have t1 : S * val B ≤ 100 * 8 := (mul_le_mul_of_nonneg_right S2 B0.le).trans (mul_le_mul_of_nonneg_left B8 (by norm_num))
  have t2 := mul_nonpos_of_nonpos_of_nonneg n a0.le
  have t3 : -(kcV c * (val B - c - 1 / 2)) ≤ 3 * 1 := by
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left (by linarith only [cB] : -(val B - c - 1 / 2) ≤ 1) k1).trans ?_
    linarith only [k2]
  unfold frX
  linarith only [t1, t2, t3]

/-- **The front factor**, `Y` in the exponent and `Z` under `log2(l·Z)`: the two may differ by a scaling. -/
theorem frK_spec (b : Bool) {A Y Z a : ℝ} {c : ℕ} {C B n nl : Binary64} {E : Pair} (hc : c < 8) (hA : 8 ≤ A) (fC : Fin64 C) (hC : val C = c) (fB : Fin64 B)
    (B0 : 0 < val B) (cB : c ≤ val B) (Bc : val B < c + 1) (Y1 : Y < 1) (Z0 : 0 < Z) (fn : Fin64 n) (fl : Fin64 nl)
    (hl : |val nl| ≤ 5 / 4 / 2 ^ 53 * (1 / (A + (val B - 1) / 2) ^ 2) + 1 / 2 ^ 500)
    (hn : |val n + val nl - 1 / (A + (val B - 1) / 2) ^ 2| ≤ 1 / 2 ^ 70 * (1 / (A + (val B - 1) / 2) ^ 2) + 1 / 2 ^ 500)
    (hE : Da (1 / 2 ^ 58) E (frX c a (val B) (Real.logb 2 ((A + (val B - 1) / 2) * Z)) (1 - Y)))
      (h1 : frX c a (val B) (Real.logb 2 ((A + (val B - 1) / 2) * Z)) (1 - Y) ≤ 1000)
    (h0 : -1900 ≤ frX c a (val B) (Real.logb 2 ((A + (val B - 1) / 2) * Z)) (1 - Y)) :
    ∃ (K : ℤ) (G : ℝ), ((frD b c C B n nl E).2.2.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1001 ∧ 1 / 2 ^ 19 ≤ G ∧ G ≤ 2 ^ 5 ∧
      Da ((ggRho c + 40) / 1000 / 2 ^ 53 * G) ((frD b c C B n nl E).1, (frD b c C B n nl E).2.1) G ∧
      G * 2 ^ K = (1 - Y) ^ a * Z ^ val B * Real.Gamma (A + val B) / (Real.Gamma A * Real.Gamma (1 + val B)) := by
  obtain ⟨K, k1, k2, k3, g0, g1, d⟩ := frD_spec b hc hA fC hC fB B0 cB Bc fn fl hl hn hE h0 h1
  refine ⟨K, _, k1, ?_, ?_, g0, g1, d, ?_⟩
  · exact_mod_cast (by linarith only [k2, h0] : (-1902 : ℝ) ≤ K)
  · exact_mod_cast (by linarith only [k3, h1] : (K : ℝ) ≤ 1001)
  · rw [div_mul_cancel₀ _ (zpow_pos (by norm_num : (0 : ℝ) < 2) K).ne', frX]
    exact frT_eq c a hA B0 (by linarith only [Y1]) Z0

end Mathri.Special.BetaincReg.F64
