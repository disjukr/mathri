/-
The error of the quotient `Mathri.Tan.qtDD` over the reals: what each operation's error gives.
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Tan

/-- The reals of `qtDD`: what each operation's error gives. -/
theorem qt_real {S C N D ri q a b num t e1 e2 : ℝ} (hS : S ≠ 0) (hC : C ≠ 0)
    (hN : |N - S| ≤ 1 / 2 ^ 51 * |S|) (hD : |D - C| ≤ 1 / 2 ^ 51 * |C|)
    (he1 : |e1 - (S - N)| ≤ 1 / 2 ^ 101 * |S|) (he2 : |e2 - (C - D)| ≤ 1 / 2 ^ 101 * |C|)
    (hri : |ri * D - 1| ≤ 1 / 2 ^ 51)
    (hq : |q - N * ri| ≤ 1 / 2 ^ 51 * |N * ri|)
    (ha : |a - (N - q * D)| ≤ 1 / 2 ^ 51 * |N - q * D| + 1 / 2 ^ 150 * |S|)
    (hb : |b - (a + e1)| ≤ 1 / 2 ^ 51 * |a + e1| + 1 / 2 ^ 150 * |S|)
    (hn : |num - (-q * e2 + b)| ≤ 1 / 2 ^ 51 * |-q * e2 + b| + 1 / 2 ^ 101 * |S|)
    (ht : |t - num * ri| ≤ 1 / 2 ^ 51 * |num * ri| + 1 / 2 ^ 150 * |S / C|) :
    |q + t - S / C| ≤ 1 / 2 ^ 94 * |S / C| ∧ |t| ≤ 1 / 2 ^ 46 * |S / C| := by
  have hS0 : 0 < |S| := abs_pos.2 hS
  have hC0 : 0 < |C| := abs_pos.2 hC
  -- `ri·C`
  have hD1 : |D| ≤ (1 + 1 / 2 ^ 51) * |C| := by
    have := abs_sub_abs_le_abs_sub D C; linarith only [this, hD]
  have hD2 : (1 - 1 / 2 ^ 51) * |C| ≤ |D| := by
    have := abs_sub_abs_le_abs_sub C D; rw [abs_sub_comm] at this; linarith only [this, hD]
  have hriD : |ri * D| ≤ 1 + 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (ri * D) 1; rw [abs_one] at this; linarith only [this, hri]
  have hri1 : |ri| * |C| ≤ 1001 / 1000 := by
    rw [abs_mul] at hriD
    have := mul_le_mul_of_nonneg_left hD2 (abs_nonneg ri)
    nlinarith only [this, hriD, mul_nonneg (abs_nonneg ri) hC0.le]
  have hρ : |ri * C - 1| ≤ 4 / 2 ^ 51 := by
    have e : ri * C - 1 = (ri * D - 1) - ri * (D - C) := by ring
    have h1 : |ri * (D - C)| ≤ 1 / 2 ^ 51 * (|ri| * |C|) := by
      rw [abs_mul]
      calc |ri| * |D - C| ≤ |ri| * (1 / 2 ^ 51 * |C|) := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        _ = _ := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith only [hri, h1, hri1]
  have hρ1 : |ri * C| ≤ 1001 / 1000 := by rw [abs_mul]; exact hri1
  -- `q·C`
  have hN1 : |N| ≤ 1001 / 1000 * |S| := by
    have := abs_sub_abs_le_abs_sub N S; linarith only [this, hN, hS0]
  have hNr : |N * ri * C| ≤ 1003 / 1000 * |S| := by
    rw [mul_assoc, abs_mul]
    have := mul_le_mul hN1 hρ1 (abs_nonneg _) (by positivity)
    linarith only [this, hS0]
  have hqC : |q * C - S| ≤ 7 / 2 ^ 51 * |S| := by
    have e : q * C - S = (q - N * ri) * C + (N * (ri * C - 1) + (N - S)) := by ring
    have h1 : |(q - N * ri) * C| ≤ 1 / 2 ^ 51 * |N * ri * C| := by
      rw [abs_mul, abs_mul (N * ri), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hq hC0.le
    have h2 : |N * (ri * C - 1)| ≤ 1001 / 1000 * |S| * (4 / 2 ^ 51) := by
      rw [abs_mul]; exact mul_le_mul hN1 hρ (abs_nonneg _) (by positivity)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    linarith only [h1, h2, hNr, hN, hS0]
  have hqC1 : |q * C| ≤ 1001 / 1000 * |S| := by
    have := abs_sub_abs_le_abs_sub (q * C) S; linarith only [this, hqC, hS0]
  -- the remainder
  have hqD : |q * (D - C)| ≤ 2 / 2 ^ 51 * |S| := by
    have h1 : |q * (D - C)| ≤ 1 / 2 ^ 51 * |q * C| := by
      rw [abs_mul, abs_mul]
      calc |q| * |D - C| ≤ |q| * (1 / 2 ^ 51 * |C|) := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        _ = _ := by ring
    linarith only [h1, hqC1, hS0]
  have hr : |N - q * D| ≤ 10 / 2 ^ 51 * |S| := by
    have e : N - q * D = (N - S) - (q * C - S) - q * (D - C) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith only [hN, hqC, hqD]
  have ha' : |a - (N - q * D)| ≤ 11 / 2 ^ 102 * |S| := by
    linarith only [ha, hr, hS0]
  have he1' : |e1| ≤ 3 / 2 ^ 52 * |S| := by
    have := abs_sub_abs_le_abs_sub e1 (S - N)
    rw [abs_sub_comm S N] at this
    linarith only [this, he1, hN, hS0]
  have hae : |a + e1| ≤ 12 / 2 ^ 51 * |S| := by
    have e : a + e1 = (a - (N - q * D)) + (N - q * D) + e1 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [ha', hr, he1', hS0]
  have hb' : |b - (a + e1)| ≤ 13 / 2 ^ 102 * |S| := by
    linarith only [hb, hae, hS0]
  have he2' : |e2| ≤ 3 / 2 ^ 52 * |C| := by
    have := abs_sub_abs_le_abs_sub e2 (C - D)
    rw [abs_sub_comm C D] at this
    linarith only [this, he2, hD, hC0]
  have hqe : |-q * e2| ≤ 4 / 2 ^ 51 * |S| := by
    have h1 : |-q * e2| ≤ 3 / 2 ^ 52 * |q * C| := by
      rw [neg_mul, abs_neg, abs_mul, abs_mul]
      calc |q| * |e2| ≤ |q| * (3 / 2 ^ 52 * |C|) := mul_le_mul_of_nonneg_left he2' (abs_nonneg _)
        _ = _ := by ring
    linarith only [h1, hqC1, hS0]
  have hqb : |-q * e2 + b| ≤ 17 / 2 ^ 51 * |S| := by
    have e : -q * e2 + b = -q * e2 + (b - (a + e1)) + (a + e1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hqe, hb', hae, hS0]
  have hn' : |num - (-q * e2 + b)| ≤ 19 / 2 ^ 102 * |S| := by
    linarith only [hn, hqb, hS0]
  -- `num` against `S - q·C`
  have hΔ : |num - (S - q * C)| ≤ 50 / 2 ^ 102 * |S| := by
    have e : num - (S - q * C) = (num - (-q * e2 + b)) + (b - (a + e1)) + (a - (N - q * D)) +
        (e1 - (S - N)) - q * (e2 - (C - D)) := by ring
    have h1 : |q * (e2 - (C - D))| ≤ 1 / 2 ^ 101 * |q * C| := by
      rw [abs_mul, abs_mul]
      calc |q| * |e2 - (C - D)| ≤ |q| * (1 / 2 ^ 101 * |C|) :=
            mul_le_mul_of_nonneg_left he2 (abs_nonneg _)
        _ = _ := by ring
    have t1 := abs_sub ((num - (-q * e2 + b)) + (b - (a + e1)) + (a - (N - q * D)) +
      (e1 - (S - N))) (q * (e2 - (C - D)))
    have t2 := abs_add_le ((num - (-q * e2 + b)) + (b - (a + e1)) + (a - (N - q * D)))
      (e1 - (S - N))
    have t3 := abs_add_le ((num - (-q * e2 + b)) + (b - (a + e1))) (a - (N - q * D))
    have t4 := abs_add_le (num - (-q * e2 + b)) (b - (a + e1))
    rw [e]; linarith only [t1, t2, t3, t4, hn', hb', ha', he1, h1, hqC1, hS0]
  have hnum : |num| ≤ 8 / 2 ^ 51 * |S| := by
    have := abs_sub_abs_le_abs_sub num (S - q * C)
    rw [abs_sub_comm S] at this
    linarith only [this, hΔ, hqC, hS0]
  have hnρ : |num * (ri * C)| ≤ 9 / 2 ^ 51 * |S| := by
    rw [abs_mul]
    have := mul_le_mul hnum hρ1 (abs_nonneg _) (by positivity)
    linarith only [this, hS0]
  have hSC : |S / C| * |C| = |S| := by
    rw [← abs_mul, div_mul_cancel₀ S hC]
  have htC : |(t - num * ri) * C| ≤ 10 / 2 ^ 102 * |S| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right ht hC0.le).trans ?_
    have e : (1 / 2 ^ 51 * |num * ri| + 1 / 2 ^ 150 * |S / C|) * |C| =
        1 / 2 ^ 51 * |num * (ri * C)| + 1 / 2 ^ 150 * |S| := by
      rw [← mul_assoc num, abs_mul (num * ri), ← hSC]; ring
    rw [e]; linarith only [hnρ, hS0]
  have key : |(q + t - S / C) * C| ≤ 1 / 2 ^ 94 * |S| := by
    have e : (q + t - S / C) * C =
        (num - (S - q * C)) + num * (ri * C - 1) + (t - num * ri) * C := by
      rw [sub_mul, add_mul, div_mul_cancel₀ S hC]; ring
    have h1 : |num * (ri * C - 1)| ≤ 8 / 2 ^ 51 * |S| * (4 / 2 ^ 51) := by
      rw [abs_mul]; exact mul_le_mul hnum hρ (abs_nonneg _) (by positivity)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hΔ, h1, htC, hS0]
  have htC' : |t * C| ≤ 10 / 2 ^ 51 * |S| := by
    have e : t * C = num * (ri * C) + (t - num * ri) * C := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hnρ, htC, hS0]
  constructor
  · refine le_of_mul_le_mul_right ?_ hC0
    rw [← abs_mul, mul_assoc, hSC]; exact key
  · refine le_of_mul_le_mul_right ?_ hC0
    rw [← abs_mul, mul_assoc, hSC]; linarith only [htC', hS0]

end Mathri.Tan
