/-
The series of `Si` and `Ci` as the checks of the rows of their binary64 programs want it (`Mathri.Special.F64.LogRow.LogFn`),
from checks by computation.
-/
module

public import Mathri.Special.Real.SinInt
public import Mathri.Special.Expint.F64.Real
import Mathri.Special.Expint.Gamma

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow Mathri.Special.SinInt Mathri.Special.Expint Mathri.Special.Expint.F64

private theorem exp_le (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith only [this]) n

/-- The coefficients over `x`, and the constant. -/
def trOK (e : Bool) (P : ℕ) (lam u0 : ℤ) (W : List ℤ) (C : ℤ) : Bool :=
  decide (lam = if e then 1 else 0) && decide (u0 = -lam * C) &&
    decide (∀ k < W.length, |trC e (k + 1) * binC k - W.getD k 0 / 2 ^ P| ≤ 1 / 2 ^ P)

/-- **The series** of `Ci` (`e`) and `Si`. -/
theorem tr_ser (e : Bool) {P : ℕ} {lam u0 : ℤ} {W : List ℤ} {C : ℤ} (hW : trOK e P lam u0 W C = true)
    {δ : ℚ} (hC : |cR - C / 2 ^ P| ≤ δ) {X : ℕ} (hX : 1 ≤ X) {E : ℚ}
    (he : δ + (X : ℚ) ^ W.length / (W.length + 1).factorial * 3 ^ X * X + (X : ℚ) ^ W.length * X * W.length / 2 ^ P ≤ E) :
    LogFn (trR e) ⟨lam, P, u0 :: W, X, E⟩ := by
  intro x h0 hx
  dsimp only at hx ⊢
  rw [Rat.cast_natCast] at hx
  obtain ⟨hl, hc⟩ := Bool.and_eq_true_iff.1 hW
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.1 hl
  replace hl := of_decide_eq_true hl
  replace hu := of_decide_eq_true hu
  replace hc := of_decide_eq_true hc
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at he'
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set n := W.length with hn
  have k1 := (tr_series e (n := n) (X := X) (mul_le_mul_of_nonneg_left (exp_le X) (by positivity)) h0.le hx).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))
  have k2 : |∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (binC k * x ^ (k + 1)) - x * ev W x / 2 ^ P| ≤ (X : ℝ) ^ n * X * n / 2 ^ P := by
    rw [ev_eq_sum, ← hn, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range n, |(trC e (k + 1) : ℝ) * (binC k * x ^ (k + 1)) - x * ((W.getD k 0 : ℝ) * x ^ k) / 2 ^ P| ≤
        (X : ℝ) ^ n * X / 2 ^ P := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have c := (Rat.cast_le (K := ℝ)).2 (hc k hk')
      push_cast at c
      have e : (trC e (k + 1) : ℝ) * (binC k * x ^ (k + 1)) - x * ((W.getD k 0 : ℝ) * x ^ k) / 2 ^ P =
          x ^ (k + 1) * (trC e (k + 1) * binC k - W.getD k 0 / 2 ^ P) := by
        rw [pow_succ x k]; ring
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < x ^ (k + 1))]
      have p1 : x ^ (k + 1) ≤ (X : ℝ) ^ n * X :=
        (pow_le_pow_left₀ h0.le hx _).trans ((pow_le_pow_right₀ hX1 (show k + 1 ≤ n + 1 by omega)).trans
          (le_of_eq (pow_succ _ _)))
      refine (mul_le_mul p1 c (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have k3 : |(lam : ℝ) * (cR - C / 2 ^ P)| ≤ δ := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hC
    rw [hl]; cases e <;> simp
  set S := ∑ k ∈ Finset.range n, (trC e (k + 1) : ℝ) * (binC k * x ^ (k + 1))
  have e0 : (if e then Real.eulerMascheroniConstant + Real.log x else 0) = lam * (Real.log x - cR) := by
    rw [hl, cR_eq_gamma]; cases e <;> simp; ring
  rw [e0] at k1
  have e1 : trR e x - lam * Real.log x - ev (u0 :: W) x / 2 ^ P =
      (trR e x - lam * (Real.log x - cR) - S) + (S - x * ev W x / 2 ^ P) - lam * (cR - C / 2 ^ P) := by
    rw [ev, hu]; push_cast; ring
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [k1, k2, k3, he']

end Mathri.Special.Si.F64
