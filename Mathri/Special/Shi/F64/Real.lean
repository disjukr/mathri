/-
`Shi` and `Chi` as the binary64 programs need them (docs/shi.md), both as `hypR ε`, `ε = -1` and `1`:

* `shiR_eq_hyp`, `chiR_eq_hyp`: `Shi(x) = (Ei(x) - Ei(-x))/2` and `Chi(x) = (Ei(x) + Ei(-x))/2`;
* `hyp_ser`: the series, a polynomial `U` (and `ln x`, for `Chi`) up to `e` for `0 < x ≤ X` (`Mathri.Special.F64.LogRow.LogFn`);
* `hyp_far`: `Ei(x)/2` up to `e^(-x)/(2x)`.
-/
module

public import Mathri.Special.Expint.F64.Real
public import Mathri.Special.Shi.Spec
public import Mathri.Special.Chi.Spec
import Mathri.Special.Expint.Gamma
import Mathri.Special.Shi.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow Mathri.Special.ExpintE1 Mathri.Special.Expint Mathri.Special.Expint.F64
  FloatLib.Numerics MeasureTheory

/-- `(Ei(x) + ε·Ei(-x))/2` for `x > 0`: `Shi` for `ε = -1`, `Chi` for `ε = 1`. -/
noncomputable def hypR (ε : ℤ) (x : ℝ) : ℝ := (expintR x - ε * expintE1R x) / 2

theorem hypR_eq (ε : ℤ) {x : ℝ} (hx : 0 < x) :
    hypR ε x = (1 + ε) / 2 * (Real.log x - cR) + (binR x + ε * binR (-x)) / 2 := by
  unfold hypR
  rw [expintR_eq hx.ne', ← cR_eq hx]; ring

private theorem bin_cont : Continuous (dslope Real.exp 0) := by
  rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
  exact ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp 0⟩

/-- `(binR x + ε·binR(-x))/2 = ∫₀ˣ ((e^t - 1) - ε·(e^(-t) - 1)·(-1))/(2t)`. -/
private theorem bin_pm (ε : ℝ) (x : ℝ) : (binR x + ε * binR (-x)) / 2 =
    ∫ t in (0 : ℝ)..x, (dslope Real.exp 0 t - ε * dslope Real.exp 0 (-t)) / 2 := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (dslope Real.exp 0)
  rw [neg_zero] at h
  have h2 : binR (-x) = -∫ t in (0 : ℝ)..x, dslope Real.exp 0 (-t) := by
    rw [h, ← intervalIntegral.integral_symm]; rfl
  have i2 : IntervalIntegrable (fun t => ε * dslope Real.exp 0 (-t)) volume 0 x :=
    ((bin_cont.comp continuous_neg).const_mul ε).intervalIntegrable _ _
  rw [h2, intervalIntegral.integral_div, intervalIntegral.integral_sub (bin_cont.intervalIntegrable _ _) i2,
    intervalIntegral.integral_const_mul]
  unfold binR; ring

private theorem ae_ne {f g : ℝ → ℝ} (h : ∀ t, t ≠ 0 → f t = g t) (x : ℝ) : ∫ t in (0 : ℝ)..x, f t = ∫ t in (0 : ℝ)..x, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [this] with t ht _ using h t ht

theorem shiR_eq_hyp {x : ℝ} (hx : 0 < x) : shiR x = hypR (-1) x := by
  rw [hypR_eq _ hx]
  have := bin_pm (-1) x
  push_cast
  rw [this, show ((1 : ℝ) + -1) / 2 = 0 by norm_num, zero_mul, zero_add]
  unfold shiR
  refine ae_ne (fun t ht => ?_) x
  rw [dslope_exp ht, dslope_exp (neg_ne_zero.2 ht), Real.sinh_eq]
  field_simp; ring

theorem chiR_eq_hyp {x : ℝ} (hx : 0 < x) : Chi.chiR x = hypR 1 x := by
  rw [hypR_eq _ hx]
  have := bin_pm 1 x
  push_cast
  rw [this, cR_eq_gamma]
  unfold Chi.chiR
  rw [ae_ne (g := fun t => (dslope Real.exp 0 t - 1 * dslope Real.exp 0 (-t)) / 2) (fun t ht => ?_) x]
  · ring
  rw [dslope_exp ht, dslope_exp (neg_ne_zero.2 ht), Real.cosh_eq]
  field_simp; ring

/-! ## The series -/

private theorem exp_le (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith only [this]) n

/-- The coefficients. -/
def coefOK (ε : ℤ) (P : ℕ) (lam u0 : ℤ) (W : List ℤ) (C : ℤ) : Bool :=
  decide (2 * lam = 1 + ε) && decide (u0 = -lam * C) &&
    decide (∀ k < W.length, |(1 + (ε : ℚ) * (-1) ^ (k + 1)) / 2 * binC k - W.getD k 0 / 2 ^ P| ≤ 1 / 2 ^ P)

/-- **The series** of `Shi` and `Chi`. -/
theorem hyp_ser {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {P : ℕ} {lam u0 : ℤ} {W : List ℤ} {C : ℤ} (hW : coefOK ε P lam u0 W C = true)
    {δ : ℚ} (hC : |cR - C / 2 ^ P| ≤ δ) {X : ℕ} (hX : 1 ≤ X) {e : ℚ}
    (he : δ + (X : ℚ) ^ W.length / (W.length + 1).factorial * 3 ^ X * X + (X : ℚ) ^ W.length * X * W.length / 2 ^ P ≤ e) :
    LogFn (hypR ε) ⟨lam, P, u0 :: W, X, e⟩ := by
  intro x h0 hx
  dsimp only at hx ⊢
  rw [Rat.cast_natCast] at hx
  obtain ⟨hl, hc⟩ := Bool.and_eq_true_iff.1 hW
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.1 hl
  replace hl := of_decide_eq_true hl
  replace hu := of_decide_eq_true hu
  replace hc := of_decide_eq_true hc
  have hl' : (2 : ℝ) * lam = 1 + ε := by exact_mod_cast hl
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at he'
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hε1 : |(ε : ℝ)| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hlam : |(lam : ℝ)| ≤ 1 := by
    rw [show (lam : ℝ) = (1 + ε) / 2 by linarith only [hl']]
    rcases hε with h | h <;> rw [h] <;> norm_num
  set n := W.length with hn
  set R : ℝ := (X : ℝ) ^ n / (n + 1).factorial * 3 ^ X * X
  have hb : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → |binR (σ * x) - ∑ k ∈ Finset.range n, (binC k : ℝ) * (σ * x) ^ (k + 1)| ≤ R := fun σ hσ =>
    (abs_bin_sub_le (n := n) hσ (X := X) (mul_le_mul_of_nonneg_left (exp_le X) (by positivity)) h0.le hx).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have k1 := hb 1 (.inl rfl)
  have k1' := hb (-1) (.inr rfl)
  rw [one_mul] at k1
  rw [neg_one_mul] at k1'
  set S1 := ∑ k ∈ Finset.range n, (binC k : ℝ) * x ^ (k + 1)
  set S2 := ∑ k ∈ Finset.range n, (binC k : ℝ) * (-x) ^ (k + 1)
  have k2 : |(S1 + ε * S2) / 2 - x * ev W x / 2 ^ P| ≤ (X : ℝ) ^ n * X * n / 2 ^ P := by
    rw [ev_eq_sum, ← hn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range n, |((binC k : ℝ) * x ^ (k + 1) + ε * ((binC k : ℝ) * (-x) ^ (k + 1))) / 2 -
        x * ((W.getD k 0 : ℝ) * x ^ k) / 2 ^ P| ≤ (X : ℝ) ^ n * X / 2 ^ P := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have c := (Rat.cast_le (K := ℝ)).2 (hc k hk')
      push_cast at c
      have e : ((binC k : ℝ) * x ^ (k + 1) + ε * ((binC k : ℝ) * (-x) ^ (k + 1))) / 2 - x * ((W.getD k 0 : ℝ) * x ^ k) / 2 ^ P =
          x ^ (k + 1) * ((1 + (ε : ℝ) * (-1) ^ (k + 1)) / 2 * binC k - W.getD k 0 / 2 ^ P) := by
        rw [neg_pow x (k + 1), pow_succ x k]; ring
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < x ^ (k + 1))]
      have p1 : x ^ (k + 1) ≤ (X : ℝ) ^ n * X :=
        (pow_le_pow_left₀ h0.le hx _).trans ((pow_le_pow_right₀ hX1 (show k + 1 ≤ n + 1 by omega)).trans
          (le_of_eq (pow_succ _ _)))
      refine (mul_le_mul p1 c (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have k3 : |(lam : ℝ) * (cR - C / 2 ^ P)| ≤ δ := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hlam).trans hC
  have k4 : |((binR x - S1) + ε * (binR (-x) - S2)) / 2| ≤ R := by
    have t := abs_add_le (binR x - S1) (ε * (binR (-x) - S2))
    rw [abs_mul, hε1, one_mul] at t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [t, k1, k1']
  have e1 : hypR ε x - lam * Real.log x - ev (u0 :: W) x / 2 ^ P =
      ((binR x - S1) + ε * (binR (-x) - S2)) / 2 + ((S1 + ε * S2) / 2 - x * ev W x / 2 ^ P) - lam * (cR - C / 2 ^ P) := by
    rw [ev, hu, hypR_eq _ h0, show ((1 : ℝ) + ε) / 2 = lam by linarith only [hl']]; push_cast; ring
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [k2, k3, k4, he']

/-! ## Large `x` -/

/-- `Shi(x)` and `Chi(x)` for large `x`. -/
theorem hyp_far {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x : ℝ} (hx : 0 < x) : |hypR ε x - expintR x / 2| ≤ Real.exp (-x) / x / 2 := by
  have h0 := expintE1R_nonneg hx
  have h1 := expintE1R_le hx
  have e : hypR ε x - expintR x / 2 = -(ε * expintE1R x) / 2 := by unfold hypR; ring
  have hε1 : |(ε : ℝ)| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  rw [e, abs_div, abs_neg, abs_mul, hε1, one_mul, abs_of_nonneg h0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right h1 (by norm_num)

end Mathri.Special.Shi.F64
