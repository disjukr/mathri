/-
The reduction of the amplitude of the elliptic integrals (`Mathri.Special.Real.EllInc`) by multiples of `π`, and
their size: `F(nπ + r) = 2n·F(π/2) + F(r)`, and the same for `E`.
-/
module

public import Mathri.Special.Real.EllInc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {m φ : ℝ}

/-- `∫` of a function of `sin²`. -/
private theorem shift_gen {g : ℝ → ℝ} (hg : Continuous fun θ => g (sin θ ^ 2)) (n : ℤ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..n * π + r, g (sin θ ^ 2) =
      2 * n * (∫ θ in (0 : ℝ)..π / 2, g (sin θ ^ 2)) + ∫ θ in (0 : ℝ)..r, g (sin θ ^ 2) := by
  have per : Function.Periodic (fun θ => g (sin θ ^ 2)) π := fun θ => by simp [sin_add_pi]
  have ii : ∀ a b : ℝ, IntervalIntegrable (fun θ => g (sin θ ^ 2)) MeasureTheory.volume a b := fun a b => hg.intervalIntegrable _ _
  have h1 := per.intervalIntegral_add_zsmul_eq n 0 (fun a b => ii a b)
  have h2 : ∫ θ in (0 : ℝ)..π, g (sin θ ^ 2) = 2 * ∫ θ in (0 : ℝ)..π / 2, g (sin θ ^ 2) := by
    rw [← integral_add_adjacent_intervals (ii 0 (π / 2)) (ii (π / 2) π)]
    have := integral_comp_sub_left (a := 0) (b := π / 2) (fun θ => g (sin θ ^ 2)) π
    simp only [sin_pi_sub, sub_zero] at this
    rw [show π - π / 2 = π / 2 by ring] at this
    rw [← this]; ring
  have h3 : ∫ θ in (n * π : ℝ)..n * π + r, g (sin θ ^ 2) = ∫ θ in (0 : ℝ)..r, g (sin θ ^ 2) := by
    have e := integral_comp_add_left (a := 0) (b := r) (fun θ => g (sin θ ^ 2)) (n * π)
    have p := per.int_mul n
    rw [add_zero] at e
    rw [← e]
    refine integral_congr fun θ _ => ?_
    have := p θ
    simp only [add_comm] at this ⊢
    exact this
  simp only [zero_add, zsmul_eq_mul] at h1
  rw [← integral_add_adjacent_intervals (ii 0 (n * π)) (ii _ _), h1, h2, h3]; ring

private theorem neg_gen (g : ℝ → ℝ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..-r, g (sin θ ^ 2) = -∫ θ in (0 : ℝ)..r, g (sin θ ^ 2) := by
  have := integral_comp_neg (a := 0) (b := r) (fun θ => g (sin θ ^ 2))
  simp only [sin_neg, neg_sq, neg_zero] at this
  rw [this, integral_symm]

theorem incF_neg (m r : ℝ) : incF m (-r) = -incF m r := neg_gen (fun s => (√(1 - m * s))⁻¹) r
theorem incE_neg (m r : ℝ) : incE m (-r) = -incE m r := neg_gen (fun s => √(1 - m * s)) r

private theorem rad_pos (m1 : m < 1) (θ : ℝ) : 0 < 1 - m * sin θ ^ 2 := by
  have a := sin_sq_le_one θ
  have b := sq_nonneg (sin θ)
  rcases le_total 0 m with h | h
  · linarith only [mul_le_mul_of_nonneg_left a h, m1]
  · linarith only [mul_nonneg (neg_nonneg.2 h) b]

/-- **The reduction of `F`.** -/
theorem incF_shift (m1 : m < 1) (n : ℤ) (r : ℝ) : incF m (n * π + r) = 2 * n * incF m (π / 2) + incF m r :=
  shift_gen (g := fun s => (√(1 - m * s))⁻¹)
    (Continuous.inv₀ (by fun_prop) fun θ => (Real.sqrt_pos.2 (rad_pos m1 θ)).ne') n r

/-- **The reduction of `E`.** -/
theorem incE_shift (m : ℝ) (n : ℤ) (r : ℝ) : incE m (n * π + r) = 2 * n * incE m (π / 2) + incE m r :=
  shift_gen (g := fun s => √(1 - m * s)) (by fun_prop) n r

/-- On `[0, π/2]` `F` grows. -/
theorem incF_mono (h : Ang m φ) {r : ℝ} (r0 : 0 ≤ r) (h1 : r ≤ φ) : 0 ≤ incF m r ∧ incF m r ≤ incF m φ := by
  have a := incF_integrable h
  have b := incF_integrable (h.sub r0 h1)
  refine ⟨integral_nonneg r0 fun θ _ => by positivity, ?_⟩
  have := integral_add_adjacent_intervals b (a.mono_set (by
    rw [uIcc_of_le h1, uIcc_of_le h.p0]; exact Icc_subset_Icc_left r0))
  have p : 0 ≤ ∫ θ in r..φ, (√(1 - m * sin θ ^ 2))⁻¹ := integral_nonneg h1 fun θ _ => by positivity
  unfold incF
  linarith only [this, p]

/-- `F ≥ φ`. -/
theorem le_incF (h : Ang m φ) : φ ≤ incF m φ := by
  have := integral_mono_on (a := 0) (b := φ) h.p0 (f := fun _ => (1 : ℝ)) (by simp) (incF_integrable h) fun θ hθ => by
    have d := (h.sub hθ.1 hθ.2).d
    rw [one_le_inv₀ (Real.sqrt_pos.2 d)]
    exact Real.sqrt_le_one.2 (by have := mul_nonneg h.m0 (sq_nonneg (sin θ)); linarith only [this])
  unfold incF; simpa using this

theorem incE_mono (m : ℝ) {r : ℝ} (r0 : 0 ≤ r) (h1 : r ≤ φ) : 0 ≤ incE m r ∧ incE m r ≤ incE m φ := by
  have c : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop
  refine ⟨integral_nonneg r0 fun θ _ => by positivity, ?_⟩
  have := integral_add_adjacent_intervals (c.intervalIntegrable 0 r) (c.intervalIntegrable (μ := MeasureTheory.volume) r φ)
  have p : 0 ≤ ∫ θ in r..φ, √(1 - m * sin θ ^ 2) := integral_nonneg h1 fun θ _ => by positivity
  unfold incE
  linarith only [this, p]

/-- `E ≥ sin φ`. -/
theorem sin_le_incE (m1 : m ≤ 1) (p0 : 0 ≤ φ) : sin φ ≤ incE m φ := by
  have c : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop
  have := integral_mono_on (a := 0) (b := φ) p0 (f := fun θ => cos θ) (continuous_cos.intervalIntegrable _ _)
    (c.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun θ hθ => by
      have := sin_sq_add_cos_sq θ
      refine Real.le_sqrt_of_sq_le ?_
      have := mul_le_mul_of_nonneg_right m1 (sq_nonneg (sin θ))
      linarith only [this, sin_sq_add_cos_sq θ]
  unfold incE; simpa using this

/-- `E = sin` for `m = 1`. -/
theorem incE_one (p0 : 0 ≤ φ) (p1 : φ ≤ π / 2) : incE 1 φ = sin φ := by
  have : ∫ θ in (0 : ℝ)..φ, √(1 - 1 * sin θ ^ 2) = ∫ θ in (0 : ℝ)..φ, cos θ := by
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le p0] at hθ
    have c := cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ) (by linarith only [hθ.1, pi_pos]) (hθ.2.trans p1)
    show √(1 - 1 * sin θ ^ 2) = cos θ
    rw [one_mul, ← cos_sq', Real.sqrt_sq c]
  unfold incE
  rw [this]; simp

end Mathri.Real
