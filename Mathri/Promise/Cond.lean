/-
**The accuracy `_pNk`**: within `2^N·(1 + κ)` ulp, `κ` the condition number of the function at its arguments, the sum
of `|xᵢ·∂f/∂xᵢ| / |f|`. It is the error that arguments off by about `2^N` ulp cause, for functions with zeros or poles
to which no one knows how near the arguments come (`ellint_3`, `jn`): there `κ` grows without bound, and a bound in
ulps alone would need a lower bound of that distance. It is the real counterpart of `_pnNk` of the complex functions
(`Mathri.Complex.NClose32`).

The statement has `D = κ·|f| = Σ |xᵢ·∂f/∂xᵢ|` in place of `κ`, which is infinite at a zero of `f`: `D` is not. It is
the stronger one, `2^-24·D` (`2^-53·D`) being at most `κ` ulp (`CondClose.ulps`).
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.EFT
public import Mathri.F64.EFT
import Mathri.F32.Grid

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.F32

open FloatLib.Floats

/-- `y` is within `2^n·(ulp v + 2^-24·D)` of `v`, or an infinity where a value that near lies beyond the largest
finite one. -/
def CondClose (y : Binary32) (v D : ℝ) (n : ℤ) : Prop :=
  (Fin32 y ∧ |val y - v| ≤ 2 ^ n * (ulp v + 2 ^ (-24 : ℤ) * D)) ∨
    (y = inf32 ∧ (2 : ℝ) ^ 128 - 2 ^ 104 < v + 2 ^ n * (ulp v + 2 ^ (-24 : ℤ) * D)) ∨
    (y = ninf32 ∧ (2 : ℝ) ^ 128 - 2 ^ 104 < -v + 2 ^ n * (ulp v + 2 ^ (-24 : ℤ) * D))

private theorem not_fin_inf32 : ¬ Fin32 inf32 := by decide +kernel

private theorem not_fin_ninf32 : ¬ Fin32 ninf32 := by decide +kernel

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v :=
  (mul_nonneg (by positivity) (abs_nonneg v)).trans (ulp_ge v)

/-- A stronger accuracy, or a smaller `D`, implies a weaker one. -/
theorem CondClose.mono {y : Binary32} {v D D' : ℝ} {m n : ℤ} (h : CondClose y v D m) (hD0 : 0 ≤ D) (hD : D ≤ D')
    (hmn : m ≤ n) : CondClose y v D' n := by
  have hp : (2 : ℝ) ^ m * (ulp v + 2 ^ (-24 : ℤ) * D) ≤ 2 ^ n * (ulp v + 2 ^ (-24 : ℤ) * D') :=
    mul_le_mul (zpow_le_zpow_right₀ (by norm_num) hmn)
      (add_le_add_right (mul_le_mul_of_nonneg_left hD (by positivity)) _)
      (add_nonneg (ulp_nonneg v) (mul_nonneg (by positivity) hD0)) (by positivity)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr (.inl ⟨h1, by linarith only [h2, hp]⟩)
  · exact .inr (.inr ⟨h1, by linarith only [h2, hp]⟩)

/-- Within `2^n` ulp is within `2^n·(1 + κ)` ulp. -/
theorem CondClose.of_ulp {y : Binary32} {v D : ℝ} {n : ℤ} (hf : Fin32 y) (h : |val y - v| ≤ 2 ^ n * ulp v)
    (hD : 0 ≤ D) : CondClose y v D n :=
  .inl ⟨hf, h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by positivity) hD))
    (by positivity))⟩

/-- What the name says: a finite result is within `2^n·(1 + κ)` ulp of `v ≠ 0`, with `κ = D/|v|`. -/
theorem CondClose.ulps {y : Binary32} {v D : ℝ} {n : ℤ} (h : CondClose y v D n) (hf : Fin32 y) (hv : v ≠ 0)
    (hD : 0 ≤ D) : |val y - v| ≤ 2 ^ n * (1 + D / |v|) * ulp v := by
  have hb : |val y - v| ≤ 2 ^ n * (ulp v + 2 ^ (-24 : ℤ) * D) := by
    rcases h with h | h | h
    · exact h.2
    · exact absurd (h.1 ▸ hf) not_fin_inf32
    · exact absurd (h.1 ▸ hf) not_fin_ninf32
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha : 0 < |v| := abs_pos.2 hv
  have h1 := mul_le_mul_of_nonneg_left (ulp_ge v) (div_nonneg hD ha.le)
  have h2 : D / |v| * (2 ^ (-24 : ℤ) * |v|) = 2 ^ (-24 : ℤ) * D := by field_simp
  rw [h2] at h1
  rw [add_mul, one_mul]
  exact add_le_add_right h1 _

end Mathri.F32

namespace Mathri.F64

open FloatLib.Floats

/-- `y` is within `2^n·(ulp v + 2^-53·D)` of `v`, or an infinity where a value that near lies beyond the largest
finite one. -/
def CondClose (y : Binary64) (v D : ℝ) (n : ℤ) : Prop :=
  (Fin64 y ∧ |val y - v| ≤ 2 ^ n * (ulp v + 2 ^ (-53 : ℤ) * D)) ∨
    (y = inf64 ∧ (2 : ℝ) ^ 1024 - 2 ^ 971 < v + 2 ^ n * (ulp v + 2 ^ (-53 : ℤ) * D)) ∨
    (y = ninf64 ∧ (2 : ℝ) ^ 1024 - 2 ^ 971 < -v + 2 ^ n * (ulp v + 2 ^ (-53 : ℤ) * D))

private theorem not_fin_inf64 : ¬ Fin64 inf64 := by decide +kernel

private theorem not_fin_ninf64 : ¬ Fin64 ninf64 := by decide +kernel

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v :=
  (mul_nonneg (by positivity) (abs_nonneg v)).trans (ulp_ge v)

/-- A stronger accuracy, or a smaller `D`, implies a weaker one. -/
theorem CondClose.mono {y : Binary64} {v D D' : ℝ} {m n : ℤ} (h : CondClose y v D m) (hD0 : 0 ≤ D) (hD : D ≤ D')
    (hmn : m ≤ n) : CondClose y v D' n := by
  have hp : (2 : ℝ) ^ m * (ulp v + 2 ^ (-53 : ℤ) * D) ≤ 2 ^ n * (ulp v + 2 ^ (-53 : ℤ) * D') :=
    mul_le_mul (zpow_le_zpow_right₀ (by norm_num) hmn)
      (add_le_add_right (mul_le_mul_of_nonneg_left hD (by positivity)) _)
      (add_nonneg (ulp_nonneg v) (mul_nonneg (by positivity) hD0)) (by positivity)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr (.inl ⟨h1, by linarith only [h2, hp]⟩)
  · exact .inr (.inr ⟨h1, by linarith only [h2, hp]⟩)

/-- Within `2^n` ulp is within `2^n·(1 + κ)` ulp. -/
theorem CondClose.of_ulp {y : Binary64} {v D : ℝ} {n : ℤ} (hf : Fin64 y) (h : |val y - v| ≤ 2 ^ n * ulp v)
    (hD : 0 ≤ D) : CondClose y v D n :=
  .inl ⟨hf, h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by positivity) hD))
    (by positivity))⟩

/-- What the name says: a finite result is within `2^n·(1 + κ)` ulp of `v ≠ 0`, with `κ = D/|v|`. -/
theorem CondClose.ulps {y : Binary64} {v D : ℝ} {n : ℤ} (h : CondClose y v D n) (hf : Fin64 y) (hv : v ≠ 0)
    (hD : 0 ≤ D) : |val y - v| ≤ 2 ^ n * (1 + D / |v|) * ulp v := by
  have hb : |val y - v| ≤ 2 ^ n * (ulp v + 2 ^ (-53 : ℤ) * D) := by
    rcases h with h | h | h
    · exact h.2
    · exact absurd (h.1 ▸ hf) not_fin_inf64
    · exact absurd (h.1 ▸ hf) not_fin_ninf64
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha : 0 < |v| := abs_pos.2 hv
  have h1 := mul_le_mul_of_nonneg_left (ulp_ge v) (div_nonneg hD ha.le)
  have h2 : D / |v| * (2 ^ (-53 : ℤ) * |v|) = 2 ^ (-53 : ℤ) * D := by field_simp
  rw [h2] at h1
  rw [add_mul, one_mul]
  exact add_le_add_right h1 _

end Mathri.F64
