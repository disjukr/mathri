/-
The complete integral `Π(ν, π/2)` for `m = k² < 1`: at most `2^60` in absolute value (`comp_le`), at least `Π(ν, φ)` for `ν < 1`
(`comp_ge`), and `-X(m/ν, π/2)` for `ν > 1` (`comp_gt`).
-/
module

public import Mathri.Special.Real.EllPErr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.Real _root_.Real intervalIntegral Filter Topology

variable {n m φ : ℝ}

theorem ang_top (m0 : 0 ≤ m) (m1 : m < 1) : Ang m (π / 2) :=
  ⟨m0, m1.le, by positivity, le_rfl, by rw [sin_pi_div_two]; linarith only [m1]⟩

/-- `ν < 1`. -/
theorem comp_ge (m0 : 0 ≤ m) (m1 : m < 1) (hn : n < 1) (h : Ang m φ) : incP n m φ ≤ incP n m (π / 2) := by
  have hb : ∀ θ, n * sin θ ^ 2 < 1 := fun θ => by
    rcases le_total 0 n with q | q
    · linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) q, hn]
    · linarith only [mul_nonneg (neg_nonneg.2 q) (sq_nonneg (sin θ))]
  obtain ⟨e1, i1, -⟩ := incP_int h (hb φ)
  obtain ⟨e2, i2, -⟩ := incP_int (ang_top m0 m1) (hb (π / 2))
  have i3 : IntervalIntegrable (piI n m) MeasureTheory.volume φ (π / 2) := i1.symm.trans i2
  rw [e1, e2, ← integral_add_adjacent_intervals i1 i3]
  refine le_add_of_nonneg_right (integral_nonneg h.p1 fun θ _ => ?_)
  unfold piI
  exact inv_nonneg.2 (mul_nonneg (by linarith only [hb θ]) (Real.sqrt_nonneg _))

/-- `ν > 1`. -/
theorem comp_gt (m0 : 0 ≤ m) (m1 : m < 1) (hn : 1 < n) :
    incP n m (π / 2) = -incX (m / n) m (π / 2) ∧ Tendsto (cutP n m (π / 2)) (𝓝[>] 0) (𝓝 (incP n m (π / 2))) := by
  have N1 : m / n < 1 := (div_lt_one (by linarith only [hn])).2 (m1.trans hn)
  have k := mul_pos (by linarith only [hn] : 0 < n - 1) (by linarith only [N1] : 0 < 1 - m / n)
  have h : PVd n m √((n - 1) * (1 - m / n)) (π / 2) :=
    ⟨m0, m1.trans hn, hn, by positivity, le_rfl, (ang_top m0 m1).d, Real.sqrt_pos.2 k, Real.sq_sqrt k.le, by rw [sin_pi_div_two]; linarith only [hn]⟩
  refine ⟨?_, by rw [h.incP]; exact h.cutP⟩
  rw [incP_L h]
  unfold pL pU pV
  rw [cos_pi_div_two, mul_zero, zero_add, zero_sub, log_neg_eq_log, sub_self, zero_div, zero_sub]

private theorem bound {f : ℝ → ℝ} {C : ℝ} (h : ∀ θ, |f θ| ≤ C) : abs (∫ θ in (0 : ℝ)..π / 2, f θ) ≤ 2 * C := by
  have := norm_integral_le_of_norm_le_const (a := 0) (b := π / 2) (f := f) (C := C) fun θ _ => h θ
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < π / 2)] at this
  have c0 := (abs_nonneg _).trans (h 0)
  exact this.trans (by nlinarith only [c0, pi_le_four])

/-- **It is not large.** -/
theorem comp_le (m0 : 0 ≤ m) (hm : 1 / 2 ^ 24 ≤ 1 - m) (h : (n < 1 ∧ 1 / 2 ^ 25 ≤ 1 - n) ∨ (1 < n ∧ 1 / 2 ^ 25 ≤ 1 - m / n)) : |incP n m (π / 2)| ≤ 2 ^ 60 := by
  have m1 : m < 1 := by linarith only [hm, show (0 : ℝ) < 1 / 2 ^ 24 by positivity]
  -- the integrands
  have key : ∀ (N θ : ℝ), 1 / 2 ^ 25 ≤ 1 - N → 1 / 2 ^ 37 ≤ (1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2) := fun N θ hN => by
    have x1 := sin_sq_le_one θ
    have x0 := sq_nonneg (sin θ)
    have a : 1 / 2 ^ 25 ≤ 1 - N * sin θ ^ 2 := by
      rcases le_total 0 N with q | q
      · linarith only [mul_le_mul_of_nonneg_left x1 q, hN]
      · exact le_trans (by norm_num) (show (1 : ℝ) ≤ _ by linarith only [mul_nonneg (neg_nonneg.2 q) x0])
    have b : 1 / 2 ^ 12 ≤ √(1 - m * sin θ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) (show 1 / 2 ^ 24 ≤ _ by linarith only [mul_le_mul_of_nonneg_left x1 m0, hm]))
    exact le_trans (by norm_num) (mul_le_mul a b (by positivity) (le_trans (by positivity) a))
  have inv : ∀ (N θ : ℝ), 1 / 2 ^ 25 ≤ 1 - N → |((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹| ≤ 2 ^ 37 := fun N θ hN => by
    have k := key N θ hN
    have p : 0 < (1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2) := lt_of_lt_of_le (by positivity) k
    rw [abs_of_pos (inv_pos.2 p), ← one_div]
    exact (one_div_le_one_div_of_le (by positivity) k).trans (one_div_one_div _).le
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : n * sin (π / 2) ^ 2 < 1 := by rw [sin_pi_div_two]; linarith only [h1]
    rw [(incP_int (ang_top m0 m1) hb).1]
    exact (bound fun θ => inv n θ h2).trans (by norm_num)
  · rw [(comp_gt m0 m1 h1).1, abs_neg]
    unfold incX
    refine (bound (C := 2 ^ 37) fun θ => ?_).trans (by norm_num)
    have N0 : 0 ≤ m / n := div_nonneg m0 (by linarith only [h1])
    rw [abs_mul, abs_of_nonneg (mul_nonneg N0 (sq_nonneg _))]
    have t : m / n * sin θ ^ 2 ≤ 1 := (mul_le_mul (by linarith only [h2, show (0 : ℝ) < 1 / 2 ^ 25 by positivity] : m / n ≤ 1) (sin_sq_le_one θ) (sq_nonneg _) zero_le_one).trans (one_mul 1).le
    exact (mul_le_mul t (inv _ θ h2) (abs_nonneg _) zero_le_one).trans (one_mul _).le

end Mathri.Special.Ellint3.F32
