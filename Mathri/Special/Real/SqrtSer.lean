/-
What the asymptotic series of the Bessel functions need:

* `1/√(1 - y) = Σ b_k·y^k` with `b_k = C(2k, k)/4^k` (`bin`), and its partial sums `S = ps N`: `1 - √(1 - y)·S` is at
  most `b_N·p^N` at `y = -p ≤ 0` (`sqrt_ser_neg`), and between 0 and `b_N·y^N/√(1 - y)` for `0 ≤ y < 1`
  (`sqrt_ser_pos`), as `(√(1 - y)·S)' = -N·b_N·y^(N-1)/√(1 - y)`;
* `gM k = ∫₀^∞ u^(2k)·e^(-u²/2) du = √(π/2)·(2k - 1)!!` (`gM_eq`).
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace Mathri.Special.SqrtSer

open Finset MeasureTheory Filter Topology

/-- `b_k = C(2k, k)/4^k`. -/
noncomputable def bin : ℕ → ℝ
  | 0 => 1
  | k + 1 => bin k * ((2 * k + 1) / (2 * k + 2))

/-- `(2k - 1)!!`. -/
noncomputable def dfac : ℕ → ℝ
  | 0 => 1
  | k + 1 => dfac k * (2 * k + 1)

theorem bin_pos (k : ℕ) : 0 < bin k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [bin]; positivity

theorem bin_le_one (k : ℕ) : bin k ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [bin]
    refine (mul_le_of_le_one_right (bin_pos k).le ?_).trans ih
    rw [div_le_one (by positivity)]; linarith only []

theorem dfac_pos (k : ℕ) : 0 < dfac k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [dfac]; positivity

/-- The partial sum. -/
noncomputable def ps (N : ℕ) (y : ℝ) : ℝ := ∑ k ∈ range N, bin k * y ^ k

private theorem ps_deriv (N : ℕ) (y : ℝ) :
    ∃ d, HasDerivAt (ps N) d y ∧ (1 - y) * d - ps N y / 2 = -(N * bin N * y ^ (N - 1)) := by
  induction N with
  | zero => exact ⟨0, by
      rw [show ps 0 = fun _ => 0 by funext; simp [ps]]; exact hasDerivAt_const y 0, by simp [ps]⟩
  | succ N ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨d + bin N * (N * y ^ (N - 1)), ?_, ?_⟩
    · have e : ps (N + 1) = fun y => ps N y + bin N * y ^ N := by
        funext y; rw [ps, sum_range_succ, ps]
      rw [e]; exact h1.add ((hasDerivAt_pow N y).const_mul _)
    · have e : ps (N + 1) y = ps N y + bin N * y ^ N := by rw [ps, sum_range_succ, ps]
      rw [e, bin, Nat.add_sub_cancel]
      cases N with
      | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, neg_zero] at h2 ⊢; push_cast
                linear_combination h2
      | succ N =>
        rw [Nat.add_sub_cancel] at h2 ⊢
        push_cast at h2 ⊢
        field_simp
        linear_combination 2 * h2

private theorem F_deriv (N : ℕ) {y : ℝ} (hy : y < 1) :
    HasDerivAt (fun y => √(1 - y) * ps N y) (-(N * bin N * y ^ (N - 1)) / √(1 - y)) y := by
  obtain ⟨d, h1, h2⟩ := ps_deriv N y
  have hp : 0 < 1 - y := sub_pos.2 hy
  have hs := Real.sqrt_pos.2 hp
  have h3 : HasDerivAt (fun y : ℝ => √(1 - y)) (-1 / (2 * √(1 - y))) y :=
    ((hasDerivAt_id y).const_sub 1).sqrt hp.ne'
  refine (h3.mul h1).congr_deriv ?_
  rw [← h2]
  have := Real.mul_self_sqrt hp.le
  field_simp
  linear_combination (2 * d) * this

private theorem F_zero {N : ℕ} (hN : 0 < N) : √(1 - (0 : ℝ)) * ps N 0 = 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [ps, zero_add, sum_range_succ', sub_zero, Real.sqrt_one, one_mul]
  simp [bin]

/-- A function with the derivative `f'` against one with `g'` on `[0, p]`. -/
private theorem mono_cmp {f f' : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p) (h : ∀ y, 0 ≤ y → y ≤ p → HasDerivAt f (f' y) y)
    (h0 : ∀ y, 0 ≤ y → y ≤ p → 0 ≤ f' y) : f 0 ≤ f p := by
  refine (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 p) (fun y hy => (h y hy.1 hy.2).continuousAt.continuousWithinAt)
    (fun y hy => (h y (interior_subset hy).1 (interior_subset hy).2).hasDerivWithinAt)
    fun y hy => h0 y (interior_subset hy).1 (interior_subset hy).2) ⟨le_rfl, hp⟩ ⟨hp, le_rfl⟩ hp

/-- **The remainder at `y = -p ≤ 0`.** -/
theorem sqrt_ser_neg {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 0 ≤ p) :
    |1 - √(1 + p) * ps N (-p)| ≤ bin N * p ^ N := by
  have hd : ∀ y, 0 ≤ y → HasDerivAt (fun y => √(1 - -y) * ps N (-y)) (N * bin N * (-y) ^ (N - 1) / √(1 - -y)) y :=
    fun y hy => ((F_deriv N (y := -y) (by linarith only [hy])).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
  have hg : ∀ y, HasDerivAt (fun y => bin N * y ^ N) (N * bin N * y ^ (N - 1)) y := fun y =>
    ((hasDerivAt_pow N y).const_mul _).congr_deriv (by ring)
  have hb : ∀ y, 0 ≤ y → |N * bin N * (-y) ^ (N - 1) / √(1 - -y)| ≤ N * bin N * y ^ (N - 1) := fun y hy => by
    have h1 : 1 ≤ √(1 - -y) := Real.one_le_sqrt.2 (by linarith only [hy])
    have hB := (bin_pos N).le
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hy, abs_of_nonneg (by positivity : 0 ≤ N * bin N),
      abs_of_nonneg (zero_le_one.trans h1)]
    exact div_le_self (by positivity) h1
  have h1 := mono_cmp hp (fun y hy _ => (hg y).add (hd y hy)) (fun y hy _ => by
    have := (abs_le.1 (hb y hy)).1; linarith only [this])
  have h2 := mono_cmp hp (fun y hy _ => (hg y).sub (hd y hy)) (fun y hy _ => by
    have := (abs_le.1 (hb y hy)).2; linarith only [this])
  have hF : √(1 + 0) * ps N 0 = 1 := by simpa using F_zero hN
  simp only [Pi.add_apply, Pi.sub_apply, neg_zero, sub_neg_eq_add, hF, zero_pow hN.ne', mul_zero] at h1 h2
  exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩

/-- **The remainder for `0 ≤ y < 1`.** -/
theorem sqrt_ser_pos {N : ℕ} (hN : 0 < N) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    0 ≤ 1 - √(1 - y) * ps N y ∧ 1 - √(1 - y) * ps N y ≤ bin N * y ^ N / √(1 - y) := by
  have hp : 0 < 1 - y := sub_pos.2 h1
  have hs := Real.sqrt_pos.2 hp
  have hB := (bin_pos N).le
  have hg : ∀ z, HasDerivAt (fun z => bin N * z ^ N / √(1 - y)) (N * bin N * z ^ (N - 1) / √(1 - y)) z := fun z =>
    (((hasDerivAt_pow N z).const_mul _).div_const _).congr_deriv (by ring)
  have k1 := mono_cmp h0 (fun z _ hz => (F_deriv N (hz.trans_lt h1)).neg) (fun z hz _ => by
    rw [neg_div, neg_neg]; positivity)
  have k2 := mono_cmp h0 (fun z _ hz => (hg z).add (F_deriv N (hz.trans_lt h1))) (fun z hz hz1 => by
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
    exact div_le_div_of_nonneg_left (by positivity) hs (Real.sqrt_le_sqrt (by linarith only [hz1])))
  have hF := F_zero hN
  simp only [Pi.add_apply, Pi.neg_apply, hF, zero_pow hN.ne', mul_zero, zero_div] at k1 k2
  exact ⟨by linarith only [k1], by linarith only [k2]⟩

/-! ## Gaussian moments -/

/-- `∫₀^∞ u^(2k)·e^(-u²/2) du`. -/
noncomputable def gM (k : ℕ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))

theorem gM_int (k : ℕ) : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(u ^ 2 / 2))) (Set.Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := k)
    (by linarith only [Nat.cast_nonneg (α := ℝ) k])).integrableOn (s := Set.Ioi 0)
  refine h.congr (.of_forall fun u => ?_)
  simp only
  rw [Real.rpow_natCast]; congr 2; ring

theorem gM_zero : gM 0 = √(Real.pi / 2) := by
  have h := integral_gaussian_Ioi (1 / 2)
  have e : gM 0 = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * x ^ 2) := by
    rw [gM]; exact integral_congr_ae (.of_forall fun u => by simp only [mul_zero, pow_zero, one_mul]; congr 1; ring)
  rw [e, h, show Real.pi / (1 / 2) = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

theorem gM_succ (k : ℕ) : gM (k + 1) = gM k * (2 * k + 1) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u ^ (2 * k + 1) * Real.exp (-(u ^ 2 / 2)))
      ((2 * k + 1) * (u ^ (2 * k) * Real.exp (-(u ^ 2 / 2))) - u ^ (2 * (k + 1)) * Real.exp (-(u ^ 2 / 2))) u := fun u => by
    refine ((hasDerivAt_pow (2 * k + 1) u).mul (((hasDerivAt_pow 2 u).div_const 2).neg.exp)).congr_deriv ?_
    rw [Nat.add_sub_cancel]; simp only [Pi.neg_apply]; push_cast; ring
  have i1 := (gM_int (2 * k)).const_mul (2 * k + 1 : ℝ)
  have i2 := i1.sub (gM_int (2 * (k + 1)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => hd u) i2
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun u _ => hd u) i2 (gM_int (2 * k + 1)))
  rw [integral_sub i1 (gM_int (2 * (k + 1))), integral_const_mul, ← gM, ← gM] at h
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul, sub_zero] at h
  linarith only [h]

/-- **The moments.** -/
theorem gM_eq (k : ℕ) : gM k = √(Real.pi / 2) * dfac k := by
  induction k with
  | zero => rw [gM_zero, dfac, mul_one]
  | succ k ih => rw [gM_succ, ih, dfac, mul_assoc]

end Mathri.Special.SqrtSer
