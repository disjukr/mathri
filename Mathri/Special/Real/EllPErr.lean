/-
**Sizes of the parts of `Π(n, φ)`**, `0 < φ < π/2`, for the error of `ellint_3`: with `N = m/n`,

- where `n² ≤ m`: `F(φ)` and `X(n, φ)` are at most `2Π` (`parts_dir`);
- elsewhere, before the pole: `|X(N, φ)| ≤ Π` (`parts_X`), and `|N| sin³φ ≤ 2Π` for `n ≤ 1` (`parts_N`);
- for `n > 1`, on both sides of the pole: `N sin³φ ≤ sin φ/(|1 - n sin²φ|·Δ)` (`parts_G`).
-/
module

public import Mathri.Special.Real.EllPCond
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Filter Topology

variable {n N m φ p L : ℝ}

/-- Below `φ`, before the pole. -/
private theorem x_le (h : Ang m φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) : 0 ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ sin φ ^ 2 ∧ sin θ ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, (sin_le_of h0 h1 h.p1).2, sin_sq_le_one θ⟩

private theorem w_ge {x σ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ σ) : min 1 (1 - n * σ) ≤ 1 - n * x := by
  rcases le_total 0 n with k | k
  · exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left x1 k])
  · exact (min_le_left _ _).trans (by linarith only [mul_nonneg (neg_nonneg.2 k) x0])

/-- `Π` is the integral. -/
theorem incP_int (h : Ang m φ) (hb : n * sin φ ^ 2 < 1) :
    incP n m φ = ∫ θ in (0 : ℝ)..φ, piI n m θ ∧ IntervalIntegrable (piI n m) MeasureTheory.volume 0 φ ∧
      Tendsto (cutP n m φ) (𝓝[>] 0) (𝓝 (incP n m φ)) := by
  have δ : 0 < min 1 (1 - n * sin φ ^ 2) := lt_min one_pos (by linarith only [hb])
  have k : ∀ θ ∈ Set.uIcc 0 φ, min 1 (1 - n * sin φ ^ 2) ≤ 1 - n * sin θ ^ 2 := fun θ ht => by
    rw [Set.uIcc_of_le h.p0] at ht
    have := x_le h ht.1 ht.2
    exact w_ge this.1 this.2.1
  refine ⟨incP_reg δ k, ?_, by rw [incP_reg δ k]; exact cutP_reg δ k⟩
  refine ContinuousOn.intervalIntegrable ?_
  exact ContinuousOn.inv₀ (by fun_prop) fun θ ht => by
    have a := k θ ht
    rw [Set.uIcc_of_le h.p0] at ht
    exact (mul_pos (δ.trans_le a) (Real.sqrt_pos.2 (h.sub ht.1 ht.2).d)).ne'

/-- The integrand is at least `1/(1 + a sin²φ)`. -/
theorem incP_ge {a : ℝ} (h : Ang m φ) (hb : n * sin φ ^ 2 < 1) (a0 : 0 ≤ a) (ha : -n ≤ a) : sin φ / (1 + a * sin φ ^ 2) ≤ incP n m φ := by
  obtain ⟨e, i, -⟩ := incP_int h hb
  have δ : 0 < min 1 (1 - n * sin φ ^ 2) := lt_min one_pos (by linarith only [hb])
  have c0 : 0 < 1 + a * sin φ ^ 2 := by positivity
  have := integral_mono_on h.p0 (intervalIntegrable_const (c := (1 + a * sin φ ^ 2)⁻¹)) i fun θ ht => by
    obtain ⟨x0, x1, -⟩ := x_le h ht.1 ht.2
    have d := (h.sub ht.1 ht.2).d
    have w := δ.trans_le (w_ge x0 x1)
    refine inv_anti₀ (mul_pos w (Real.sqrt_pos.2 d)) ?_
    have q : √(1 - m * sin θ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 x0])
    refine (mul_le_of_le_one_right w.le q).trans ?_
    have t1 := mul_le_mul_of_nonneg_right ha x0
    have t2 := mul_le_mul_of_nonneg_left x1 a0
    linarith only [t1, t2]
  rw [integral_const, smul_eq_mul, sub_zero, ← e] at this
  refine le_trans ?_ this
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.sin_le h.p0) c0.le

theorem incP_nn (h : Ang m φ) (hb : n * sin φ ^ 2 < 1) : 0 ≤ incP n m φ :=
  le_trans (div_nonneg (sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])) (by positivity))
    (incP_ge h hb (abs_nonneg n) (neg_le_abs n))

/-- `X(N, φ)` against `Π(n, φ)`, by the integrands. -/
private theorem X_le (h : Ang m φ) (hb : n * sin φ ^ 2 < 1) (hN : N < 1)
    (k : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → n * x < 1 → |N| * x * (1 - n * x) ≤ 1 - N * x) : |incX N m φ| ≤ incP n m φ := by
  obtain ⟨e, i, -⟩ := incP_int h hb
  have δ : 0 < min 1 (1 - n * sin φ ^ 2) := lt_min one_pos (by linarith only [hb])
  rw [e]
  refine (abs_integral_le_integral_abs h.p0).trans (integral_mono_on h.p0 (incX_integrable hN h).abs i fun θ ht => ?_)
  obtain ⟨x0, x1, x2⟩ := x_le h ht.1 ht.2
  have d := Real.sqrt_pos.2 (h.sub ht.1 ht.2).d
  have w := δ.trans_le (w_ge x0 x1)
  have v : 0 < 1 - N * sin θ ^ 2 := by
    rcases le_total 0 N with q | q
    · linarith only [mul_le_mul_of_nonneg_left x2 q, hN]
    · linarith only [mul_nonneg (neg_nonneg.2 q) x0]
  have := k _ x0 x2 (by linarith only [w])
  unfold piI
  rw [abs_mul, abs_mul, abs_of_nonneg x0, abs_inv, abs_mul, abs_of_pos v, abs_of_pos d, mul_inv, mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 d).le
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ v w, one_mul]
  exact this

/-- **`n² ≤ m`.** -/
theorem parts_dir (h : Ang m φ) (hn : n < 1) (hnm : n ^ 2 ≤ m) : |incX n m φ| ≤ incP n m φ ∧ incF m φ ≤ 2 * incP n m φ ∧ 0 ≤ incF m φ := by
  have n1 : |n| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith only [hnm, h.m1])
  have hb : n * sin φ ^ 2 < 1 := by
    have a := sin_sq_le_one φ
    rcases le_total 0 n with q | q
    · linarith only [mul_le_mul_of_nonneg_left a q, hn]
    · linarith only [mul_nonneg (neg_nonneg.2 q) (sq_nonneg (sin φ))]
  have a := X_le h hb hn fun x x0 x1 w => by
    have := mul_le_mul n1 x1 x0 zero_le_one
    exact (mul_le_mul_of_nonneg_right this (by linarith only [w])).trans (by linarith only)
  have e := incP_F hn h
  refine ⟨a, by linarith only [neg_abs_le (incX n m φ), a, e], ?_⟩
  exact integral_nonneg h.p0 fun θ _ => by positivity

/-- **`X(m/n, φ)`**, before the pole. -/
theorem parts_X (h : Ang m φ) (hb : n * sin φ ^ 2 < 1) (n0 : n ≠ 0) (hN : m / n < 1) (hnm : m ≤ n ^ 2) : |incX (m / n) m φ| ≤ incP n m φ := by
  refine X_le h hb hN fun x x0 x1 w => ?_
  have hx : m * (x * x) ≤ 1 := (mul_le_mul h.m1 (mul_le_mul x1 x1 x0 zero_le_one) (by positivity) zero_le_one).trans (by norm_num)
  rcases lt_or_gt_of_ne n0 with q | q
  · rw [abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos h.m0 q.le)]
    have : m / n * x * (n * x) = m * (x * x) := by field_simp
    linarith only [this, hx]
  · have q1 : m / n ≤ n := by rw [div_le_iff₀ q]; linarith only [hnm]
    have q0 : 0 ≤ m / n := div_nonneg h.m0 q.le
    rw [abs_of_nonneg q0]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q1 x0) (by linarith only [w] : 0 ≤ 2 - n * x)
    nlinarith only [this, sq_nonneg (1 - n * x)]

/-- **`|N| sin³φ`** for `n ≤ 1`. -/
theorem parts_N (h : Ang m φ) (hb : n * sin φ ^ 2 < 1) (n0 : n ≠ 0) (n1 : n ≤ 1) (hnm : m ≤ n ^ 2) : |m / n| * sin φ ^ 2 * sin φ ≤ 2 * incP n m φ := by
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])
  have σ1 := sin_sq_le_one φ
  have σ0 := sq_nonneg (sin φ)
  rcases lt_or_gt_of_ne n0 with q | q
  · have a := incP_ge (a := -n) h hb (by linarith only [q]) le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a zero_le_two)
    generalize ha : -n = b at *
    have b0 : 0 < b := by linarith only [ha, q]
    rw [show n = -b by linarith only [ha]] at hnm ⊢
    rw [neg_sq] at hnm
    have mb : m ≤ b := by
      rcases le_total b 1 with t | t
      · nlinarith only [hnm, t, b0]
      · exact h.m1.trans t
    rw [div_neg, abs_neg, abs_of_nonneg (div_nonneg h.m0 b0.le), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    generalize sin φ ^ 2 = σ at *
    have e : m / b * σ * (1 + b * σ) = m / b * σ + m * (σ * σ) := by field_simp
    have t1 : m / b * σ ≤ 1 := (mul_le_mul ((div_le_one b0).2 mb) σ1 σ0 zero_le_one).trans (by norm_num)
    have t2 : m * (σ * σ) ≤ 1 := (mul_le_mul h.m1 (mul_le_mul σ1 σ1 σ0 zero_le_one) (by positivity) zero_le_one).trans (by norm_num)
    have := mul_le_mul_of_nonneg_right (by linarith only [e, t1, t2] : m / b * σ * (1 + b * σ) ≤ 2) s0
    linarith only [this]
  · have a := incP_ge (a := 0) h hb le_rfl (by linarith only [q])
    rw [zero_mul, add_zero, div_one] at a
    have q1 : m / n ≤ 1 := (div_le_one q).2 (by nlinarith only [hnm, n1, q])
    have q0 : 0 ≤ m / n := div_nonneg h.m0 q.le
    rw [abs_of_nonneg q0]
    have t := mul_le_mul_of_nonneg_right ((mul_le_mul q1 σ1 σ0 zero_le_one).trans (one_mul 1).le) s0
    linarith only [t, a, s0]

/-- **`N sin³φ`** for `n > 1`. -/
theorem parts_G (h : Ang m φ) (n1 : 1 < n) (hw : 1 - n * sin φ ^ 2 ≠ 0) :
    m / n * sin φ ^ 2 * sin φ ≤ sin φ / (|1 - n * sin φ ^ 2| * dl m φ) := by
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])
  have σ1 := sin_sq_le_one φ
  have σ0 := sq_nonneg (sin φ)
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 h.d
  have D1 : dl m φ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 σ0])
  have q : 0 < n := by linarith only [n1]
  rw [le_div_iff₀ (mul_pos (abs_pos.2 hw) D0)]
  generalize sin φ ^ 2 = σ at *
  have q0 : 0 ≤ m / n * σ := mul_nonneg (div_nonneg h.m0 q.le) σ0
  have w : m / n * σ * |1 - n * σ| ≤ 1 := by
    rcases le_total 0 (1 - n * σ) with t | t
    · rw [abs_of_nonneg t]
      have a : m / n * σ ≤ 1 := (mul_le_mul ((div_le_one q).2 (h.m1.trans n1.le)) σ1 σ0 zero_le_one).trans (by norm_num)
      exact (mul_le_mul a (show 1 - n * σ ≤ 1 by linarith only [mul_nonneg q.le σ0]) t zero_le_one).trans (by norm_num)
    · rw [abs_of_nonpos t]
      have e : m / n * σ * (n * σ) = m * (σ * σ) := by field_simp
      have t2 : m * (σ * σ) ≤ 1 := (mul_le_mul h.m1 (mul_le_mul σ1 σ1 σ0 zero_le_one) (by positivity) zero_le_one).trans (by norm_num)
      linarith only [e, t2, q0]
  have w' := (mul_le_mul w D1 D0.le zero_le_one).trans (one_mul 1).le
  have := mul_le_mul_of_nonneg_right w' s0
  linarith only [this]

end Mathri.Real
