/-
`x·log(x/y)` and `x·log(x/y) - x + y` on the reals: their series in `w = (x - y)/x` (`ser_kl`), their sizes
near `x = y` (`near_kl`), and the cancellation of `x·log(x/y)` against `x - y` away from it (`far_kl`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.RelEntr

/-- `(-log(1 - w) - w)/w²` to the power `n - 1` of `w`. -/
noncomputable def ser (n : ℕ) (w : ℝ) : ℝ := ∑ i ∈ Finset.range n, w ^ i / (i + 2)

/-- `log(x/y)` by `w = (x - y)/x`. -/
theorem log_w {x y : ℝ} (hx : 0 < x) : Real.log (x / y) = -Real.log (1 - (x - y) / x) := by
  rw [← Real.log_inv]; congr 1; field_simp; ring_nf

/-- **The series**: `x·log(x/y) - (x - y) ≈ d·w·ser n w`, `d = x - y`, `w = d/x`. -/
theorem ser_kl {x y : ℝ} (hx : 0 < x) (h : |(x - y) / x| ≤ 1 / 15) (n : ℕ) :
    |x * Real.log (x / y) - (x - y) - (x - y) * ((x - y) / x) * ser n ((x - y) / x)| ≤
      (x - y) * ((x - y) / x) * (|(x - y) / x| ^ n * (15 / 14)) := by
  rw [log_w hx]
  have hd : x - y = x * ((x - y) / x) := by field_simp
  generalize hw : (x - y) / x = w at *
  rw [hd]
  have hs := Real.abs_log_sub_add_sum_range_le (x := w) (by linarith only [h]) (n + 1)
  have e : x * -Real.log (1 - w) - x * w - x * w * w * ser n w =
      -x * ((∑ i ∈ Finset.range (n + 1), w ^ (i + 1) / (i + 1)) + Real.log (1 - w)) := by
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range n, w ^ (i + 1 + 1) / ((i + 1 : ℕ) + 1 : ℝ) = w * w * ser n w := by
      rw [ser, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]; ring
    rw [this]; push_cast; ring
  rw [e, abs_mul, abs_neg, abs_of_pos hx]
  refine (mul_le_mul_of_nonneg_left hs hx.le).trans ?_
  have h0 := abs_nonneg w
  have e2 : x * w * w * (|w| ^ n * (15 / 14)) = x * (|w| ^ (n + 1 + 1) * (15 / 14)) := by
    rw [pow_succ, pow_succ, show x * w * w = x * (w * w) by ring, ← abs_mul_abs_self w]; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ hx.le
  rw [div_le_iff₀ (by linarith only [h])]
  have := mul_le_mul_of_nonneg_left (show (14 : ℝ) / 15 ≤ 1 - |w| by linarith only [h])
    (by positivity : 0 ≤ |w| ^ (n + 1 + 1) * (15 / 14))
  linarith only [this]

/-- The size of `kl_div` near `x = y`: `(x - y)²/x` times between `9/20` and `11/20`. -/
theorem near_kl {x y : ℝ} (hx : 0 < x) (h : |(x - y) / x| ≤ 1 / 15) :
    9 / 20 * ((x - y) * ((x - y) / x)) ≤ x * Real.log (x / y) - (x - y) ∧
      x * Real.log (x / y) - (x - y) ≤ 11 / 20 * ((x - y) * ((x - y) / x)) := by
  have hs := abs_le.1 (ser_kl hx h 2)
  have hP : 0 ≤ (x - y) * ((x - y) / x) := by
    rw [show (x - y) * ((x - y) / x) = (x - y) * (x - y) / x by ring]
    exact div_nonneg (mul_self_nonneg _) hx.le
  generalize (x - y) * ((x - y) / x) = P at *
  generalize (x - y) / x = w at *
  simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  obtain ⟨w1, w2⟩ := abs_le.1 h
  have w3 : w ^ 2 ≤ 1 / 225 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  have k1 := mul_le_mul_of_nonneg_left w1 hP
  have k2 := mul_le_mul_of_nonneg_left w2 hP
  have k3 := mul_le_mul_of_nonneg_left w3 hP
  constructor <;> linarith only [hs.1, hs.2, k1, k2, k3, hP]

/-- `log(1 + u) ≤ u(u + 2)/(2(u + 1))`. -/
private theorem log_le_mid {u : ℝ} (hu : 0 ≤ u) :
    2 * (u + 1) * Real.log (1 + u) ≤ u * (u + 2) := by
  have hp : 0 < 1 + u := by linarith only [hu]
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg (by linarith only [hu] : 1 ≤ 1 + u))
  rw [Real.sinh_log hp] at h
  have := mul_le_mul_of_nonneg_left h (by linarith only [hu] : 0 ≤ 2 * (u + 1))
  refine this.trans (le_of_eq ?_)
  field_simp; ring

/-- `v + v²/2 ≤ -log(1 - v)`. -/
private theorem log_ge_two {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) : v + v ^ 2 / 2 ≤ -Real.log (1 - v) := by
  have hs := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := v) (by rwa [abs_of_nonneg h0]))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  linarith only [hs]

/-- **The cancellation away from `x = y`** is by a factor `1 + 2K` at most where `x ≤ K·|x - y|`. -/
theorem far_kl {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 0 < K) (h : x ≤ K * |x - y|) :
    x * |Real.log (x / y)| ≤ (1 + 2 * K) * (x * Real.log (x / y) - (x - y)) := by
  rcases le_total x y with hxy | hxy
  · -- `y = x(1 + u)`
    obtain ⟨u, rfl⟩ : ∃ u, y = x * (1 + u) := ⟨y / x - 1, by field_simp; ring⟩
    have hu : 0 ≤ u := by
      by_contra hc
      have := mul_neg_of_pos_of_neg hx (not_le.1 hc)
      linarith only [this, hxy]
    have hl : Real.log (x / (x * (1 + u))) = -Real.log (1 + u) := by
      rw [← Real.log_inv]; congr 1; field_simp
    have l0 := Real.log_nonneg (by linarith only [hu] : 1 ≤ 1 + u)
    rw [hl, abs_neg, abs_of_nonneg l0]
    rw [show x - x * (1 + u) = -(x * u) by ring, abs_neg, abs_of_nonneg (mul_nonneg hx.le hu)] at h
    have hKu : 1 ≤ K * u := le_of_mul_le_mul_left (by linarith only [h]) hx
    have hm := log_le_mid hu
    -- `(2 + 2K)·log(1 + u) ≤ (1 + 2K)·u`
    have key : (2 + 2 * K) * Real.log (1 + u) ≤ (1 + 2 * K) * u := by
      have p : 0 < 2 * (u + 1) := by linarith only [hu]
      refine le_of_mul_le_mul_left ?_ p
      have a := mul_le_mul_of_nonneg_left hm (by linarith only [hK] : 0 ≤ 2 + 2 * K)
      have b := mul_nonneg hu (by linarith only [hKu] : 0 ≤ K * u - 1)
      nlinarith only [a, b]
    have := mul_le_mul_of_nonneg_left key hx.le
    linarith only [this]
  · -- `y = x(1 - v)`
    obtain ⟨v, rfl⟩ : ∃ v, y = x * (1 - v) := ⟨1 - y / x, by field_simp; ring⟩
    have hv : 0 ≤ v := by
      by_contra hc
      have := mul_neg_of_pos_of_neg hx (not_le.1 hc)
      linarith only [this, hxy]
    have hv1 : v < 1 := by have := pos_of_mul_pos_right hy hx.le; linarith only [this]
    have hp : 0 < 1 - v := by linarith only [hv1]
    have hl : Real.log (x / (x * (1 - v))) = -Real.log (1 - v) := by
      rw [← Real.log_inv]; congr 1; field_simp
    have g := log_ge_two hv hv1
    have g0 : 0 ≤ -Real.log (1 - v) := by linarith only [g, hv, sq_nonneg v]
    rw [hl, abs_of_nonneg g0]
    rw [show x - x * (1 - v) = x * v by ring, abs_of_nonneg (mul_nonneg hx.le hv)] at h
    have hKv : 1 ≤ K * v := le_of_mul_le_mul_left (by linarith only [h]) hx
    have key : (1 + 2 * K) * v ≤ 2 * K * -Real.log (1 - v) := by
      have a := mul_le_mul_of_nonneg_left g (by linarith only [hK] : 0 ≤ 2 * K)
      have b := mul_nonneg hv (by linarith only [hKv] : 0 ≤ K * v - 1)
      nlinarith only [a, b]
    have := mul_le_mul_of_nonneg_left key hx.le
    linarith only [this]

end Mathri.Special.RelEntr
