/-
The parts of `Π` in the first quadrant, on the reals, as the program computes them: the sign of `X` (`incX_nn`, `incX_np`), and
`Π = T - X` with the `T` of `telA` (`T_atan`) and of `telL` (`T_log`).
-/
module

public import Mathri.Special.Ellint3.F32.Value
public import Mathri.Special.Ellint3.F64.QOk
public import Mathri.Special.Ellint3.F64.Pole
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real _root_.Real
open Mathri.Special.Ellint3.F32 (In0 tR bR piT)

variable {ν m r N : ℝ}

theorem incX_nn (h : Ang m r) (N0 : 0 ≤ N) (N1 : N < 1) : 0 ≤ incX N m r :=
  intervalIntegral.integral_nonneg h.p0 fun θ _ => by
    have : 0 < 1 - N * sin θ ^ 2 := by linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) N0, N1]
    positivity

theorem incX_np (h : Ang m r) (N0 : N ≤ 0) : incX N m r ≤ 0 := by
  refine neg_nonneg.1 ?_
  unfold incX
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg h.p0 fun θ _ => ?_
  have : 0 < 1 - N * sin θ ^ 2 := by linarith only [mul_nonneg (neg_nonneg.2 N0) (sq_nonneg (sin θ))]
  rw [show -(N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) = -N * sin θ ^ 2 * ((1 - N * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ by ring]
  exact mul_nonneg (mul_nonneg (neg_nonneg.2 N0) (sq_nonneg _)) (by positivity)

private theorem b_eq {K σ s : ℝ} (hK : 0 ≤ K) (s0 : 0 ≤ s) (hs : σ = s ^ 2) : √(K * σ) = √K * s := by
  rw [hs, Real.sqrt_mul hK, Real.sqrt_sq s0]

/-- `ν < 1`. -/
theorem T_atan (h : In0 m r) (n0 : ν ≠ 0) (n1 : ν < 1) (hN : m / ν < 1) (es : √(sin r ^ 2) = sin r) (ec : √(1 - sin r ^ 2) = cos r) :
    arctan (√((1 - ν) * (1 - m / ν)) * √(sin r ^ 2) / (√(1 - m * sin r ^ 2) * √(1 - sin r ^ 2))) / √((1 - ν) * (1 - m / ν)) = incP ν m r + incX (m / ν) m r := by
  have hw : 1 - ν * sin r ^ 2 ≠ 0 := by
    have a := sin_sq_le_one r
    rcases le_total 0 ν with k | k
    · have := mul_le_mul_of_nonneg_left a k; intro q; linarith only [this, n1, q]
    · have := mul_nonneg (neg_nonneg.2 k) (sq_nonneg (sin r)); intro q; linarith only [this, q]
  have K0 : 0 < (1 - ν) * (1 - m / ν) := mul_pos (by linarith only [n1]) (by linarith only [hN])
  have k0 := Real.sqrt_pos.2 K0
  have s0 := h.S0
  rw [piT h n0 hN hw, sub_add_cancel, es, ec]
  unfold tR
  rw [ite_eq_left n1]
  have e : bR ν m (sin r ^ 2) = √((1 - ν) * (1 - m / ν)) * sin r := by
    unfold bR
    rw [show (ν - 1) * (1 - m / ν) = -((1 - ν) * (1 - m / ν)) by ring, abs_neg, abs_of_pos K0, b_eq K0.le s0.le rfl]
  rw [e]
  change _ = sin r * (arctan (_ / (√(1 - m * sin r ^ 2) * cos r)) / _)
  field_simp

/-- `1 < ν`. -/
theorem T_log (h : In0 m r) (g : Geo ν m (sin r ^ 2)) (hw : 1 - ν * sin r ^ 2 ≠ 0) (es : √(sin r ^ 2) = sin r) (ec : √(1 - sin r ^ 2) = cos r) :
    lamP ν m (sin r ^ 2) / √((ν - 1) * (1 - m / ν)) = incP ν m r + incX (m / ν) m r := by
  obtain ⟨a, b, c, -⟩ := g.base
  obtain ⟨D0, Y0, -, -, -, q⟩ := g.pos
  have n1 := g.v1
  have K0 : 0 < (ν - 1) * (1 - m / ν) := mul_pos (by linarith only [n1]) c
  have k0 := Real.sqrt_pos.2 K0
  have s0 := h.S0
  rw [piT h (one_pos.trans n1).ne' (by linarith only [c]) hw, sub_add_cancel]
  unfold tR
  rw [ite_eq_right n1.not_gt, ite_eq_right n1.ne']
  have e : bR ν m (sin r ^ 2) = gY' ν m (sin r ^ 2) := by
    unfold bR gY'
    rw [abs_of_pos K0, es, b_eq K0.le s0.le rfl]
  have e' : dl m r * cos r = gD' m (sin r ^ 2) := by unfold gD'; rw [ec]; rfl
  have P0 : gD' m (sin r ^ 2) ^ 2 - gY' ν m (sin r ^ 2) ^ 2 ≠ 0 := by
    have y0 := mul_le_mul_of_nonneg_left (sin_sq_le_one r) a.le
    rw [q]; exact mul_ne_zero hw (by intro z; linarith only [z, y0, c])
  rw [e, e']
  have Pa := abs_pos.2 P0
  have eY : gY' ν m (sin r ^ 2) = √((ν - 1) * (1 - m / ν)) * sin r := by unfold gY'; rw [es]
  have id : 1 + 2 * min (gY' ν m (sin r ^ 2)) (gD' m (sin r ^ 2)) * (max (gY' ν m (sin r ^ 2)) (gD' m (sin r ^ 2)) + min (gY' ν m (sin r ^ 2)) (gD' m (sin r ^ 2))) /
      |gD' m (sin r ^ 2) ^ 2 - gY' ν m (sin r ^ 2) ^ 2| = (gD' m (sin r ^ 2) + gY' ν m (sin r ^ 2)) * (gD' m (sin r ^ 2) + gY' ν m (sin r ^ 2)) /
      |gD' m (sin r ^ 2) ^ 2 - gY' ν m (sin r ^ 2) ^ 2| := by
    rw [eq_div_iff Pa.ne', add_mul, div_mul_cancel₀ _ Pa.ne', one_mul]
    generalize gD' m (sin r ^ 2) = D at *
    generalize gY' ν m (sin r ^ 2) = Y at *
    rcases le_total Y D with k | k
    · rw [min_eq_left k, max_eq_right k, abs_of_nonneg (by nlinarith only [k, D0, Y0])]; ring
    · rw [min_eq_right k, max_eq_left k, abs_of_nonpos (by nlinarith only [k, D0, Y0])]; ring
  unfold tL
  rw [id, eY]
  unfold lamP
  rw [eY]
  field_simp

end Mathri.Special.Ellint3.F64
