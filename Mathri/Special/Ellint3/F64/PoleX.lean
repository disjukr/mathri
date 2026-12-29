/-
`X ≤ 0.736 T` for `1 < ν` where `cos φ` is not small (`X_le_T`): there the errors of `T` and `X` are paid by `Π = T - X`.
-/
module

public import Mathri.Special.Ellint3.F64.PoleReal
public import Mathri.Special.Real.EllPErr
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real _root_.Real

variable {ν m φ : ℝ}

/-- `X ≤ N sin³φ/(2 cos φ y₀ Δ)`. -/
theorem X_up {N : ℝ} (h : Ang m φ) (N0 : 0 ≤ N) (N1 : N < 1) (c0 : 0 < cos φ) :
    incX N m φ * (2 * cos φ * ((1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2))) ≤ N * sin φ ^ 3 := by
  have V0 := Real.sqrt_pos.2 h.d
  have s1 := sin_sq_le_one φ
  have y0 : 0 < 1 - N * sin φ ^ 2 := by linarith only [mul_le_mul_of_nonneg_left s1 N0, N1]
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])
  have i : incX N m φ ≤ ∫ θ in (0 : ℝ)..φ, N * ((1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2))⁻¹ * sin θ ^ 2 := by
    refine intervalIntegral.integral_mono_on h.p0 (incX_integrable N1 h) (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ ht => ?_
    have x1 := (sin_le_of ht.1 ht.2 h.p1).2
    have a := mul_le_mul_of_nonneg_left x1 N0
    have b := mul_le_mul_of_nonneg_left x1 h.m0
    have r := Real.sqrt_le_sqrt (show 1 - m * sin φ ^ 2 ≤ 1 - m * sin θ ^ 2 by linarith only [b])
    have := inv_anti₀ (mul_pos y0 V0) (mul_le_mul (show 1 - N * sin φ ^ 2 ≤ 1 - N * sin θ ^ 2 by linarith only [a]) r V0.le (by linarith only [a, y0]))
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg N0 (sq_nonneg _))).trans (le_of_eq (by ring))
  rw [intervalIntegral.integral_const_mul, integral_sin_sq, sin_zero] at i
  have t : φ * cos φ ≤ sin φ := by
    rcases h.p0.eq_or_lt with e | e
    · rw [← e]; simp
    · have := (Real.lt_tan e (by
        refine lt_of_le_of_ne h.p1 fun g => ?_
        rw [g, cos_pi_div_two] at c0; exact lt_irrefl _ c0)).le
      rwa [tan_eq_sin_div_cos, le_div_iff₀ c0] at this
  have P := mul_pos y0 V0
  have := mul_le_mul_of_nonneg_right i (show 0 ≤ 2 * cos φ * ((1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2)) by positivity)
  refine this.trans ?_
  have e : N * ((1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2))⁻¹ * ((0 * cos 0 - sin φ * cos φ + φ - 0) / 2) * (2 * cos φ * ((1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2))) =
      N * (φ * cos φ - sin φ * cos φ ^ 2) := by
    generalize (1 - N * sin φ ^ 2) * √(1 - m * sin φ ^ 2) = P at *
    have := P.ne'
    field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ N0
  rw [cos_sq']; linarith only [t]

/-- `X √K ≤ 0.736 q`, `q` the quotient of the logarithm. -/
theorem X_le_T (h : Geo ν m (sin φ ^ 2)) (ha : Ang m φ) (s0 : 0 < sin φ) (hc : 68 / 100 ≤ cos φ) :
    incX (m / ν) m φ * √((ν - 1) * (1 - m / ν)) ≤
      736 / 1000 * (min (gD' m (sin φ ^ 2)) (gY' ν m (sin φ ^ 2)) / max (gD' m (sin φ ^ 2)) (gY' ν m (sin φ ^ 2))) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, q1, q2, -⟩ := h.pos
  have c0 : 0 < cos φ := by linarith only [hc]
  have y0 : 0 < 1 - m / ν * sin φ ^ 2 := f.trans_le (d.trans e)
  have u := X_up ha a.le (b.trans h.m1) c0
  have cc : 1 - sin φ ^ 2 = cos φ ^ 2 := (cos_sq' φ).symm
  have eD : gD' m (sin φ ^ 2) = √(1 - m * sin φ ^ 2) * cos φ := by unfold gD'; rw [cc, Real.sqrt_sq c0.le]
  have eY : gY' ν m (sin φ ^ 2) = √((ν - 1) * (1 - m / ν)) * sin φ := by unfold gY'; rw [Real.sqrt_sq s0.le]
  have V2 : √(1 - m * sin φ ^ 2) * √(1 - m * sin φ ^ 2) = 1 - m * sin φ ^ 2 := Real.mul_self_sqrt (f.le.trans d)
  have k0 : 0 < √((ν - 1) * (1 - m / ν)) := Real.sqrt_pos.2 (mul_pos (sub_pos.2 h.v1) c)
  have k2 : √((ν - 1) * (1 - m / ν)) * √((ν - 1) * (1 - m / ν)) = (ν - 1) * (1 - m / ν) := Real.mul_self_sqrt (mul_pos (sub_pos.2 h.v1) c).le
  have C2 : 4624 / 10000 ≤ cos φ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc 2)
  have S2 : sin φ ^ 2 ≤ 5376 / 10000 := by linarith only [C2, cc]
  have S20 := sq_nonneg (sin φ)
  rw [cc] at d
  rw [eD, eY]
  have NK : m / ν * ((ν - 1) * (1 - m / ν)) ≤ 1 - m / ν * sin φ ^ 2 := by
    have t : m / ν * (ν - 1) ≤ 1 := by
      have : ν ≠ 0 := (one_pos.trans h.v1).ne'
      rw [show m / ν * (ν - 1) = m - m / ν by field_simp]; linarith only [a, h.m1]
    have t2 := mul_le_mul_of_nonneg_right t c.le
    have t3 := mul_le_mul_of_nonneg_left (sin_sq_le_one φ) a.le
    linarith only [t2, t3]
  rw [← k2] at NK
  have N1 := (b.trans h.m1).le
  have y1 : cos φ ^ 2 ≤ 1 - m / ν * sin φ ^ 2 := d.trans e
  clear eD eY k2 q1 q2 D0 Y0 h ha cc e g f hc
  generalize incX (m / ν) m φ = X at *
  generalize √((ν - 1) * (1 - m / ν)) = K at *
  rw [← V2] at d
  generalize √(1 - m * sin φ ^ 2) = V at *
  generalize m / ν = N at *
  generalize 1 - N * sin φ ^ 2 = y at *
  generalize sin φ = s at *
  generalize cos φ = C at *
  have P : 0 < 2 * C * (y * V) := by positivity
  refine le_of_mul_le_mul_right ?_ P
  rcases le_total (V * C) (K * s) with q | q
  · rw [min_eq_left q, max_eq_right q]
    refine le_of_mul_le_mul_right ?_ (mul_pos k0 s0)
    rw [show 736 / 1000 * (V * C / (K * s)) * (2 * C * (y * V)) * (K * s) = 1472 / 1000 * (V * V * C ^ 2 * y) by
      have := k0.ne'; have := s0.ne'; field_simp; ring]
    have a1 := mul_le_mul_of_nonneg_right u (mul_nonneg (mul_self_nonneg K) s0.le)
    have a2 := mul_le_mul_of_nonneg_right NK (sq_nonneg (s ^ 2))
    have a3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S20 S2 2) y0.le
    have a4 : (4624 / 10000 * (4624 / 10000) : ℝ) ≤ V * V * C ^ 2 := mul_le_mul (C2.trans d) C2 (by norm_num) (mul_self_nonneg V)
    have a5 := mul_le_mul_of_nonneg_right a4 y0.le
    norm_num at a3 a5
    linarith only [a1, a2, a3, a5, y0]
  · rw [min_eq_right q, max_eq_left q]
    rw [show 736 / 1000 * (K * s / (V * C)) * (2 * C * (y * V)) = K * s * (1472 / 1000 * y) by
      have := V0.ne'; have := c0.ne'; field_simp; ring]
    have a1 := mul_le_mul_of_nonneg_right u k0.le
    have a2 := mul_le_mul_of_nonneg_right N1 S20
    have a3 := mul_le_mul_of_nonneg_left (show N * s ^ 2 ≤ 1472 / 1000 * y by linarith only [a2, S2, y1, C2]) (mul_pos k0 s0).le
    linarith only [a1, a3]

end Mathri.Special.Ellint3.F64
