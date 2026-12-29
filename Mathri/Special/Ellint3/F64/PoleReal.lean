/-
The pole's term for `1 < ν`, the real part: how `|w| = |1 - ν sin²φ|`, `Λ` and `G = Y/(|w|Δ)` go together (`Geo`), and the sum of the errors of
the logarithm (`cmb`).
-/
module

public import Mathri.Special.Real.EllPLog
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real

/-- The errors of the logarithm in terms of `H` and `cos φ·G`. -/
theorem cmb {v L Λ g x t M : ℝ} (hG : 1 / 2 ≤ g) (hΛ : Λ ≤ 95 / 100 * g) (hx : 4145 / 10000 * x ≤ g) (hd : |L - Λ| ≤ t / 2 ^ 53)
    (ht : t ≤ 445 / 10000 * x + 203 / 10000 ∨ x ≤ 101 / 100 * g ∧ t ≤ 2855 / 10000 * x ∧ Λ ≤ 1 / 10 * g ∧ 1000 ≤ g)
    (hM : M ≤ 601 / 10000 * 2 ^ 47) (hp : |v - L| ≤ (M + 2 ^ 41 * L) / 2 ^ 100) :
    ∃ e, 0 ≤ e ∧ |v - Λ| ≤ e / 2 ^ 53 ∧ e + 19 / 100 * Λ ≤ 48 / 100 * g ∧ e + 437 / 1000 * Λ ≤ 71 / 100 * g := by
  have a := (abs_nonneg _).trans hp
  have b := (abs_nonneg _).trans hd
  have c := (abs_le.1 hd).2
  refine ⟨(M + 2 ^ 41 * L) / 2 ^ 47 + t, by linarith only [a, b], ?_, ?_, ?_⟩
  · have := abs_add_le (v - L) (L - Λ)
    rw [sub_add_sub_cancel] at this
    linarith only [this, hp, hd]
  all_goals rcases ht with ht | ⟨h1, h2, h3, h4⟩ <;> norm_num at * <;> linarith

/-- The numbers of the pole: `σ = sin²φ`. -/
structure Geo (ν m σ : ℝ) : Prop where
  m0 : 0 < m
  m1 : m < 1
  v1 : 1 < ν
  s0 : 0 < σ
  s1 : σ < 1

/-- `D`. -/
noncomputable abbrev gD' (m σ : ℝ) : ℝ := √(1 - m * σ) * √(1 - σ)
/-- `Y`. -/
noncomputable abbrev gY' (ν m σ : ℝ) : ℝ := √((ν - 1) * (1 - m / ν)) * √σ
/-- `G`. -/
noncomputable abbrev gH (ν m σ : ℝ) : ℝ := gY' ν m σ / (|1 - ν * σ| * √(1 - m * σ))

variable {ν m σ : ℝ}

theorem Geo.base (h : Geo ν m σ) : 0 < m / ν ∧ m / ν < m ∧ 0 < 1 - m / ν ∧ 1 - σ ≤ 1 - m * σ ∧ 1 - m * σ ≤ 1 - m / ν * σ ∧ 0 < 1 - σ ∧ 1 - m * σ ≤ 1 := by
  have v0 : 0 < ν := one_pos.trans h.v1
  have a := div_pos h.m0 v0
  have b : m / ν < m := div_lt_self h.m0 h.v1
  have := h.m1
  refine ⟨a, b, by linarith only [b, this], ?_, ?_, by linarith only [h.s1], by linarith only [mul_pos h.m0 h.s0]⟩
  · linarith only [mul_le_mul_of_nonneg_right h.m1.le h.s0.le]
  · linarith only [mul_le_mul_of_nonneg_right b.le h.s0.le]

theorem Geo.pos (h : Geo ν m σ) : 0 < gD' m σ ∧ 0 < gY' ν m σ ∧ 0 < √(1 - m * σ) ∧ gD' m σ ^ 2 = (1 - m * σ) * (1 - σ) ∧
    gY' ν m σ ^ 2 = (ν - 1) * (1 - m / ν) * σ ∧ gD' m σ ^ 2 - gY' ν m σ ^ 2 = (1 - ν * σ) * (1 - m / ν * σ) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  have k := mul_pos (sub_pos.2 h.v1) c
  have V : 0 < 1 - m * σ := f.trans_le d
  have q1 : gD' m σ ^ 2 = (1 - m * σ) * (1 - σ) := by rw [mul_pow, Real.sq_sqrt V.le, Real.sq_sqrt f.le]
  have q2 : gY' ν m σ ^ 2 = (ν - 1) * (1 - m / ν) * σ := by rw [mul_pow, Real.sq_sqrt k.le, Real.sq_sqrt h.s0.le]
  refine ⟨mul_pos (Real.sqrt_pos.2 V) (Real.sqrt_pos.2 f), mul_pos (Real.sqrt_pos.2 k) (Real.sqrt_pos.2 h.s0), Real.sqrt_pos.2 V, q1, q2, ?_⟩
  have : ν ≠ 0 := (one_pos.trans h.v1).ne'
  rw [q1, q2]; field_simp; ring

/-- `y₀ C ≤ 2 D² + C|w|`. -/
theorem Geo.yC (h : Geo ν m σ) : (1 - m / ν * σ) * (1 - σ) ≤ 2 * gD' m σ ^ 2 + (1 - σ) * |1 - ν * σ| := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, q1, -, q⟩ := h.pos
  have id : (1 - m / ν * σ) * (1 - σ) = gD' m σ ^ 2 + m / ν * (1 - σ) * ((1 - σ) - (1 - ν * σ)) := by
    have : ν ≠ 0 := (one_pos.trans h.v1).ne'
    rw [q1]; field_simp; ring
  have N1 : m / ν ≤ 1 := (b.trans h.m1).le
  have k1 : m / ν * (1 - σ) * (1 - σ) ≤ gD' m σ ^ 2 := by
    rw [q1]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left f.le N1).trans d) f.le
  have k2 : m / ν * (1 - σ) * -(1 - ν * σ) ≤ (1 - σ) * |1 - ν * σ| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_pos a f).le).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left f.le N1) (abs_nonneg _))
  linarith only [id, k1, k2]

/-- `cos φ·G`. -/
noncomputable abbrev gc (ν m σ : ℝ) : ℝ := √(1 - σ) * gH ν m σ

/-- `D Y/|D² - Y²|`. -/
noncomputable abbrev gR' (ν m σ : ℝ) : ℝ := gD' m σ * gY' ν m σ / |gD' m σ ^ 2 - gY' ν m σ ^ 2|

/-- `D Y/|D² - Y²| ≤ cos φ·G`. -/
theorem Geo.H_le (h : Geo ν m σ) (hw : 1 - ν * σ ≠ 0) : gR' ν m σ ≤ gc ν m σ := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, -, -, q⟩ := h.pos
  have y0 : 0 < 1 - m / ν * σ := f.trans_le (d.trans e)
  have w0 := abs_pos.2 hw
  have c0 := Real.sqrt_pos.2 f
  have V2 : √(1 - m * σ) * √(1 - m * σ) = 1 - m * σ := Real.mul_self_sqrt (f.le.trans d)
  unfold gR' gc gH
  rw [q, abs_mul, abs_of_pos y0, mul_div_assoc', div_le_div_iff₀ (mul_pos w0 y0) (mul_pos w0 V0)]
  have t : √(1 - m * σ) * √(1 - m * σ) ≤ 1 - m / ν * σ := V2.trans_le e
  have := mul_le_mul_of_nonneg_left t (mul_pos (mul_pos c0 Y0) w0).le
  linarith only [this]

theorem Geo.xY (h : Geo ν m σ) : (1 - σ) / |1 - ν * σ| * gY' ν m σ = gc ν m σ * gD' m σ := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, -, -, q⟩ := h.pos
  have c2 : √(1 - σ) * √(1 - σ) = 1 - σ := Real.mul_self_sqrt f.le
  unfold gc gH
  generalize gY' ν m σ = Y at *
  generalize |1 - ν * σ| = w at *
  rw [show √(1 - σ) * (Y / (w * √(1 - m * σ))) * gD' m σ = √(1 - σ) * √(1 - σ) / w * Y * (√(1 - m * σ) / √(1 - m * σ)) by unfold gD'; ring, c2, div_self V0.ne', mul_one]

/-- In the logarithm's arm. -/
theorem Geo.arm (h : Geo ν m σ) (hw : 1 - ν * σ ≠ 0) (hq : 4145 / 10000 * max (gD' m σ) (gY' ν m σ) ≤ min (gD' m σ) (gY' ν m σ)) :
    4145 / 10000 * ((1 - σ) / |1 - ν * σ|) ≤ gc ν m σ ∧ 1 / 2 ≤ gR' ν m σ ∧
      (2 ^ 48 ≤ (1 - σ) / |1 - ν * σ| → 1000 ≤ gR' ν m σ ∧ (1 - σ) / |1 - ν * σ| ≤ 101 / 100 * gc ν m σ) ∧
      23 / 10 ≤ (gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) / |gD' m σ ^ 2 - gY' ν m σ ^ 2| := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, q1, -, q⟩ := h.pos
  have y0 : 0 < 1 - m / ν * σ := f.trans_le (d.trans e)
  have w0 := abs_pos.2 hw
  have c0 := Real.sqrt_pos.2 f
  have hY : 4145 / 10000 * gD' m σ ≤ gY' ν m σ := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (hq.trans (min_le_right _ _))
  have hD : 4145 / 10000 * gY' ν m σ ≤ gD' m σ := (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (hq.trans (min_le_left _ _))
  have P0 : 0 < |gD' m σ ^ 2 - gY' ν m σ ^ 2| := by rw [q, abs_mul, abs_of_pos y0]; exact mul_pos w0 y0
  have G0 : 0 ≤ gc ν m σ := mul_nonneg c0.le (div_nonneg Y0.le (mul_pos w0 V0).le)
  have x0 := div_pos f w0
  have xY := h.xY
  have yC := h.yC
  have a1 := mul_le_mul_of_nonneg_left hY D0.le
  refine ⟨?_, ?_, fun hx => ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ Y0
    have := mul_le_mul_of_nonneg_left hY G0
    rw [mul_assoc, xY]
    linarith only [this]
  · unfold gR'
    rw [le_div_iff₀ P0]
    rcases abs_cases (gD' m σ ^ 2 - gY' ν m σ ^ 2) with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k]
    · nlinarith only [mul_nonneg (sub_nonneg.2 hY) D0.le, mul_nonneg (sub_nonneg.2 hY) Y0.le, D0, Y0]
    · nlinarith only [mul_nonneg (sub_nonneg.2 hD) D0.le, mul_nonneg (sub_nonneg.2 hD) Y0.le, D0, Y0]
  · have H : 1000 ≤ gR' ν m σ := by
      have hx := hx
      rw [le_div_iff₀ w0] at hx
      unfold gR'
      rw [le_div_iff₀ P0, q, abs_mul, abs_of_pos y0]
      have k3 : (1 - σ) * |1 - ν * σ| ≤ (1 - m / ν * σ) * |1 - ν * σ| := mul_le_mul_of_nonneg_right (d.trans e) w0.le
      have k4 := mul_le_mul_of_nonneg_left hx y0.le
      norm_num at k4 ⊢
      linarith only [yC, k3, k4, a1, mul_pos w0 y0]
    refine ⟨H, ?_⟩
    unfold gR' at H
    rw [le_div_iff₀ P0] at H
    have k := le_abs_self (gD' m σ ^ 2 - gY' ν m σ ^ 2)
    have DY : gD' m σ ≤ 101 / 100 * gY' ν m σ := by
      by_contra t
      have t := not_le.1 t
      nlinarith only [H, k, mul_pos (sub_pos.2 t) D0, mul_pos (sub_pos.2 t) Y0, D0, Y0]
    refine le_of_mul_le_mul_right ?_ Y0
    rw [xY]
    have := mul_le_mul_of_nonneg_left DY G0
    linarith only [this]
  · rw [le_div_iff₀ P0]
    rcases abs_cases (gD' m σ ^ 2 - gY' ν m σ ^ 2) with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k]
    · nlinarith only [mul_nonneg (sub_nonneg.2 hY) D0.le, mul_nonneg (sub_nonneg.2 hY) Y0.le, mul_pos D0 Y0]
    · nlinarith only [mul_nonneg (sub_nonneg.2 hD) D0.le, mul_nonneg (sub_nonneg.2 hD) Y0.le, mul_pos D0 Y0]

end Mathri.Special.Ellint3.F64
