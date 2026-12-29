/-
The error of `(e^w - 1)/(2μ)`, `w = 2μL`, from `s·e^r ≈ e^w` and `r·q ≈ e^r - 1` (`em_real`): relative to `Φ = (1 - e^w)/(2μ)`, as `s = 1` for
the small `w`.
-/
module

public import Mathri.Special.BesselV.Pre
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

/-- `Φ = (1 - e^(mL))/m`, `m = 2μ`. -/
noncomputable def Phe (m L : ℝ) : ℝ := (1 - Real.exp (m * L)) / m

private theorem phe_eq {m L : ℝ} (m0 : m ≠ 0) (hL : L ≤ 0) : Phe m L = |1 - Real.exp (m * L)| * |m|⁻¹ ∧ 0 ≤ Phe m L := by
  have h : Phe m L = |1 - Real.exp (m * L)| * |m|⁻¹ := by
    rw [Phe]
    rcases lt_or_gt_of_ne m0 with h | h
    · have : 1 ≤ Real.exp (m * L) := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos h.le hL)
      rw [abs_of_nonpos (by linarith only [this]), abs_of_neg h, div_eq_mul_inv, inv_neg]; ring
    · have : Real.exp (m * L) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos h.le hL)
      rw [abs_of_nonneg (by linarith only [this]), abs_of_pos h, div_eq_mul_inv]
  exact ⟨h, by rw [h]; positivity⟩

theorem phe_nonneg {m L : ℝ} (m0 : m ≠ 0) (hL : L ≤ 0) : 0 ≤ Phe m L := (phe_eq m0 hL).2

private theorem exp_le1 {m L : ℝ} (m0 : m ≠ 0) (m1 : |m| ≤ 1) (hL : L ≤ 0) : Real.exp (m * L) ≤ 1 + Phe m L := by
  have e : Real.exp (m * L) = 1 - m * Phe m L := by rw [Phe]; field_simp; ring
  have := mul_le_mul_of_nonneg_right ((neg_le_abs m).trans m1) (phe_nonneg m0 hL)
  rw [e]; linarith only [this]

theorem em_real {m L Z s r q : ℝ} (m0 : m ≠ 0) (m1 : |m| ≤ 1) (hL : L ≤ 0) (hZ : |Z - m * L| ≤ |m| * (220 / 2 ^ 53)) (s0 : 0 < s) (hr : |r| ≤ 11 / 1000)
    (hs : |s * Real.exp r - Real.exp Z| ≤ 1 / 2 ^ 46 * Real.exp Z) (hc : s = 1 ∧ r = Z ∨ 1 / 100 ≤ |Z|) (q1 : |q| ≤ 11 / 10)
    (hq : |r * q - (Real.exp r - 1)| ≤ 1 / 2 ^ 40 * |r|) :
    |(s - 1) * m⁻¹ + s * q * (r * m⁻¹) + Phe m L| ≤ 1 / 2 ^ 38 * Phe m L + 1 / 2 ^ 44 ∧
      |s - 1| * |m|⁻¹ + s * |q| * |r| * |m|⁻¹ ≤ 400 * Phe m L + 1 := by
  obtain ⟨hP, P0⟩ := phe_eq m0 hL
  have hE := exp_le1 m0 m1 hL
  have a0 := abs_pos.2 m0
  have i0 := inv_pos.2 a0
  have ai : |m| * |m|⁻¹ = 1 := mul_inv_cancel₀ a0.ne'
  set w := m * L
  set P := Phe m L
  set E := Real.exp w
  set I := |m|⁻¹
  have E0 : 0 < E := Real.exp_pos w
  -- `e^Z`
  have dz : |Z - w| ≤ 220 / 2 ^ 53 := hZ.trans (by linarith only [m1])
  have hZE : |Real.exp Z - E| ≤ 1001 / 1000 * |Z - w| * E := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := Z - w) (dz.trans (by norm_num))
    have e : Real.exp Z = E * Real.exp (Z - w) := by rw [← Real.exp_add]; congr 1; ring
    rw [e, show E * Real.exp (Z - w) - E = (Real.exp (Z - w) - 1) * E by ring, abs_mul, abs_of_pos E0]
    refine mul_le_mul_of_nonneg_right ?_ E0.le
    have t := abs_sub_abs_le_abs_sub (Real.exp (Z - w) - 1) (Z - w)
    have := mul_le_mul_of_nonneg_left dz (abs_nonneg (Z - w))
    rw [← abs_mul_abs_self, abs_abs] at *
    rw [sq, ← abs_mul_abs_self (Z - w)] at h
    linarith only [t, h, this, abs_nonneg (Z - w)]
  have hZE' : |Real.exp Z - E| * I ≤ 222 / 2 ^ 53 * (1 + P) := by
    have h1 := mul_le_mul_of_nonneg_right hZE i0.le
    have h2 := mul_le_mul_of_nonneg_right hZ (mul_nonneg E0.le i0.le)
    rw [show |m| * (220 / 2 ^ 53) * (E * I) = 220 / 2 ^ 53 * E * (|m| * I) by ring, ai, mul_one] at h2
    linarith only [h1, h2, hE, P0]
  have dE : |Real.exp Z - E| ≤ 1 / 2 ^ 40 * E := hZE.trans (mul_le_mul_of_nonneg_right (by linarith only [dz]) E0.le)
  have Zp := Real.exp_pos Z
  have eE : Real.exp Z ≤ (1 + 1 / 2 ^ 40) * E := by linarith only [(abs_le.1 dE).2]
  -- the sum in parts
  have key : |(s - 1) * m⁻¹ + s * q * (r * m⁻¹) + P| ≤ (|s * Real.exp r - Real.exp Z| + s * (1 / 2 ^ 40 * |r|)) * I + |Real.exp Z - E| * I := by
    have e : (s - 1) * m⁻¹ + s * q * (r * m⁻¹) + P =
        ((s * Real.exp r - Real.exp Z) + s * (r * q - (Real.exp r - 1)) + (Real.exp Z - E)) * m⁻¹ := by
      change _ + (1 - E) / m = _
      rw [div_eq_mul_inv]; ring
    rw [e, abs_mul, abs_inv, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ i0.le
    have t := abs_add_three (s * Real.exp r - Real.exp Z) (s * (r * q - (Real.exp r - 1))) (Real.exp Z - E)
    rw [abs_mul s, abs_of_pos s0] at t
    linarith only [t, mul_le_mul_of_nonneg_left hq s0.le]
  rcases hc with ⟨rfl, rfl⟩ | hc
  · -- `Φ ≥ 0.98·|L|`
    have w1 : |w| ≤ 12 / 1000 := by
      have := abs_sub_abs_le_abs_sub w r
      rw [abs_sub_comm] at this; linarith only [this, dz, hr]
    have h := Real.abs_exp_sub_one_sub_id_le (x := w) (w1.trans (by norm_num))
    have t := abs_sub_abs_le_abs_sub w (w - (E - 1))
    rw [show w - (w - (E - 1)) = -(1 - E) by ring, abs_neg, abs_sub_comm w] at t
    have ww : w ^ 2 ≤ 12 / 1000 * |w| := by rw [sq, ← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right w1 (abs_nonneg w)
    have h3 : |w| * I ≤ 102 / 100 * P := by
      have : |w| ≤ 102 / 100 * |1 - E| := by linarith only [t, h, ww, abs_nonneg w]
      rw [hP]; linarith only [mul_le_mul_of_nonneg_right this i0.le]
    have h4 : |r| * I ≤ 102 / 100 * P + 220 / 2 ^ 53 := by
      have a := abs_sub_abs_le_abs_sub r w
      have b := mul_le_mul_of_nonneg_right (by linarith only [a, hZ] : |r| ≤ |w| + |m| * (220 / 2 ^ 53)) i0.le
      have c : |m| * (220 / 2 ^ 53) * I = 220 / 2 ^ 53 * (|m| * I) := by ring
      rw [add_mul, c, ai] at b
      linarith only [b, h3]
    simp only [one_mul, sub_self, abs_zero, zero_mul, zero_add] at key ⊢
    constructor
    · refine key.trans ?_
      linarith only [h4, hZE', P0]
    · have := mul_le_mul_of_nonneg_right q1 (mul_nonneg (abs_nonneg r) i0.le)
      linarith only [this, h4, P0]
  · -- `1, E ≤ 103·|1 - E|`
    have w1 : 99 / 10000 ≤ |w| := by
      have := abs_sub_abs_le_abs_sub Z w
      linarith only [this, dz, hc]
    have k : 1 ≤ 103 * |1 - E| ∧ E ≤ 103 * |1 - E| := by
      have h0 := Real.add_one_le_exp w
      have h1 := Real.add_one_le_exp (-w)
      have h2 : Real.exp (-w) * E = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rcases le_total 0 w with h | h
      · rw [abs_of_nonneg h] at w1
        change w + 1 ≤ E at h0
        rw [abs_of_nonpos (by linarith only [h0, h])]
        exact ⟨by linarith only [h0, w1], by linarith only [h0, w1]⟩
      · rw [abs_of_nonpos h] at w1
        have := mul_le_mul_of_nonneg_right h1 E0.le
        rw [h2] at this
        have h4 := mul_le_mul_of_nonneg_right w1 E0.le
        have : E ≤ 1 - 98 / 10000 := by linarith only [this, h4]
        rw [abs_of_nonneg (by linarith only [this])]
        exact ⟨by linarith only [this], by linarith only [this]⟩
    have k1 : I ≤ 103 * P := by rw [hP]; linarith only [mul_le_mul_of_nonneg_right k.1 i0.le]
    have k2 : E * I ≤ 103 * P := by rw [hP]; linarith only [mul_le_mul_of_nonneg_right k.2 i0.le]
    have s1 : s ≤ 102 / 100 * E := by
      have r1 := Real.add_one_le_exp r
      have r2 := (abs_le.1 hr).1
      have := mul_le_mul_of_nonneg_left (by linarith only [r1, r2] : 989 / 1000 ≤ Real.exp r) s0.le
      linarith only [this, (abs_le.1 hs).2, eE, E0]
    have s2 := mul_le_mul_of_nonneg_right s1 i0.le
    have s3 : s * |r| * I ≤ 11 / 1000 * (s * I) := by linarith only [mul_le_mul_of_nonneg_left hr (mul_pos s0 i0).le]
    constructor
    · refine key.trans ?_
      have a := mul_le_mul_of_nonneg_right hs i0.le
      have b := mul_le_mul_of_nonneg_right eE i0.le
      linarith only [a, b, s2, s3, k2, hZE', P0]
    · have a : |s - 1| ≤ s + 1 := abs_le.2 ⟨by linarith only [s0], by linarith only [s0]⟩
      have b := mul_le_mul_of_nonneg_right a i0.le
      have c := mul_le_mul_of_nonneg_right q1 (mul_nonneg (mul_nonneg s0.le (abs_nonneg r)) i0.le)
      linarith only [b, c, s2, s3, k1, k2, P0]

end Mathri.Special.BesselV.F32
