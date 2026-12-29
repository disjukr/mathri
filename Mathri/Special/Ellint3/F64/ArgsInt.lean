/-
`Π(n, φ)` and `X(m/n, φ)` under a small change of the parameters, `0 ≤ φ ≤ π/2`, by the integrands:

- before the pole, `Π` changes by a relative `3ε` where `1 - n sin²φ` and `1 - m sin²φ` do by `ε` (`int_near`);
- for `n > 1`, `X(m/n, φ)` changes by `5ε·φ/(|1 - n sin²φ|·Δ)` with `m` (`X_near`), and for a small `m` by `6ε·φ/n` (`X_small`).
-/
module

public import Mathri.Special.Real.EllPErr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real _root_.Real intervalIntegral

variable {n n' m m' φ ε : ℝ}

/-- `1/(A√B)`. -/
theorem inv_near {A A' B B' : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (A0 : 0 < A) (B0 : 0 < B) (hA : |A' - A| ≤ ε * A) (hB : |B' - B| ≤ ε * B) :
    0 < A' ∧ 0 < B' ∧ |(A' * √B')⁻¹ - (A * √B)⁻¹| ≤ 3 * ε * (A * √B)⁻¹ := by
  have a := abs_le.1 hA
  have b := abs_le.1 hB
  have t1 := mul_le_mul_of_nonneg_right e1 A0.le
  have t2 := mul_le_mul_of_nonneg_right e1 B0.le
  have A1 : 0 < A' := by linarith only [a.1, t1, A0]
  have B1 : 0 < B' := by linarith only [b.1, t2, B0]
  refine ⟨A1, B1, ?_⟩
  have s0 := Real.sqrt_pos.2 B0
  have s1 := Real.sqrt_pos.2 B1
  have q0 := Real.mul_self_sqrt B0.le
  have q1 := Real.mul_self_sqrt B1.le
  have hs : |√B' - √B| ≤ ε * √B := by
    have : |√B' - √B| * (√B' + √B) ≤ ε * √B * √B := by
      rw [← abs_of_pos (add_pos s1 s0), ← abs_mul, show (√B' - √B) * (√B' + √B) = B' - B by linear_combination q1 - q0, mul_assoc, q0]
      exact hB
    have k := mul_le_mul_of_nonneg_left (show √B ≤ √B' + √B by linarith only [s1]) (abs_nonneg (√B' - √B))
    exact le_of_mul_le_mul_right (k.trans this) s0
  have hP : |A' * √B' - A * √B| ≤ 33 / 16 * ε * (A * √B) := by
    rw [show A' * √B' - A * √B = (A' - A) * (√B' - √B) + (A' - A) * √B + A * (√B' - √B) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos A0]
    have u1 := mul_le_mul hA hs (abs_nonneg _) (by positivity)
    have u2 := mul_le_mul_of_nonneg_right hA s0.le
    have u3 := mul_le_mul_of_nonneg_left hs A0.le
    have u4 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ ε * (A * √B))
    linarith only [u1, u2, u3, u4]
  have P0 : 0 < A * √B := mul_pos A0 s0
  have P1 : 0 < A' * √B' := mul_pos A1 s1
  generalize A * √B = P at *
  generalize A' * √B' = P' at *
  rw [inv_sub_inv P1.ne' P0.ne', abs_div, abs_of_pos (mul_pos P1 P0), div_le_iff₀ (mul_pos P1 P0), abs_sub_comm,
    show 3 * ε * P⁻¹ * (P' * P) = 3 * ε * P' by field_simp]
  have l := (abs_le.1 hP).1
  have u4 := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ ε * P)
  have u5 := mul_le_mul_of_nonneg_left l e0
  linarith only [hP, u4, u5, mul_nonneg e0 P0.le]

/-- A change that is small at `σ` is so below it. -/
theorem ch_le {x σ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ σ) (e0 : 0 ≤ ε) (h : |n' - n| * σ ≤ ε * (1 - n * σ)) :
    |1 - n' * x - (1 - n * x)| ≤ ε * (1 - n * x) := by
  rw [show 1 - n' * x - (1 - n * x) = -((n' - n) * x) by ring, abs_neg, abs_mul, abs_of_nonneg x0]
  rcases (x0.trans x1).eq_or_lt with s | s
  · have : x = 0 := le_antisymm (by linarith only [x1, s]) x0
    rw [this, mul_zero, mul_zero, sub_zero, mul_one]; exact e0
  · have a := mul_le_mul_of_nonneg_right h x0
    have b := mul_le_mul_of_nonneg_left x1 e0
    refine le_of_mul_le_mul_right ?_ s
    linarith only [a, b]

private theorem sin_x (h : Ang m φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) : 0 ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ sin φ ^ 2 :=
  ⟨sq_nonneg _, (sin_le_of h0 h1 h.p1).2⟩

private theorem pos_w {x σ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ σ) (hw : 0 < 1 - n * σ) : 0 < 1 - n * x := by
  rcases le_total 0 n with k | k
  · linarith only [mul_le_mul_of_nonneg_left x1 k, hw]
  · linarith only [mul_nonneg (neg_nonneg.2 k) x0]

/-- **`Π` before the pole.** -/
theorem int_near (h : Ang m φ) (h' : Ang m' φ) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hw : n * sin φ ^ 2 < 1)
    (hn : |n' - n| * sin φ ^ 2 ≤ ε * (1 - n * sin φ ^ 2)) (hm : |m' - m| * sin φ ^ 2 ≤ ε * (1 - m * sin φ ^ 2)) :
    n' * sin φ ^ 2 < 1 ∧ |incP n' m' φ - incP n m φ| ≤ 3 * ε * incP n m φ := by
  have w0 : 0 < 1 - n * sin φ ^ 2 := by linarith only [hw]
  have w1 : n' * sin φ ^ 2 < 1 := by
    have a := abs_le.1 (ch_le (sq_nonneg (sin φ)) le_rfl e0 hn)
    have := mul_le_mul_of_nonneg_right e1 w0.le
    linarith only [a.1, this, w0]
  refine ⟨w1, ?_⟩
  obtain ⟨p, i, -⟩ := incP_int h hw
  obtain ⟨p', i', -⟩ := incP_int h' w1
  rw [p, p', ← integral_sub i' i, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (E := ℝ) (f := fun θ => piI n' m' θ - piI n m θ) (g := fun θ => 3 * ε * piI n m θ) h.p0
    (Filter.Eventually.of_forall fun θ ht => ?_) (i.const_mul _)
  obtain ⟨x0, x1⟩ := sin_x h ht.1.le ht.2
  exact (inv_near e0 e1 (pos_w x0 x1 w0) (h.sub ht.1.le ht.2).d (ch_le x0 x1 e0 hn) (ch_le x0 x1 e0 hm)).2.2

/-- The integrand of `X(m/n, φ)`. -/
private noncomputable def xI (n m θ : ℝ) : ℝ := m / n * sin θ ^ 2 * ((1 - m / n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹

private theorem xI_near (h : Ang m φ) (hn : 1 < n) (m0 : 0 ≤ m') (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hm : |m' - m| ≤ ε * (1 - m * sin φ ^ 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) :
    |xI n m' θ - xI n m θ| ≤ 5 * ε * (sin θ ^ 2 / n * ((1 - m / n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) := by
  obtain ⟨x0, x1⟩ := sin_x h h0 h1
  have σ1 := sin_sq_le_one φ
  have n0 : 0 < n := by linarith only [hn]
  have d' := (h.sub h0 h1).d
  have y := dl_le_pN h.m0 hn.le θ
  have m1 := h.m1
  have mm := h.m0
  unfold xI
  generalize sin θ ^ 2 = x at *
  generalize sin φ ^ 2 = σ at *
  have hm1 : |m' - m| * σ ≤ ε * (1 - m * σ) := (mul_le_of_le_one_right (abs_nonneg _) σ1).trans hm
  have hb := ch_le x0 x1 e0 hm1
  have ha : |1 - m' / n * x - (1 - m / n * x)| ≤ ε * (1 - m / n * x) := by
    rw [show 1 - m' / n * x - (1 - m / n * x) = (1 - m' * x - (1 - m * x)) / n by field_simp; ring, abs_div, abs_of_pos n0]
    exact ((div_le_self (abs_nonneg _) hn.le).trans hb).trans (mul_le_mul_of_nonneg_left y e0)
  obtain ⟨-, -, k⟩ := inv_near e0 e1 (d'.trans_le y) d' ha hb
  have g0 : 0 < ((1 - m / n * x) * √(1 - m * x))⁻¹ := inv_pos.2 (mul_pos (d'.trans_le y) (Real.sqrt_pos.2 d'))
  generalize ((1 - m / n * x) * √(1 - m * x))⁻¹ = g at *
  generalize ((1 - m' / n * x) * √(1 - m' * x))⁻¹ = g' at *
  have hm2 : |m' - m| ≤ ε := hm.trans (mul_le_of_le_one_right e0 (by linarith only [mul_nonneg mm (x0.trans x1)]))
  have t1 : |m' * g' - m * g| ≤ 5 * ε * g := by
    rw [show m' * g' - m * g = m' * (g' - g) + (m' - m) * g by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg m0, abs_of_pos g0]
    have q : m' ≤ 5 / 4 := by linarith only [(abs_le.1 hm2).2, m1, e1]
    have a := mul_le_mul q k (abs_nonneg _) (by norm_num)
    have b := mul_le_mul_of_nonneg_right hm2 g0.le
    linarith only [a, b, mul_nonneg e0 g0.le]
  rw [show m' / n * x * g' - m / n * x * g = x / n * (m' * g' - m * g) by field_simp, abs_mul, abs_of_nonneg (div_nonneg x0 n0.le)]
  have := mul_le_mul_of_nonneg_left t1 (div_nonneg x0 n0.le)
  linarith only [this]

private theorem X_by (h : Ang m φ) (h' : Ang m' φ) (hn : 1 < n) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hm : |m' - m| ≤ ε * (1 - m * sin φ ^ 2)) {C : ℝ}
    (hC : ∀ θ, 0 ≤ θ → θ ≤ φ → sin θ ^ 2 / n * ((1 - m / n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ ≤ C) :
    |incX (m' / n) m' φ - incX (m / n) m φ| ≤ 5 * ε * C * φ := by
  have n0 : 0 < n := by linarith only [hn]
  have i := incX_integrable ((div_lt_one n0).2 (h.m1.trans_lt hn)) h
  have i' := incX_integrable ((div_lt_one n0).2 (h'.m1.trans_lt hn)) h'
  unfold incX
  rw [← integral_sub i' i]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := φ) (C := 5 * ε * C)
    (f := fun θ => xI n m' θ - xI n m θ) fun θ ht => by
      rw [Set.uIoc_of_le h.p0] at ht
      exact (xI_near h hn h'.m0 e0 e1 hm ht.1.le ht.2).trans (mul_le_mul_of_nonneg_left (hC θ ht.1.le ht.2) (by positivity))
  rw [sub_zero, abs_of_nonneg h.p0] at this
  exact this

/-- **`X(m/n, φ)` for `n > 1`.** -/
theorem X_near (h : Ang m φ) (h' : Ang m' φ) (hn : 1 < n) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hm : |m' - m| ≤ ε * (1 - m * sin φ ^ 2))
    (hw : 1 - n * sin φ ^ 2 ≠ 0) :
    |incX (m' / n) m' φ - incX (m / n) m φ| ≤ 5 * ε * (φ / (|1 - n * sin φ ^ 2| * dl m φ)) := by
  have n0 : 0 < n := by linarith only [hn]
  refine (X_by h h' hn e0 e1 hm (C := (|1 - n * sin φ ^ 2| * dl m φ)⁻¹) fun θ h0 h1 => ?_).trans (le_of_eq (by rw [div_eq_mul_inv]; ring))
  obtain ⟨x0, x1⟩ := sin_x h h0 h1
  have σ1 := sin_sq_le_one φ
  have mm := h.m0
  have m1 := h.m1
  have d' := (h.sub h0 h1).d
  have y := d'.trans_le (dl_le_pN h.m0 hn.le θ)
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 h.d
  have D1 := Real.sqrt_pos.2 d'
  have hD : dl m φ ≤ √(1 - m * sin θ ^ 2) := Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left x1 mm])
  have W0 := abs_pos.2 hw
  generalize sin θ ^ 2 = x at *
  generalize sin φ ^ 2 = σ at *
  generalize √(1 - m * x) = D' at *
  generalize dl m φ = D at *
  have key : x * |1 - n * σ| ≤ n * (1 - m / n * x) := by
    rw [show n * (1 - m / n * x) = n - m * x by field_simp]
    have a1 : m * x ≤ x := mul_le_of_le_one_left x0 m1
    rcases abs_cases (1 - n * σ) with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q]
    · have b1 := mul_le_mul_of_nonneg_left x1 (mul_nonneg n0.le x0)
      have b2 := mul_nonneg (sub_nonneg.2 hn.le) (sq_nonneg x)
      linarith only [a1, b1, b2, sq_nonneg (x - 1), hn]
    · have b1 := mul_le_mul_of_nonneg_left (mul_le_mul (x1.trans σ1) σ1 (x0.trans x1) zero_le_one) n0.le
      linarith only [a1, b1]
  generalize 1 - m / n * x = Y at *
  generalize |1 - n * σ| = W at *
  have t := mul_le_mul key hD D0.le (mul_pos n0 y).le
  rw [← div_eq_mul_inv, div_div, ← one_div, div_le_div_iff₀ (mul_pos n0 (mul_pos y D1)) (mul_pos W0 D0)]
  linarith only [t]

/-- For a small `m`, whatever `φ`. -/
theorem X_small (h : Ang m φ) (h' : Ang m' φ) (hn : 1 < n) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 16) (hm : |m' - m| ≤ ε * (1 - m * sin φ ^ 2)) (hs : m ≤ 1 / 16) :
    |incX (m' / n) m' φ - incX (m / n) m φ| ≤ 6 * ε * (φ / n) := by
  have n0 : 0 < n := by linarith only [hn]
  refine (X_by h h' hn e0 e1 hm (C := 6 / 5 / n) fun θ h0 h1 => ?_).trans (le_of_eq (by ring))
  have x0 := sq_nonneg (sin θ)
  have x1 := sin_sq_le_one θ
  have y := dl_le_pN h.m0 hn.le θ
  generalize sin θ ^ 2 = x at *
  have a : 15 / 16 ≤ 1 - m * x := by linarith only [mul_le_mul hs x1 x0 (by norm_num)]
  have b : 15 / 16 ≤ √(1 - m * x) := Real.le_sqrt_of_sq_le ((by norm_num : (15 / 16 : ℝ) ^ 2 ≤ 15 / 16).trans a)
  have c := mul_le_mul (a.trans y) b (by norm_num) (by linarith only [a, y])
  have k : ((1 - m / n * x) * √(1 - m * x))⁻¹ ≤ 6 / 5 := (inv_anti₀ (by norm_num) c).trans (by norm_num)
  have k0 : 0 ≤ ((1 - m / n * x) * √(1 - m * x))⁻¹ := inv_nonneg.2 (le_trans (by norm_num) c)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_mul x1 k k0 zero_le_one).trans (by norm_num)) n0.le

end Mathri.Special.Ellint3.F64
