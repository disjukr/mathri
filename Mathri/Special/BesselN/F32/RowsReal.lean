/-
The errors of the rows of `J_n` and `Y_n` in reals: the sizes that `RowAt` implies, the error of `J_n` (`j_main`), and that of `Y_n`
from the bound of `X·M·|v - Y_n|`, `X = x^n`, by the Wronskian (`wr_close`). Where `X` is tiny, `v` is below `-2^180` (`y_tiny`).
-/
module

public import Mathri.Special.BesselN.F32.RowsCell

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The sizes that `RowAt` implies. -/
theorem RowAt.sizes {n : ℕ} {gs hs : List Binary64} {t y Mg M α β ρ Z : ℝ} (h : RowAt n gs hs t y Mg M α β ρ Z) (ht : |t| ≤ 1) :
    0 ≤ Mg ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ ρ ∧ Mg + α ≤ 5 := by
  have t0 : |t - t| ≤ 6 / 2 ^ 53 := by rw [sub_self, abs_zero]; positivity
  have a0 : ∀ l : List Binary64, 0 ≤ absF l := fun l => (abs_nonneg _).trans (abs_pvF_le (h := 0) (by simp) l)
  have g0 : 0 ≤ Mg := (abs_nonneg _).trans h.g
  have hα : 0 ≤ α := le_trans (by have := a0 gs; positivity) (h.a t ht t0)
  have hβ : 0 ≤ β := (abs_nonneg _).trans h.b
  have hρ : 0 ≤ ρ := le_trans (by have := a0 hs; positivity) (h.r t ht t0)
  have M0 : 0 ≤ M := g0.trans h.gM
  have Z0 : 0 ≤ Z := zero_le_one.trans h.Z1
  have B0 : 0 ≤ Mg + α := by positivity
  refine ⟨g0, hα, hβ, hρ, ?_⟩
  have k1 : α ≤ M := by
    have := h.J
    have e1 := h.g.trans h.gM
    have e2 := h.e
    have : 2 ^ 27 * (α + (Mg + α) / 2 ^ 46) = 2 ^ 27 * α + 2 ^ 27 * ((Mg + α) / 2 ^ 46) := by ring
    have p : 0 ≤ 2 ^ 27 * ((Mg + α) / 2 ^ 46) := by positivity
    linarith only [h.J, e1, e2, this, p, hα, M0]
  have k2 : M * (Mg + α) ≤ 11 := by
    have p1 : 0 ≤ M * β := by positivity
    have p2 : 0 ≤ M * ρ := by positivity
    have p3 : 0 ≤ M * α := by positivity
    have p4 : 0 ≤ M * (Mg + α) := by positivity
    have p5 : M * (α + 17 * (Mg + α) / 2 ^ 36) ≤ Z * (M * (α + 17 * (Mg + α) / 2 ^ 36)) :=
      le_mul_of_one_le_left (by positivity) h.Z1
    have := h.Y
    rw [show 3 * Z * (M * (α + 17 * (Mg + α) / 2 ^ 36)) = 3 * (Z * (M * (α + 17 * (Mg + α) / 2 ^ 36))) by ring] at this
    rw [show M * (α + 17 * (Mg + α) / 2 ^ 36) = M * α + 17 / 2 ^ 36 * (M * (Mg + α)) by ring] at p5 this
    norm_num [-abs_mul] at p5 this ⊢
    linarith only [p1, p2, p3, p4, p5, this]
  have k3 : (Mg + α) * (Mg + α) ≤ (M + M) * (Mg + α) := mul_le_mul_of_nonneg_right (add_le_add h.gM k1) B0
  by_contra hc
  have := mul_le_mul (not_le.1 hc).le (not_le.1 hc).le (by norm_num) B0
  linarith only [this, k2, k3]

/-- `|log x|·x^(2n) ≤ 3·Z`. -/
theorem log_size {n : ℕ} (hn : 2 ≤ n) {x Z : ℝ} (x0 : 0 < x) (x1 : x ≤ 20) (Z1 : 1 ≤ Z) (hZ : (x ^ 2) ^ n ≤ Z) :
    |Real.log x| * (x ^ 2) ^ n ≤ 3 * Z := by
  have p0 : 0 ≤ (x ^ 2) ^ n := by positivity
  rcases le_or_gt 1 x with h | h
  · have l0 := Real.log_nonneg h
    have l1 : Real.log x ≤ 3 := by
      rw [Real.log_le_iff_le_exp x0]
      refine x1.trans ?_
      have e := Real.exp_one_gt_d9
      have := pow_le_pow_left₀ (by norm_num) e.le 3
      rw [← Real.exp_nat_mul] at this
      norm_num [-abs_mul] at this ⊢; linarith only [this]
    rw [abs_of_nonneg l0]
    exact mul_le_mul l1 hZ p0 (by norm_num)
  · have l0 := Real.log_nonpos x0.le h.le
    have l1 := Real.one_sub_inv_le_log_of_pos x0
    have a : |Real.log x| ≤ x⁻¹ := by rw [abs_of_nonpos l0]; linarith only [l1]
    have b : (x ^ 2) ^ n ≤ x := by
      rw [← pow_mul]; exact pow_le_of_le_one x0.le h.le (by omega)
    have := mul_le_mul a b p0 (by positivity)
    rw [inv_mul_cancel₀ x0.ne'] at this
    linarith only [this, Z1]

/-- The error of `J_n`. -/
theorem j_main {X q Gh g e v α Mg : ℝ} (X0 : 0 ≤ X) (hq : |q - X| ≤ 14 / 2 ^ 53 * X + 1 / 2 ^ 690)
    (hG : |Gh - g| ≤ α) (hg : |g| ≤ Mg) (hB : Mg + α ≤ 5) (hv : |v - q * Gh| ≤ |q * Gh| / 2 ^ 53 + 1 / 2 ^ 200)
    (hJ : 2 ^ 27 * (α + (Mg + α) / 2 ^ 46) ≤ |g| + |e|) :
    |v - X * g| ≤ 1 / 2 ^ 27 * (|X * g| + |X * e|) + 1 / 2 ^ 180 := by
  have hGh : |Gh| ≤ Mg + α := by
    have := abs_add_le (Gh - g) g; rw [sub_add_cancel] at this; linarith only [this, hG, hg]
  have B0 := (abs_nonneg _).trans hGh
  have a1 : |(q - X) * Gh| ≤ (14 / 2 ^ 53 * X + 1 / 2 ^ 690) * (Mg + α) := by
    rw [abs_mul]; exact mul_le_mul hq hGh (abs_nonneg _) (by positivity)
  have a2 : |X * (Gh - g)| ≤ X * α := by rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul_of_nonneg_left hG X0
  have a3 : |X * Gh| ≤ X * (Mg + α) := by rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul_of_nonneg_left hGh X0
  have b1 := abs_add_le (v - q * Gh) ((q - X) * Gh + X * (Gh - g))
  rw [show v - q * Gh + ((q - X) * Gh + X * (Gh - g)) = v - X * g by ring] at b1
  have b2 := abs_add_le ((q - X) * Gh) (X * (Gh - g))
  have b3 := abs_add_le ((q - X) * Gh) (X * Gh)
  rw [show (q - X) * Gh + X * Gh = q * Gh by ring] at b3
  have c := mul_le_mul_of_nonneg_left hJ X0
  rw [abs_mul X g, abs_mul X e, abs_of_nonneg X0]
  rw [show X * (2 ^ 27 * (α + (Mg + α) / 2 ^ 46)) = 2 ^ 27 * (X * α + X * (Mg + α) / 2 ^ 46) by ring] at c
  rw [show (14 / 2 ^ 53 * X + 1 / 2 ^ 690) * (Mg + α) = 14 / 2 ^ 53 * (X * (Mg + α)) + 1 / 2 ^ 690 * (Mg + α) by ring] at a1
  have d1 : 1 / 2 ^ 690 * (Mg + α) ≤ 1 / 2 ^ 690 * 5 := mul_le_mul_of_nonneg_left hB (by positivity)
  have d2 : (1 : ℝ) / 2 ^ 690 * 5 ≤ 1 / 2 ^ 200 := by norm_num
  have d3 : (4 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 180 := by norm_num
  have p : 0 ≤ X * (Mg + α) := by positivity
  generalize X * (Mg + α) = P at *
  generalize (1 : ℝ) / 2 ^ 690 * (Mg + α) = z at *
  norm_num [-abs_mul] at a1 b1 b2 b3 c d2 d3 hv ⊢
  linarith only [a1, a2, a3, b1, b2, b3, c, d1, d2, d3, hv, p]

/-- From the Wronskian: `|v - Y| ≤ 2^-27·(|Y| + |x·Y'|)`. -/
theorem wr_close {X v Yn dY g e M T : ℝ} (X0 : 0 < X) (hg : |g| ≤ M) (he : |e| ≤ M) (hT : X * |v - Yn| * (Real.pi / 2) ≤ T)
    (hM : 2 ^ 27 * (M * T) ≤ 1) (hW : X * g * dY - X * e * Yn = 2 / Real.pi) :
    |v - Yn| ≤ 1 / 2 ^ 27 * (|Yn| + |dY|) := by
  have p0 := Real.pi_pos
  have M0 : 0 ≤ M := (abs_nonneg _).trans hg
  have a : 2 / Real.pi ≤ X * M * (|Yn| + |dY|) := by
    rw [← hW]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos X0]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg X0.le) (abs_nonneg dY)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he X0.le) (abs_nonneg Yn)
    linarith only [h1, h2]
  have k : 0 < X * M := by
    rcases M0.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_mul] at a; exact absurd a (not_le.2 (by positivity))
    · positivity
  have b := mul_le_mul_of_nonneg_left hT M0
  have c : X * M * (2 ^ 27 * |v - Yn|) ≤ 2 / Real.pi := by
    rw [le_div_iff₀ p0]
    linarith only [b, hM]
  have d := le_of_mul_le_mul_left (c.trans a) k
  norm_num [-abs_mul] at d ⊢; linarith only [d]

/-- Where `X` is tiny, both are below `-2^180`. -/
theorem y_tiny {X q Gh g w L D Hh p h v ℓ Yn : ℝ} (X0 : 0 < X) (X1 : X ≤ 1 / 2 ^ 199) (q0 : 1 / 2 ^ 200 ≤ q) (q1 : q ≤ 1 / 2 ^ 198)
    (hGh : |Gh| ≤ 2 ^ 101) (hg : |g| ≤ 5) (hw : |w - q * Gh| ≤ |q * Gh| / 2 ^ 53 + 1 / 2 ^ 200) (hl : |ℓ| ≤ 128) (hL : |L| ≤ 2 ^ 8)
    (h2 : 2 ≤ h) (hp : |Real.pi * p + h| ≤ h / 8) (hH : |Hh - p| ≤ h / 8)
    (hD : |D - Hh / q| ≤ |Hh / q| / 2 ^ 53 + 1 / 2 ^ 200) (hv : |v - (L * w + D)| ≤ 1 / 2 ^ 51 * (|L * w| + |D|) + 1 / 2 ^ 198)
    (hY : X * Yn = (2 * ℓ * X ^ 2 * g - h) / Real.pi) : v ≤ -2 ^ 180 ∧ Yn ≤ -2 ^ 180 := by
  have p0 := Real.pi_pos
  have p1 : Real.pi ≤ 22 / 7 := by have := Real.pi_lt_d4; norm_num [-abs_mul] at this; linarith only [this]
  have qp : 0 < q := lt_of_lt_of_le (by positivity) q0
  constructor
  · have a1 : Hh ≤ -1 / 4 := by
      have b1 := (abs_le.1 hp).2
      have b2 := (abs_le.1 hH).2
      have b3 : p ≤ 0 := by
        by_contra hc; have := mul_pos p0 (not_le.1 hc); linarith only [this, b1, h2]
      have b4 := mul_le_mul_of_nonpos_right p1 b3
      linarith only [b1, b2, b4, h2]
    have a2 : Hh / q ≤ -2 ^ 196 := by
      rw [div_le_iff₀ qp]
      have := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 2 ^ 196)
      norm_num [-abs_mul] at this ⊢; linarith only [this, a1]
    have a3 : |q * Gh| ≤ 1 / 2 ^ 97 := by
      rw [abs_mul, abs_of_pos qp]; exact (mul_le_mul q1 hGh (abs_nonneg _) (by positivity)).trans (by norm_num)
    have a4 : |w| ≤ 1 / 2 ^ 90 := by
      have := abs_add_le (w - q * Gh) (q * Gh); rw [sub_add_cancel] at this
      norm_num [-abs_mul] at a3 hw ⊢; linarith only [this, a3, hw]
    have a5 : |L * w| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hL a4 (abs_nonneg _) (by positivity)).trans (by norm_num)
    have a6 := (abs_le.1 a5).2
    rw [abs_of_neg (lt_of_le_of_lt a2 (by norm_num))] at hD
    have a7 := (abs_le.1 hD).2
    have a8 : D ≤ -2 ^ 195 := by norm_num [-abs_mul] at a2 a7 ⊢; linarith only [a2, a7]
    rw [abs_of_neg (lt_of_le_of_lt a8 (by norm_num))] at hv
    have a9 := (abs_le.1 hv).2
    norm_num [-abs_mul] at a8 a9 ⊢; linarith only [a5, a6, a8, a9]
  · have b1 : |2 * ℓ * X ^ 2 * g| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg X)]
      have x2 : X ^ 2 ≤ 1 / 2 ^ 199 * (1 / 2 ^ 199) := by rw [sq]; exact mul_le_mul X1 X1 X0.le (by positivity)
      have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl zero_le_two) x2 (sq_nonneg X) (by norm_num)) hg (abs_nonneg _)
        (by positivity)
      exact this.trans (by norm_num)
    have b2 : X * Yn ≤ -1 / 4 := by
      rw [hY, div_le_iff₀ p0]; linarith only [(abs_le.1 b1).2, h2, p1]
    by_contra hc
    have b3 := mul_le_mul_of_nonneg_left (not_le.1 hc).le X0.le
    have b4 := mul_le_mul_of_nonneg_right X1 (by positivity : (0 : ℝ) ≤ 2 ^ 180)
    norm_num [-abs_mul] at b3 b4; linarith only [b2, b3, b4]

end Mathri.Special.BesselN.F32
