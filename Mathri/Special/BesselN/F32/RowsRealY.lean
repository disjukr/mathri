/-
The error of the rows of `Y_n` in reals. `X = x^n`, `l = log x`; the computed value `v` is `L·w + D` with `L ≈ (2/π)·l`, `w ≈ X·G`,
`D ≈ H/X`. What the check of the rows says (`RowAt`) then bounds `X·|v - Y_n|` (`y_main`).
-/
module

public import Mathri.Special.BesselN.F32.RowsCell

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The errors of `w ≈ X·g` and of `L·w`. `l` is `(2/π)·|log x|`. -/
private theorem lw_err {X q Gh g w L k l α Mg : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 2 ^ 65) (hq : |q - X| ≤ 1 / 2 ^ 49 * X)
    (hG : |Gh - g| ≤ α) (hg : |g| ≤ Mg) (hB : Mg + α ≤ 5) (hw : |w - q * Gh| ≤ |q * Gh| / 2 ^ 53 + 1 / 2 ^ 200)
    (hl : |k| = l) (l1 : l ≤ 128) (hL : |L - k| ≤ 33 / 2 ^ 37 * l + 1 / 2 ^ 190) :
    |L * w - k * (X * g)| ≤ l * X * α + 67 / 2 ^ 38 * (l * X * (Mg + α)) + 1 / 2 ^ 120 := by
  have hGh : |Gh| ≤ Mg + α := by
    have := abs_add_le (Gh - g) g; rw [sub_add_cancel] at this; linarith only [this, hG, hg]
  have B0 := (abs_nonneg _).trans hGh
  have l0 : 0 ≤ l := hl ▸ abs_nonneg k
  have P0 : 0 ≤ X * (Mg + α) := by positivity
  have P1 : X * (Mg + α) ≤ 2 ^ 65 * 5 := mul_le_mul X1 hB B0 (by positivity)
  have a1 : |(q - X) * Gh| ≤ 1 / 2 ^ 49 * X * (Mg + α) := by
    rw [abs_mul]; exact mul_le_mul hq hGh (abs_nonneg _) (by positivity)
  have a2 : |X * (Gh - g)| ≤ X * α := by rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul_of_nonneg_left hG X0
  have a3 : |X * Gh| ≤ X * (Mg + α) := by rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul_of_nonneg_left hGh X0
  have a4 : |X * g| ≤ X * Mg := by rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul_of_nonneg_left hg X0
  have b1 := abs_add_le (w - q * Gh) ((q - X) * Gh + X * (Gh - g))
  rw [show w - q * Gh + ((q - X) * Gh + X * (Gh - g)) = w - X * g by ring] at b1
  have b2 := abs_add_le ((q - X) * Gh) (X * (Gh - g))
  have b3 := abs_add_le ((q - X) * Gh) (X * Gh)
  rw [show (q - X) * Gh + X * Gh = q * Gh by ring] at b3
  rw [mul_assoc] at a1
  have w1 : |w - X * g| ≤ X * α + 1 / 2 ^ 48 * (X * (Mg + α)) + 1 / 2 ^ 200 := by
    generalize X * (Mg + α) = P at *
    generalize (1 : ℝ) / 2 ^ 200 = z at *
    norm_num [-abs_mul] at a1 a2 a3 b1 b2 b3 hw ⊢
    linarith only [a1, a2, a3, b1, b2, b3, hw, P0]
  have w2 : |w| ≤ (1 + 1 / 2 ^ 48) * (X * (Mg + α)) + 1 / 2 ^ 200 := by
    have := abs_add_le (w - X * g) (X * g)
    rw [sub_add_cancel] at this
    rw [show (1 + 1 / 2 ^ 48) * (X * (Mg + α)) = X * Mg + X * α + 1 / 2 ^ 48 * (X * (Mg + α)) by ring]
    linarith only [this, w1, a4]
  have c1 : |(L - k) * w| ≤ (33 / 2 ^ 37 * l + 1 / 2 ^ 190) * ((1 + 1 / 2 ^ 48) * (X * (Mg + α)) + 1 / 2 ^ 200) := by
    rw [abs_mul]; exact mul_le_mul hL w2 (abs_nonneg _) (by positivity)
  have c2 : |k * (w - X * g)| ≤ l * (X * α + 1 / 2 ^ 48 * (X * (Mg + α)) + 1 / 2 ^ 200) := by
    rw [abs_mul, hl]; exact mul_le_mul_of_nonneg_left w1 l0
  have t := abs_add_le ((L - k) * w) (k * (w - X * g))
  rw [show (L - k) * w + k * (w - X * g) = L * w - k * (X * g) by ring] at t
  have LP : 0 ≤ l * (X * (Mg + α)) := by positivity
  rw [show l * X * α = l * (X * α) by ring, show l * X * (Mg + α) = l * (X * (Mg + α)) by ring]
  refine t.trans ((add_le_add c1 c2).trans ?_)
  generalize X * (Mg + α) = P at *
  generalize X * α = R at *
  have e : (33 / 2 ^ 37 * l + 1 / 2 ^ 190) * ((1 + 1 / 2 ^ 48) * P + 1 / 2 ^ 200) + l * (R + 1 / 2 ^ 48 * P + 1 / 2 ^ 200) =
      l * R + (33 / 2 ^ 37 * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 48) * (l * P) + (1 + 1 / 2 ^ 48) / 2 ^ 190 * P +
      (33 / 2 ^ 37 + 1) / 2 ^ 200 * l + 1 / 2 ^ 190 * (1 / 2 ^ 200) := by ring
  rw [e]
  have f1 : (33 / 2 ^ 37 * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 48) * (l * P) ≤ 67 / 2 ^ 38 * (l * P) :=
    mul_le_mul_of_nonneg_right (by norm_num) LP
  have f2 : (1 + 1 / 2 ^ 48) / 2 ^ 190 * P ≤ (1 + 1 / 2 ^ 48) / 2 ^ 190 * (2 ^ 65 * 5) :=
    mul_le_mul_of_nonneg_left P1 (by positivity)
  have f3 : (33 / 2 ^ 37 + 1) / 2 ^ 200 * l ≤ (33 / 2 ^ 37 + 1) / 2 ^ 200 * 128 :=
    mul_le_mul_of_nonneg_left l1 (by positivity)
  have f4 : ((1 + 1 / 2 ^ 48) / 2 ^ 190 * (2 ^ 65 * 5) + (33 / 2 ^ 37 + 1) / 2 ^ 200 * 128 + 1 / 2 ^ 190 * (1 / 2 ^ 200) : ℝ) ≤ 1 / 2 ^ 120 := by
    norm_num
  linarith only [f1, f2, f3, f4]

/-- The error of the quotient `D ≈ H/q`. -/
private theorem d_err {X q Hh D A : ℝ} (X0 : 0 < X) (hq : |q - X| ≤ 1 / 2 ^ 49 * X) (hH : |Hh| ≤ 2 * A) (A1 : 1 ≤ A)
    (hD : |D - Hh / q| ≤ |Hh / q| / 2 ^ 53 + 1 / 2 ^ 200) (X1 : X ≤ 2 ^ 65) :
    |X * D - Hh| ≤ 7 / 2 ^ 50 * A ∧ |X * D| ≤ 3 * A := by
  have q0 : 0 < q := by
    have := (abs_le.1 hq).1
    have : 1 / 2 ^ 49 * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right (by norm_num) X0.le
    linarith
  have e1 : |X * (Hh / q) - Hh| ≤ 1 / 2 ^ 49 * |X * (Hh / q)| := by
    rw [show X * (Hh / q) - Hh = -((q - X) * (Hh / q)) by field_simp; ring, abs_neg, abs_mul, abs_mul, abs_of_pos X0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have e2 : |X * D - X * (Hh / q)| ≤ |X * (Hh / q)| / 2 ^ 53 + 1 / 2 ^ 130 := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos X0]
    refine (mul_le_mul_of_nonneg_left hD X0.le).trans ?_
    have : X * (1 / 2 ^ 200) ≤ 2 ^ 65 * (1 / 2 ^ 200) := mul_le_mul_of_nonneg_right X1 (by positivity)
    have k : (2 ^ 65 * (1 / 2 ^ 200) : ℝ) ≤ 1 / 2 ^ 130 := by norm_num
    rw [mul_add, mul_div_assoc]
    linarith only [this, k]
  generalize X * (Hh / q) = u at *
  have h1 := abs_sub_abs_le_abs_sub u Hh
  have h2 := abs_add_le (X * D - u) (u - Hh)
  rw [sub_add_sub_cancel] at h2
  have h3 := abs_sub_abs_le_abs_sub (X * D) Hh
  constructor
  · norm_num [-abs_mul] at e1 e2 ⊢; linarith only [e1, e2, h1, h2, hH, A1]
  · norm_num [-abs_mul] at e1 e2 ⊢; linarith only [e1, e2, h1, h2, h3, hH, A1]

/-- The error of `Y_n`, times `X·π/2`. `ℓ` is `log x`. -/
theorem y_main {X q Gh g w L D Hh p h v ℓ Yn α Mg β ρ A : ℝ} (X0 : 0 < X) (X1 : X ≤ 2 ^ 65) (hq : |q - X| ≤ 1 / 2 ^ 49 * X)
    (hG : |Gh - g| ≤ α) (hg : |g| ≤ Mg) (hB : Mg + α ≤ 5) (hw : |w - q * Gh| ≤ |q * Gh| / 2 ^ 53 + 1 / 2 ^ 200)
    (l1 : 2 / Real.pi * |ℓ| ≤ 128) (hL : |L - 2 / Real.pi * ℓ| ≤ 33 / 2 ^ 37 * (2 / Real.pi * |ℓ|) + 1 / 2 ^ 190)
    (hH : |Hh - p| ≤ ρ - 3 / 2 ^ 48 * A) (hHh : |Hh| ≤ 2 * A) (A1 : 1 ≤ A)
    (hD : |D - Hh / q| ≤ |Hh / q| / 2 ^ 53 + 1 / 2 ^ 200) (hv : |v - (L * w + D)| ≤ 1 / 2 ^ 51 * (|L * w| + |D|) + 1 / 2 ^ 198)
    (hp : |Real.pi * p + h| ≤ β) (hY : X * Yn = (2 * ℓ * X ^ 2 * g - h) / Real.pi) (hρ : 0 ≤ ρ) :
    X * |v - Yn| * (Real.pi / 2) ≤ |ℓ| * X ^ 2 * (α + 17 * (Mg + α) / 2 ^ 36) + (β / 2 + 11 / 7 * ρ) := by
  have p0 := Real.pi_pos
  have hl : |2 / Real.pi * ℓ| = 2 / Real.pi * |ℓ| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  have B0 : 0 ≤ Mg + α := add_nonneg ((abs_nonneg _).trans hg) ((abs_nonneg _).trans hG)
  have e1 := lw_err X0.le X1 hq hG hg hB hw hl l1 hL
  obtain ⟨e2, e3⟩ := d_err X0 hq hHh A1 hD X1
  set l := 2 / Real.pi * |ℓ| with hldef
  have l0 : 0 ≤ l := by positivity
  have hα : 0 ≤ α := (abs_nonneg _).trans hG
  have k1 : |2 / Real.pi * ℓ * (X * g)| ≤ l * X * Mg := by
    rw [abs_mul, hl, abs_mul X, abs_of_pos X0, mul_assoc l]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg X0.le) l0
  have k2 := abs_add_le (L * w - 2 / Real.pi * ℓ * (X * g)) (2 / Real.pi * ℓ * (X * g))
  rw [sub_add_cancel] at k2
  -- `X·(v - Y)` in parts
  have s0 : X * (v - Yn) = X * (v - (L * w + D)) + (X * (L * w - 2 / Real.pi * ℓ * (X * g)) + ((X * D - Hh) + ((Hh - p) +
      (Real.pi * p + h) / Real.pi))) := by
    rw [mul_sub, hY]; field_simp; ring
  have s1 : |X * (v - (L * w + D))| ≤ 1 / 2 ^ 51 * (X * |L * w| + 3 * A) + 1 / 2 ^ 130 := by
    rw [abs_mul, abs_of_pos X0]
    refine (mul_le_mul_of_nonneg_left hv X0.le).trans ?_
    rw [abs_mul X D, abs_of_pos X0] at e3
    have : X * (1 / 2 ^ 198) ≤ 2 ^ 65 * (1 / 2 ^ 198) := mul_le_mul_of_nonneg_right X1 (by positivity)
    have k : (2 ^ 65 * (1 / 2 ^ 198) : ℝ) ≤ 1 / 2 ^ 130 := by norm_num
    have e4 := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    calc _ = 1 / 2 ^ 51 * (X * |L * w|) + 1 / 2 ^ 51 * (X * |D|) + X * (1 / 2 ^ 198) := by ring
      _ ≤ _ := by linarith only [this, k, e4]
  have tX : X * (1 / 2 ^ 120) ≤ 1 / 2 ^ 55 :=
    (mul_le_mul_of_nonneg_right X1 (by positivity)).trans (by norm_num)
  have s2 : |X * (L * w - 2 / Real.pi * ℓ * (X * g))| ≤ l * X ^ 2 * α + 67 / 2 ^ 38 * (l * X ^ 2 * (Mg + α)) + 1 / 2 ^ 55 := by
    rw [abs_mul, abs_of_pos X0]
    refine (mul_le_mul_of_nonneg_left e1 X0.le).trans ?_
    calc _ = l * X ^ 2 * α + 67 / 2 ^ 38 * (l * X ^ 2 * (Mg + α)) + X * (1 / 2 ^ 120) := by ring
      _ ≤ _ := by linarith only [tX]
  have Q0 : 0 ≤ l * X ^ 2 * (Mg + α) := by positivity
  have s3 : X * |L * w| ≤ 2 * (l * X ^ 2 * (Mg + α)) + 1 / 2 ^ 55 := by
    refine (mul_le_mul_of_nonneg_left (k2.trans (add_le_add e1 k1)) X0.le).trans ?_
    calc _ = l * X ^ 2 * (Mg + α) + 67 / 2 ^ 38 * (l * X ^ 2 * (Mg + α)) + X * (1 / 2 ^ 120) := by ring
      _ ≤ _ := by norm_num [-abs_mul] at tX Q0 ⊢; linarith only [tX, Q0]
  have s4 : |(Real.pi * p + h) / Real.pi| ≤ β / Real.pi := by
    rw [abs_div, abs_of_pos p0]; exact div_le_div_of_nonneg_right hp p0.le
  have s5 : X * |v - Yn| ≤ l * X ^ 2 * (α + 17 * (Mg + α) / 2 ^ 36) + (ρ + β / Real.pi) := by
    rw [← abs_of_pos X0, ← abs_mul, abs_of_pos X0, s0]
    refine (abs_add_le _ _).trans ((add_le_add s1 ((abs_add_le _ _).trans (add_le_add s2 ((abs_add_le _ _).trans
      (add_le_add e2 ((abs_add_le _ _).trans (add_le_add hH s4))))))).trans ?_)
    rw [show l * X ^ 2 * (α + 17 * (Mg + α) / 2 ^ 36) = l * X ^ 2 * α + 17 / 2 ^ 36 * (l * X ^ 2 * (Mg + α)) by ring]
    generalize l * X ^ 2 * (Mg + α) = Q at *
    generalize l * X ^ 2 * α = R at *
    generalize X * |L * w| = V at *
    norm_num [-abs_mul] at s3 ⊢
    linarith only [s3, Q0, A1]
  refine (mul_le_mul_of_nonneg_right s5 (by positivity)).trans ?_
  have hpi : Real.pi / 2 ≤ 11 / 7 := by have := Real.pi_lt_d4; norm_num [-abs_mul] at this; linarith only [this]
  have r1 := mul_le_mul_of_nonneg_left hpi hρ
  have r2 : l * (Real.pi / 2) = |ℓ| := by rw [hldef]; field_simp
  calc _ = l * (Real.pi / 2) * X ^ 2 * (α + 17 * (Mg + α) / 2 ^ 36) + (β / Real.pi * (Real.pi / 2) + ρ * (Real.pi / 2)) := by ring
    _ ≤ _ := by
      rw [r2, show β / Real.pi * (Real.pi / 2) = β / 2 by field_simp]; linarith only [r1]

end Mathri.Special.BesselN.F32
