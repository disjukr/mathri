/-
The term `T` of the third kind as the programs compute it: with `D = Δ cos φ` and `b² = |(n - 1)(1 - m/n)| sin²φ`,
- `T = sin φ·arctan(b/D)/b` for `n < 1` (`kA_atan`; `kA_zero` for `n = 1`),
- `T = sin φ·log(1 + 2l(l + h)/|D² - b²|)/(2b)`, `l ≤ h` the two of `b` and `D`, for `n > 1`, before the pole (`kA_log`) and past it
  (`pL_log`): one formula, which does not need the sign of `D² - b²`.

`log_clamp`: how far the logarithm is off when `|w|` is replaced by `max(|w'|, γ)`, `w'` near `w`, whatever the sign of `w'`.
-/
module

public import Mathri.Special.Real.EllPArg
public import Mathri.Special.Real.EllPT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

theorem kA_zero (t : ℝ) : kA 0 t = t := by simp [kA]

/-- `b = √K·s`. -/
theorem kA_atan {b s D : ℝ} (b0 : 0 < b) (s0 : 0 < s) (D0 : 0 < D) : kA ((b / s) ^ 2) (s / D) = s * (arctan (b / D) / b) := by
  have k0 : 0 < b / s := div_pos b0 s0
  have d : ∀ u ∈ uIcc (0 : ℝ) (s / D), HasDerivAt (fun u => arctan (b / s * u) / (b / s)) ((1 + (b / s) ^ 2 * u ^ 2)⁻¹) u := fun u _ => by
    have h1 : HasDerivAt (fun u => b / s * u) (b / s) u := by simpa using (hasDerivAt_id u).const_mul (b / s)
    refine (h1.arctan.div_const (b / s)).congr_deriv ?_
    rw [mul_pow]; field_simp
  have c : Continuous fun u : ℝ => (1 + (b / s) ^ 2 * u ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) fun u => by positivity
  unfold kA
  rw [integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _), mul_zero, arctan_zero, zero_div, sub_zero,
    show b / s * (s / D) = b / D by field_simp]
  field_simp

private theorem log_same {b D : ℝ} (b0 : 0 < b) (D0 : 0 < D) (hne : b ≠ D) :
    1 + 2 * min b D * (max b D + min b D) / |D ^ 2 - b ^ 2| = (D + b) / |D - b| := by
  have e : |D ^ 2 - b ^ 2| = |D - b| * (D + b) := by
    rw [show D ^ 2 - b ^ 2 = (D - b) * (D + b) by ring, abs_mul, abs_of_pos (by linarith only [b0, D0] : 0 < D + b)]
  have p : 0 < D + b := by linarith only [b0, D0]
  rw [e]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, abs_of_pos (sub_pos.2 h)]
    have := (sub_pos.2 h).ne'
    field_simp; ring
  · rw [min_eq_right h.le, max_eq_left h.le, abs_of_neg (sub_neg.2 h)]
    have : -(D - b) ≠ 0 := by have := sub_pos.2 h; intro e; linarith only [this, e]
    field_simp; ring

/-- The common value. -/
noncomputable def tL (b D : ℝ) : ℝ := log (1 + 2 * min b D * (max b D + min b D) / |D ^ 2 - b ^ 2|) / (2 * b)

theorem kA_log {b s D : ℝ} (b0 : 0 < b) (s0 : 0 < s) (h : b < D) : kA (-(b / s) ^ 2) (s / D) = s * tL b D := by
  have D0 : 0 < D := b0.trans h
  have r1 : b / D < 1 := (div_lt_one D0).2 h
  rw [kA_eq, show -(b / s) ^ 2 * (s / D) ^ 2 = -(b / D * (b / D)) by field_simp, rcI_neg (div_pos b0 D0) r1]
  unfold tL
  rw [min_eq_left h.le, max_eq_right h.le, abs_of_pos (by nlinarith only [h, b0] : 0 < D ^ 2 - b ^ 2)]
  have q : 0 < D ^ 2 - b ^ 2 := by nlinarith only [h, b0]
  have q' : 0 < 1 - b / D * (b / D) := by rw [show 1 - b / D * (b / D) = (D ^ 2 - b ^ 2) / D ^ 2 by field_simp]; positivity
  have e : 2 * (b / D * (1 + b / D)) / (1 - b / D * (b / D)) = 2 * b * (D + b) / (D ^ 2 - b ^ 2) := by
    rw [div_eq_div_iff q'.ne' q.ne']; field_simp
  rw [e]
  field_simp

theorem pL_log {n m p φ : ℝ} (h : PVd n m p φ) (s0 : 0 < sin φ) (D0 : 0 < dl m φ * cos φ) (hb : dl m φ * cos φ < p * sin φ) :
    pL m p φ = sin φ * tL (p * sin φ) (dl m φ * cos φ) := by
  have p0 := h.p0
  have b0 : 0 < p * sin φ := mul_pos p0 s0
  unfold pL tL pU pV
  rw [log_same b0 D0 hb.ne', log_div (by positivity) (abs_pos.2 (sub_neg.2 hb).ne).ne', log_abs]
  field_simp

/-- `log` of a ratio near 1. -/
private theorem log_ratio {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) : |log x - log y| ≤ max (|x - y| / x) (|x - y| / y) := by
  rw [abs_le]
  constructor
  · have := log_le_sub_one_of_pos (div_pos y0 x0)
    rw [log_div y0.ne' x0.ne'] at this
    have e : y / x - 1 ≤ |x - y| / x := by
      rw [show y / x - 1 = (y - x) / x by field_simp]; exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) x0.le
    linarith only [this, e, le_max_left (|x - y| / x) (|x - y| / y)]
  · have := log_le_sub_one_of_pos (div_pos x0 y0)
    rw [log_div x0.ne' y0.ne'] at this
    have e : x / y - 1 ≤ |x - y| / y := by
      rw [show x / y - 1 = (x - y) / y by field_simp]; exact div_le_div_of_nonneg_right (le_abs_self _) y0.le
    linarith only [this, e, le_max_right (|x - y| / x) (|x - y| / y)]

/-- `log(1 + G/x)` is flatter in `x` than `log x`. -/
private theorem log_G {G x y : ℝ} (G0 : 0 ≤ G) (x0 : 0 < x) (y0 : 0 < y) : |log (1 + G / x) - log (1 + G / y)| ≤ |log x - log y| := by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ y → 0 ≤ log (1 + G / x) - log (1 + G / y) ∧ log (1 + G / x) - log (1 + G / y) ≤ log y - log x := fun {x y} x0 y0 h => by
    have a : 0 < 1 + G / x := by positivity
    have b : 0 < 1 + G / y := by positivity
    constructor
    · exact sub_nonneg.2 (log_le_log b (by have := div_le_div_of_nonneg_left G0 x0 h; linarith only [this]))
    · rw [← log_div a.ne' b.ne', ← log_div y0.ne' x0.ne']
      refine log_le_log (div_pos a b) ?_
      rw [div_le_div_iff₀ b x0, show (1 + G / x) * x = x + G by field_simp, show y * (1 + G / y) = y + G by field_simp]
      linarith only [h]
  rcases le_total x y with h | h
  · obtain ⟨a, b⟩ := key x0 y0 h
    rw [abs_of_nonneg a, abs_sub_comm]; exact b.trans (le_abs_self _)
  · obtain ⟨a, b⟩ := key y0 x0 h
    rw [abs_sub_comm, abs_of_nonneg a]; exact b.trans (le_abs_self _)

/-- `D² - b² = (1 - n sin²φ)(1 - m sin²φ/n)`, with `C = cos φ`, `σ = sin²φ`. -/
theorem sq_diff {n m σ C Δ : ℝ} (hn : n ≠ 0) (hC : C ^ 2 = 1 - σ) (hΔ : Δ ^ 2 = 1 - m * σ) :
    (Δ * C) ^ 2 - (n - 1) * (1 - m / n) * σ = (1 - n * σ) * (1 - m / n * σ) := by
  rw [mul_pow, hC, hΔ]; field_simp; ring

/-- `x/(1 + x²) ≤ arctan x`. -/
theorem le_arctan {x : ℝ} (x0 : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  have a := sin_le (arctan_nonneg.2 x0)
  have b : sin (arctan x) * cos (arctan x) ≤ sin (arctan x) :=
    mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi (arctan_nonneg.2 x0) (by linarith only [arctan_lt_pi_div_two x, pi_pos])) (cos_le_one _)
  have e : sin (arctan x) * cos (arctan x) = x / (1 + x ^ 2) := by
    have q := mul_self_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
    rw [sin_arctan, cos_arctan, div_mul_div_comm, mul_one, q]
  linarith only [a, b, e]

theorem clamp_near {w w' δ γ : ℝ} (h : |w' - w| ≤ δ) (γ1 : γ ≤ δ) : abs (max |w'| γ - |w|) ≤ δ := by
  have a := abs_le.1 (abs_abs_sub_abs_le_abs_sub w' w |>.trans h)
  rw [abs_le]
  constructor
  · linarith only [a.1, le_max_left |w'| γ]
  · refine sub_le_iff_le_add.2 (max_le (by linarith only [a.2]) (by linarith only [γ1, abs_nonneg w]))

/-- **The clamp.** `δ` bounds the error of `w'`; `γ`, below which `|w'|` is not used, is at most `δ`, and at least `δ/2^14` where
that matters. -/
theorem log_clamp {G w w' δ γ : ℝ} (G0 : 0 ≤ G) (w0 : w ≠ 0) (h : |w' - w| ≤ δ) (γ0 : 0 < γ) (γ1 : γ ≤ δ) (γ2 : |w| < 2 * δ → δ ≤ 2 ^ 14 * γ) :
    |log (1 + G / max |w'| γ) - log (1 + G / |w|)| ≤ 22 * (δ / |w|) := by
  have W0 : 0 < |w| := abs_pos.2 w0
  have δ0 : 0 < δ := γ0.trans_le γ1
  have M0 : 0 < max |w'| γ := lt_max_of_lt_right γ0
  have hd := clamp_near h γ1
  refine (log_G G0 M0 W0).trans ?_
  rcases le_or_gt (2 * δ) |w| with c | c
  · refine (log_ratio M0 W0).trans (max_le ?_ ?_)
    · have : |w| / 2 ≤ max |w'| γ := by linarith only [(abs_le.1 hd).1, c]
      refine (div_le_div₀ δ0.le hd (by linarith only [W0]) this).trans ?_
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · refine (div_le_div_of_nonneg_right hd W0.le).trans ?_
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · have t : 1 / 2 < δ / |w| := by rw [lt_div_iff₀ W0]; linarith only [c]
    rw [abs_le]
    constructor
    · have k : |w| / max |w'| γ ≤ 2 ^ 15 := by
        rw [div_le_iff₀ M0]
        have := mul_le_mul_of_nonneg_left (le_max_right |w'| γ) (by norm_num : (0 : ℝ) ≤ 2 ^ 15)
        linarith only [this, γ2 c, c]
      have l := log_le_log (div_pos W0 M0) k
      rw [log_div W0.ne' M0.ne', log_pow] at l
      have := log_two_lt_d9
      push_cast at l
      linarith only [l, this, t]
    · have := log_le_sub_one_of_pos (div_pos M0 W0)
      rw [log_div M0.ne' W0.ne'] at this
      have e : max |w'| γ / |w| ≤ 1 + δ / |w| := by
        rw [div_le_iff₀ W0, add_mul, div_mul_cancel₀ _ W0.ne']; linarith only [(abs_le.1 hd).2]
      linarith only [this, e, t]

end Mathri.Real
