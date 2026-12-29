/-
The form of `K_v` for small `x`. With `t = x/2`, `y = x²/4`, `v = n + μ` and `Φ = (1 - t^(2μ))/(2μ)` (`-ln t` for `μ = 0`), put
`k(x) = t^(-v)·(H(y) + y^n·G(y)·Φ)`. For any `H`, `G` the residual of Bessel's equation is
`x·(x·k')' - (x² + v²)·k = 4y·t^(-v)·(R₁ + y^n·Φ·R₂)`, `R₁ = y·H'' + (1-v)·H' - H - y^(n-1)·(n·G/2 + y·G')`,
`R₂ = y·G'' + (1+v)·G' - G` (`sD_has`). Nothing is divided by `μ`, and `Φ = ∫ t..1, s^(2μ-1)` (`phi_int`) goes through `μ = 0`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

/-- `Φ`. -/
noncomputable def phi (μ t : ℝ) : ℝ := if μ = 0 then -Real.log t else (1 - t ^ (2 * μ)) / (2 * μ)

/-- `t·Φ' = 2μ·Φ - 1`. -/
theorem phi_has (μ : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (phi μ) ((2 * μ * phi μ t - 1) / t) t := by
  by_cases h : μ = 0
  · have e : phi μ = fun t => -Real.log t := by funext t; rw [phi, ite_eq_left h]
    rw [e]
    exact (Real.hasDerivAt_log ht.ne').neg.congr_deriv (by rw [h]; field_simp; ring)
  · have e : phi μ = fun t => (1 - t ^ (2 * μ)) / (2 * μ) := by funext t; rw [phi, ite_eq_right h]
    rw [e]
    refine (((Real.hasDerivAt_rpow_const (p := 2 * μ) (.inl ht.ne')).const_sub 1).div_const (2 * μ)).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne']
    field_simp
    ring

/-- **`Φ` is one integral for every `μ`.** -/
theorem phi_int (μ : ℝ) {t : ℝ} (ht : 0 < t) : phi μ t = ∫ s in t..1, s ^ (2 * μ - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc t 1 := by
    rw [Set.mem_uIcc]; rintro (h | h)
    · linarith only [ht, h.1]
    · linarith only [h.1]
  by_cases h : μ = 0
  · have : ∀ s : ℝ, s ^ (2 * μ - 1) = s⁻¹ := fun s => by rw [h, mul_zero, zero_sub, Real.rpow_neg_one]
    simp only [this]
    rw [integral_inv h0, phi, ite_eq_left h, one_div, Real.log_inv]
  · rw [integral_rpow (.inr ⟨fun e => h (by linarith only [e]), h0⟩), phi, ite_eq_right h, Real.one_rpow, sub_add_cancel]

theorem phi_nonneg (μ : ℝ) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : 0 ≤ phi μ t := by
  rw [phi_int μ ht]
  exact intervalIntegral.integral_nonneg h1 fun s hs => Real.rpow_nonneg (ht.le.trans hs.1) _

variable (v : ℝ) (n : ℕ) (H H₁ H₂ G G₁ G₂ : ℝ → ℝ)

/-- `k(x)`. -/
noncomputable def sK (x : ℝ) : ℝ :=
  (x / 2) ^ (-v) * (H (x ^ 2 / 4) + (x ^ 2 / 4) ^ n * G (x ^ 2 / 4) * phi (v - n) (x / 2))

/-- `x·k'`. -/
noncomputable def sD (x : ℝ) : ℝ :=
  (x / 2) ^ (-v) * (2 * (x ^ 2 / 4) * H₁ (x ^ 2 / 4) - v * H (x ^ 2 / 4) - (x ^ 2 / 4) ^ n * G (x ^ 2 / 4)
    + (x ^ 2 / 4) ^ n * ((v * G (x ^ 2 / 4)) + 2 * (x ^ 2 / 4) * G₁ (x ^ 2 / 4)) * phi (v - n) (x / 2))

/-- `R₁` at `y`. -/
noncomputable def sR1 (y : ℝ) : ℝ := y * H₂ y + (1 - v) * H₁ y - H y - (n / 2 * y ^ (n - 1) * G y + y ^ n * G₁ y)

/-- `R₂` at `y`. -/
noncomputable def sR2 (y : ℝ) : ℝ := y * G₂ y + (1 + v) * G₁ y - G y

variable {v n H H₁ H₂ G G₁ G₂}

private theorem y_has (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (x / 2) x :=
  ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by norm_num; ring)

private theorem t_has (x : ℝ) : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2

private theorem pw_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => (x / 2) ^ (-v)) (-v / x * (x / 2) ^ (-v)) x := by
  refine ((t_has x).rpow_const (p := -v) (.inl (half_pos hx).ne')).congr_deriv ?_
  rw [Real.rpow_sub_one (half_pos hx).ne']; field_simp

private theorem yn_has (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => (x ^ 2 / 4) ^ n) (2 * n / x * (x ^ 2 / 4) ^ n) x := by
  refine ((y_has x).pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring

private theorem ph_has (μ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => phi μ (x / 2)) ((2 * μ * phi μ (x / 2) - 1) / x) x := by
  refine ((phi_has μ (half_pos hx)).comp x (t_has x)).congr_deriv ?_
  field_simp

theorem sK_has (hH : ∀ y, HasDerivAt H (H₁ y) y) (hG : ∀ y, HasDerivAt G (G₁ y) y) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sK v n H G) (sD v n H H₁ G G₁ x / x) x := by
  have h := (pw_has v hx).mul (((hH _).comp x (y_has x)).add
    (((yn_has n hx).mul ((hG _).comp x (y_has x))).mul (ph_has (v - n) hx)))
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, sD]
  field_simp
  ring

/-- **The residual of the equation.** -/
theorem sD_has (hH : ∀ y, HasDerivAt H (H₁ y) y) (hH' : ∀ y, HasDerivAt H₁ (H₂ y) y) (hG : ∀ y, HasDerivAt G (G₁ y) y)
    (hG' : ∀ y, HasDerivAt G₁ (G₂ y) y) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sD v n H H₁ G G₁) ((x ^ 2 + v ^ 2) / x * sK v n H G x
      + x * ((x / 2) ^ (-v) * (sR1 v n H H₁ H₂ G G₁ (x ^ 2 / 4)
        + (x ^ 2 / 4) ^ n * phi (v - n) (x / 2) * sR2 v G G₁ G₂ (x ^ 2 / 4)))) x := by
  have y1 := (y_has x).const_mul 2
  have a1 := y1.mul ((hH' _).comp x (y_has x))
  have a2 := ((hH _).comp x (y_has x)).const_mul v
  have a3 := (yn_has n hx).mul ((hG _).comp x (y_has x))
  have a4 := ((hG _).comp x (y_has x)).const_mul v
  have a5 := y1.mul ((hG' _).comp x (y_has x))
  have h := (pw_has v hx).mul (((a1.sub a2).sub a3).add (((yn_has n hx).mul (a4.add a5)).mul (ph_has (v - n) hx)))
  refine h.congr_deriv ?_
  have e : (n : ℝ) / 2 * (x ^ 2 / 4) ^ (n - 1) = 2 * n / x ^ 2 * (x ^ 2 / 4) ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, sK, sR1, sR2, e]
  generalize (x ^ 2 / 4) ^ n = z
  generalize (x / 2) ^ (-v) = w
  generalize phi (v - n) (x / 2) = p
  generalize H (x ^ 2 / 4) = h₀
  generalize H₁ (x ^ 2 / 4) = h₁
  generalize H₂ (x ^ 2 / 4) = h₂
  generalize G (x ^ 2 / 4) = g₀
  generalize G₁ (x ^ 2 / 4) = g₁
  generalize G₂ (x ^ 2 / 4) = g₂
  field_simp
  ring

end Mathri.Special.BesselV
