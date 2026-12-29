/-
The part `X` of the third kind (`Mathri.Special.Real.EllPHalf`) after `n` halvings, from `z = 1` (`incX_chain`), and the
integral that is left, about its center `β = (1 + m + 2N)/5` (`X_end`): with `T = σ/(z - βσ)`, `N·T^(3/2)` times an integral that
`Mathri.Special.Real.EllSer` expands.
-/
module

public import Mathri.Special.Real.EllPHalf
public import Mathri.Special.Real.EllCarl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {N m σ z : ℝ}

/-- `(√p + √x)(√p + √y)(√p + √z)`, `x = z - σ`, `y = z - mσ`, `p = z - Nσ`. -/
noncomputable def dZ (N m σ z : ℝ) : ℝ := (√(z - N * σ) + √(z - σ)) * (√(z - N * σ) + √(z - m * σ)) * (√(z - N * σ) + √z)

/-- `z - Nσ > 0`. -/
theorem StZ.p (h : StZ m σ z) (hN : N < 1) : 0 < z - N * σ := by
  rcases h.s0.eq_or_lt with s | s
  · rw [← s, mul_zero, sub_zero]; exact h.z0
  · have := mul_lt_mul_of_pos_right hN s
    linarith only [this, h.x]

theorem dZ_pos (h : StZ m σ z) (hN : N < 1) : 0 < dZ N m σ z := by
  have := Real.sqrt_pos.2 (h.p hN)
  unfold dZ; positivity

/-- The argument of the halving at the angle of `z`. -/
theorem tX_angZ (h : StZ m σ z) (hN : N < 1) : tX N m (angZ σ z) = σ * √σ / dZ N m σ z := by
  have z0 := h.z0
  have r0 := Real.sqrt_pos.2 z0
  have q : ∀ k : ℝ, 0 ≤ z - k * σ → √(1 - k * Real.sin (angZ σ z) ^ 2) = √(z - k * σ) / √z := fun k hk => by
    rw [h.sin_sq, ← Real.sqrt_div hk]; congr 1; field_simp
  have p0 := Real.sqrt_pos.2 (h.p hN)
  have y0 := Real.sqrt_pos.2 h.y
  have x0 := Real.sqrt_nonneg (z - σ)
  have e3 : Real.sin (angZ σ z) ^ 3 = σ * √σ / (√z) ^ 3 := by
    rw [h.sin, Real.sqrt_div h.s0, div_pow, pow_succ, Real.sq_sqrt h.s0]
  unfold tX dX dZ
  rw [e3, q N (h.p hN).le, q m h.y.le, h.cos]
  field_simp

/-- **A halving.** -/
theorem StZ.incX_next (h : StZ m σ z) (hN : N < 1) :
    incX N m (angZ σ z) = 2 * incX N m (angZ σ (nextZ m σ z)) + 2 * N * kA (N * (1 - N) * (N - m)) (σ * √σ / dZ N m σ z) := by
  rw [incX_half hN h.ang, h.hq, tX_angZ h hN]; rfl

/-- The range of the argument. -/
theorem kpos_z (h : StZ m σ z) (hN : N < 1) : 0 < 1 + N * (1 - N) * (N - m) * (σ * √σ / dZ N m σ z) ^ 2 := by
  have := tX_kpos hN h.ang
  rwa [tX_angZ h hN] at this

/-- What the halvings leave behind in `X`. -/
noncomputable def sumX (N m σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sumX N m σ n + 2 ^ n * kA (N * (1 - N) * (N - m)) (σ * √σ / dZ N m σ (zs m σ n))

theorem incX_chain (h : StZ m σ 1) (hN : N < 1) :
    ∀ n, incX N m (arcsin √σ) = 2 ^ n * incX N m (angZ σ (zs m σ n)) + 2 * N * sumX N m σ n
  | 0 => by simp [zs, angZ, sumX]
  | n + 1 => by
    rw [incX_chain h hN n, (zs_st h n).incX_next hN, pow_succ]
    simp only [zs, sumX]
    ring

/-! ## About the center -/

/-- The symmetric functions of `β - 1`, `β - m`, `β` and twice `β - N`, whose sum is 0. -/
def eS2 (m β : ℝ) : ℝ := (β - 1) * (β - m) + (β - 1) * β + (β - m) * β
def eS3 (m β : ℝ) : ℝ := (β - 1) * (β - m) * β
def eE2 (N m β : ℝ) : ℝ := eS2 m β - 3 * (β - N) ^ 2
def eE3 (N m β : ℝ) : ℝ := eS3 m β + 2 * (β - N) * eS2 m β - 2 * (β - N) ^ 3
def eE4 (N m β : ℝ) : ℝ := (2 * eS3 m β + (β - N) * eS2 m β) * (β - N)
def eE5 (N m β : ℝ) : ℝ := eS3 m β * (β - N) ^ 2

/-- **`X` about its center.** -/
theorem X_end (h : StZ m σ z) (hx : σ < z) (hN : N < 1) (hNm : N ^ 2 ≤ m) {T β : ℝ} (hβ : β = (1 + m + 2 * N) / 5)
    (hT : T = σ / (z - β * σ)) :
    incX N m (angZ σ z) = N * (T * √T) * ∫ w in (0 : ℝ)..1, w ^ 2 *
      (√(1 - (-(eE2 N m β * T ^ 2 * (w ^ 2) ^ 2 + eE3 N m β * T ^ 3 * (w ^ 2) ^ 3 + eE4 N m β * T ^ 4 * (w ^ 2) ^ 4 +
        eE5 N m β * T ^ 5 * (w ^ 2) ^ 5))))⁻¹ := by
  have b0 : 0 ≤ β := by rw [hβ]; nlinarith only [sq_nonneg (1 + N), hNm]
  have b1 : β < 1 := by rw [hβ]; linarith only [h.m1, hN]
  have δ0 : 0 < min 1 (1 - N) := lt_min one_pos (by linarith only [hN])
  have mx : ∀ s, 0 ≤ s → s ≤ 1 → max (1 - N * s) (min 1 (1 - N)) = 1 - N * s := fun s h0 h1 => by
    refine max_eq_left ?_
    rcases le_total 0 N with k | k
    · have := mul_le_mul_of_nonneg_left h1 k; exact (min_le_right _ _).trans (by linarith only [this])
    · have := mul_nonneg (neg_nonneg.2 k) h0; exact (min_le_left _ _).trans (by linarith only [this])
  have cg : Continuous fun s : ℝ => N * s / max (1 - N * s) (min 1 (1 - N)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun s => (lt_max_of_lt_right δ0).ne'
  have c := center h hx b0 b1 cg
  rw [← hT] at c
  have ha := h.ang
  have e1 : incX N m (angZ σ z) = ∫ θ in (0 : ℝ)..angZ σ z,
      N * Real.sin θ ^ 2 / max (1 - N * Real.sin θ ^ 2) (min 1 (1 - N)) * (√(1 - m * Real.sin θ ^ 2))⁻¹ := by
    refine integral_congr fun θ _ => ?_
    rw [mx _ (sq_nonneg _) (sin_sq_le_one θ), mul_inv, div_eq_mul_inv]
    ring
  have A0 : 0 < z - β * σ := by nlinarith only [h.s0, hx, b1]
  have T0 : 0 ≤ T := by rw [hT]; exact div_nonneg h.s0 A0.le
  rw [e1, c, show N * (T * √T) = √T * (N * T) by ring, mul_assoc (√T), ← integral_const_mul (N * T)]
  congr 1
  refine integral_congr fun w hw => ?_
  rw [uIcc_of_le zero_le_one] at hw
  obtain ⟨p1, p2, p3⟩ := cen_pos h hx b0 b1 hw
  have H := cenH_pos h hx b0 b1 hw
  rw [← hT] at p1 p2 p3 H
  have v0 : 0 ≤ T * w ^ 2 := mul_nonneg T0 (sq_nonneg w)
  have s0 : 0 ≤ T * w ^ 2 / (1 + β * T * w ^ 2) := div_nonneg v0 p3.le
  have s1 : T * w ^ 2 / (1 + β * T * w ^ 2) ≤ 1 := (div_le_one p3).2 (by linarith only [p1])
  have p4 : 0 < 1 + (β - N) * T * w ^ 2 := by
    have := mul_nonneg (by linarith only [hN] : 0 ≤ 1 - N) v0; linarith only [this, p1]
  rw [mx _ s0 s1, show 1 - (-(eE2 N m β * T ^ 2 * (w ^ 2) ^ 2 + eE3 N m β * T ^ 3 * (w ^ 2) ^ 3 + eE4 N m β * T ^ 4 * (w ^ 2) ^ 4 +
        eE5 N m β * T ^ 5 * (w ^ 2) ^ 5)) = cenH m β T (w ^ 2) * (1 + (β - N) * T * w ^ 2) ^ 2 by
    have : m = 5 * β - 1 - 2 * N := by rw [hβ]; ring
    unfold cenH eE2 eE3 eE4 eE5 eS3 eS2; rw [this]; ring, Real.sqrt_mul H.le, Real.sqrt_sq p4.le, mul_inv]
  rw [show N * (T * w ^ 2 / (1 + β * T * w ^ 2)) / (1 - N * (T * w ^ 2 / (1 + β * T * w ^ 2))) = N * T * w ^ 2 * (1 + (β - N) * T * w ^ 2)⁻¹ by
    rw [show 1 - N * (T * w ^ 2 / (1 + β * T * w ^ 2)) = (1 + (β - N) * T * w ^ 2) / (1 + β * T * w ^ 2) by field_simp; ring]
    field_simp]
  ring

end Mathri.Real
