/-
Gauss's transformation (`Mathri.Special.Real.EllGauss`) without the angles, as a program computes it: everything is
scaled by a common factor, so that the sine of the angle is `a·s/U`, its cosine `C/U` and `Δ` is `V/U`, where `s` is the
same all along:

    U' = (U + V)/2    C' = C·(A + B)/2/√(AB), A = U + as, B = V + bs    V'² = C'² + ab·s²

(`GSt.next`). No step subtracts. What the step does to the integrals is `GSt.G_next` and `GSt.J_next`.
-/
module

public import Mathri.Special.Real.EllGauss
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

/-- The scaled values. -/
structure GSt (s a b U V C : ℝ) : Prop where
  s0 : 0 ≤ s
  b0 : 0 < b
  ab : b ≤ a
  U0 : 0 < U
  V0 : 0 < V
  C0 : 0 ≤ C
  hU : U ^ 2 = a ^ 2 * s ^ 2 + C ^ 2
  hV : V ^ 2 = b ^ 2 * s ^ 2 + C ^ 2

/-- The angle of the scaled values. -/
noncomputable def gAng (s a U : ℝ) : ℝ := arcsin (a * s / U)

/-- The next `C`. -/
noncomputable def gC (s a b U V C : ℝ) : ℝ := C * ((U + a * s + (V + b * s)) / 2) / √((U + a * s) * (V + b * s))

/-- The next `V`. -/
noncomputable def gV (s a b U V C : ℝ) : ℝ := √(gC s a b U V C ^ 2 + a * b * s ^ 2)

variable {s a b U V C : ℝ}

theorem GSt.a0 (h : GSt s a b U V C) : 0 < a := h.b0.trans_le h.ab

theorem GSt.sin_nonneg (h : GSt s a b U V C) : 0 ≤ a * s / U := div_nonneg (mul_nonneg h.a0.le h.s0) h.U0.le

theorem GSt.sin_le (h : GSt s a b U V C) : a * s / U ≤ 1 := by
  rw [div_le_one h.U0]
  refine le_of_sq_le_sq ?_ h.U0.le
  rw [h.hU, mul_pow]; linarith only [sq_nonneg C]

theorem GSt.sin (h : GSt s a b U V C) : Real.sin (gAng s a U) = a * s / U :=
  sin_arcsin (by linarith only [h.sin_nonneg]) h.sin_le

theorem GSt.cos (h : GSt s a b U V C) : Real.cos (gAng s a U) = C / U := by
  have u := h.U0.ne'
  unfold gAng
  rw [cos_arcsin, show 1 - (a * s / U) ^ 2 = (C / U) ^ 2 by field_simp; linear_combination h.hU]
  exact Real.sqrt_sq (div_nonneg h.C0 h.U0.le)

theorem GSt.ang_nonneg (h : GSt s a b U V C) : 0 ≤ gAng s a U := arcsin_nonneg.2 h.sin_nonneg

theorem GSt.ang_le (_ : GSt s a b U V C) : gAng s a U ≤ π / 2 := arcsin_le_pi_div_two _

theorem GSt.root (h : GSt s a b U V C) : √(gD a b (gAng s a U)) = a * V / U := by
  have u := h.U0.ne'
  unfold gD
  rw [h.sin, h.cos, show a ^ 2 * (C / U) ^ 2 + b ^ 2 * (a * s / U) ^ 2 = (a * V / U) ^ 2 by
    field_simp; linear_combination -a ^ 2 * h.hV]
  have := h.a0; have := h.V0; have := h.U0
  exact Real.sqrt_sq (by positivity)

theorem GSt.gauS (h : GSt s a b U V C) : Mathri.Real.gauS a b (gAng s a U) = (a + b) / 2 * s / ((U + V) / 2) := by
  have := h.a0; have := h.V0; have := h.U0
  unfold Mathri.Real.gauS
  rw [h.root, h.sin]; field_simp

theorem GSt.A0 (h : GSt s a b U V C) : 0 < U + a * s := add_pos_of_pos_of_nonneg h.U0 (mul_nonneg h.a0.le h.s0)

theorem GSt.B0 (h : GSt s a b U V C) : 0 < V + b * s := add_pos_of_pos_of_nonneg h.V0 (mul_nonneg h.b0.le h.s0)

theorem GSt.gC_sq (h : GSt s a b U V C) :
    gC s a b U V C ^ 2 = C ^ 2 * ((U + a * s + (V + b * s)) / 2) ^ 2 / ((U + a * s) * (V + b * s)) := by
  unfold gC
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg h.A0.le h.B0.le)]

/-- **The step.** -/
theorem GSt.next (h : GSt s a b U V C) :
    GSt s ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C) := by
  have a0 := h.a0; have b0 := h.b0; have U0 := h.U0; have V0 := h.V0; have C0 := h.C0
  have A0 := h.A0; have B0 := h.B0
  have e : ((U + V) / 2) ^ 2 = ((a + b) / 2) ^ 2 * s ^ 2 + gC s a b U V C ^ 2 := by
    have eA : U - a * s = C ^ 2 / (U + a * s) := by rw [eq_div_iff A0.ne']; linear_combination h.hU
    have eB : V - b * s = C ^ 2 / (V + b * s) := by rw [eq_div_iff B0.ne']; linear_combination h.hV
    have k : (U + V) / 2 - (a + b) / 2 * s = (C ^ 2 / (U + a * s) + C ^ 2 / (V + b * s)) / 2 := by
      rw [← eA, ← eB]; ring
    have : ((U + V) / 2) ^ 2 - ((a + b) / 2) ^ 2 * s ^ 2 =
        ((U + V) / 2 - (a + b) / 2 * s) * ((U + a * s + (V + b * s)) / 2) := by ring
    rw [h.gC_sq, ← sub_eq_iff_eq_add', this, k]
    clear this k eA eB
    generalize U + a * s = A at *
    generalize V + b * s = B at *
    field_simp; ring
  have c0 : 0 ≤ gC s a b U V C := by unfold gC; positivity
  have v0 : 0 < gC s a b U V C ^ 2 + a * b * s ^ 2 := by
    rcases h.s0.eq_or_lt with z | z
    · rw [← z] at e ⊢
      have : 0 < ((U + V) / 2) ^ 2 := by positivity
      linarith only [this, e]
    · positivity
  refine ⟨h.s0, by positivity, ?_, by positivity, Real.sqrt_pos.2 v0, c0, e, ?_⟩
  · rw [Real.sqrt_le_left (by positivity)]
    linarith only [sq_nonneg (a - b)]
  · unfold gV; rw [Real.sq_sqrt v0.le, Real.sq_sqrt (by positivity)]; ring

theorem GSt.gauA (h : GSt s a b U V C) : Mathri.Real.gauA a b (gAng s a U) = gAng s ((a + b) / 2) ((U + V) / 2) := by
  unfold Mathri.Real.gauA; rw [h.gauS]; rfl

theorem GSt.G_next (h : GSt s a b U V C) :
    gauG a b (gAng s a U) = gauG ((a + b) / 2) √(a * b) (gAng s ((a + b) / 2) ((U + V) / 2)) := by
  rw [gauG_step h.b0 h.ab h.ang_nonneg h.ang_le, h.gauA]

theorem GSt.J_next (h : GSt s a b U V C) :
    gauJ a b (gAng s a U) = 2 * gauJ ((a + b) / 2) √(a * b) (gAng s ((a + b) / 2) ((U + V) / 2)) -
      a * b * gauG a b (gAng s a U) + (a ^ 2 - b ^ 2) * s * C / (U * (U + V)) := by
  have := h.a0; have := h.V0; have := h.U0
  rw [gauJ_step h.b0 h.ab h.ang_nonneg h.ang_le, h.gauA, ← h.G_next, h.gauS, h.cos]
  field_simp; ring

/-- `(a - b)/2` and `(U - V)/2` of the next step without cancellation, `c² = a² - b²`. -/
theorem GSt.half_sub (h : GSt s a b U V C) :
    (a - b) / 2 = (a ^ 2 - b ^ 2) / (2 * (a + b)) ∧ (U - V) / 2 = (a ^ 2 - b ^ 2) * s ^ 2 / (2 * (U + V)) := by
  have := h.a0; have := h.b0; have := h.V0; have := h.U0
  constructor
  · field_simp; ring
  · field_simp; linear_combination h.hU - h.hV

/-- The next `C²` as a small change of `C²`, `w = (U - V)/2 + (a - b)/2·s`. -/
theorem GSt.gC_near (h : GSt s a b U V C) {w : ℝ} (hw : w = (U - V) / 2 + (a - b) / 2 * s) :
    gC s a b U V C ^ 2 = C ^ 2 * (1 + w ^ 2 / ((U + a * s) * (U + a * s - 2 * w))) := by
  have A0 := h.A0; have B0 := h.B0
  have e : U + a * s - 2 * w = V + b * s := by rw [hw]; ring
  rw [h.gC_sq, e, show w = (U + a * s - (V + b * s)) / 2 by rw [hw]; ring]
  generalize U + a * s = A at *
  generalize V + b * s = B at *
  field_simp; ring

/-- The angle the state adds: `tan((θ' - θ)/2)` of an angle `θ` with the sine `s/ρ` and the cosine `c/ρ`. -/
theorem GSt.tan_half (h : GSt s a b U V C) {c ρ θ : ℝ} (ρ0 : 0 < ρ) (h1 : Real.sin θ = s / ρ) (h2 : Real.cos θ = c / ρ) :
    Real.sin (gAng s a U - θ) = s * (a * c - C) / (ρ * U) ∧ Real.cos (gAng s a U - θ) = (c * C + a * s ^ 2) / (ρ * U) := by
  have := h.U0
  rw [Real.sin_sub, Real.cos_sub, h.sin, h.cos, h1, h2]
  constructor <;> field_simp

end Mathri.Real
