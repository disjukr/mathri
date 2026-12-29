/-
The integral `cJ` of `Mathri.Special.Real.CelInt` at the end of the iteration: for `a ≥ b` between `Z/a` and `Z/b`,
`Z = (π/2)(A a + W)/(a + P)` (`cJ_bounds`); and the iteration (`CS`), whose ratio `a/b` six steps bring from `2^12` to `1` within
`2^-43` (`cs_gap`).
-/
module

public import Mathri.Special.Real.CelInt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

variable {a b P A W : ℝ}

private theorem int_inv (ha : 0 < a) (hP : 0 < P) : ∫ θ in (0 : ℝ)..π / 2, (gD a P θ)⁻¹ = π / (2 * (a * P)) := by
  have c : Continuous fun θ => (gD a P θ)⁻¹ := (gD_continuous a P).inv₀ fun θ => (gD_pos ha hP θ).ne'
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2) (fun θ _ => refl_deriv ha hP θ)
    ((show Continuous fun θ => -(a * P / gD a P θ) from
      (Continuous.div continuous_const (gD_continuous a P) fun θ => (gD_pos ha hP θ).ne').neg).intervalIntegrable _ _)
  have e0 : refl a P 0 = π / 2 := by simp [refl, landen]
  have e1 : refl a P (π / 2) = 0 := by simp [refl, landen]; ring
  rw [e0, e1, show (fun θ => -(a * P / gD a P θ)) = fun θ => -(a * P) * (gD a P θ)⁻¹ by funext θ; ring, integral_const_mul] at h
  rw [eq_div_iff (by positivity)]
  linarith only [h]

/-- The integral of the quotient. -/
theorem cR_integral (ha : 0 < a) (hP : 0 < P) (A W : ℝ) :
    ∫ θ in (0 : ℝ)..π / 2, cR a P A W θ = π / 2 * ((A * a + W) / (a + P)) := by
  have cc : Continuous fun θ => cos θ ^ 2 * (gD a P θ)⁻¹ :=
    (by fun_prop : Continuous fun θ => cos θ ^ 2).mul ((gD_continuous a P).inv₀ fun θ => (gD_pos ha hP θ).ne')
  have cs : Continuous fun θ => sin θ ^ 2 * (gD a P θ)⁻¹ :=
    (by fun_prop : Continuous fun θ => sin θ ^ 2).mul ((gD_continuous a P).inv₀ fun θ => (gD_pos ha hP θ).ne')
  have ic := cc.intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 2)
  have is := cs.intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 2)
  have h1 : (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (gD a P θ)⁻¹) + ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (gD a P θ)⁻¹ = π / (2 * (a * P)) := by
    rw [← integral_add ic is, ← int_inv ha hP]
    congr 1; funext θ
    rw [← add_mul, add_comm, sin_sq_add_cos_sq, one_mul]
  have h2 : a ^ 2 * (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (gD a P θ)⁻¹) + P ^ 2 * ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (gD a P θ)⁻¹ = π / 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ic.const_mul _) (is.const_mul _)]
    have : ∀ θ : ℝ, a ^ 2 * (cos θ ^ 2 * (gD a P θ)⁻¹) + P ^ 2 * (sin θ ^ 2 * (gD a P θ)⁻¹) = 1 := fun θ => by
      rw [← mul_assoc, ← mul_assoc, ← add_mul]; exact mul_inv_cancel₀ (gD_pos ha hP θ).ne'
    simp only [this]; simp
  have hc : (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (gD a P θ)⁻¹) = π / (2 * (a * (a + P))) := by
    by_cases e : a = P
    · subst e
      have : ∀ θ : ℝ, cos θ ^ 2 * (gD a a θ)⁻¹ = (a ^ 2)⁻¹ * cos θ ^ 2 := fun θ => by
        rw [show gD a a θ = a ^ 2 * (sin θ ^ 2 + cos θ ^ 2) by unfold gD; ring, sin_sq_add_cos_sq, mul_one, mul_comm]
      simp only [this]
      rw [integral_const_mul, integral_cos_sq]
      simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero]
      field_simp; ring
    · have d : a - P ≠ 0 := sub_ne_zero.2 e
      generalize (∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (gD a P θ)⁻¹) = X at h1 h2 ⊢
      generalize (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (gD a P θ)⁻¹) = Y at h1 h2
      have sp : a + P ≠ 0 := by positivity
      have hY : Y = π / (2 * (a * P)) - X := by linarith only [h1]
      rw [hY] at h2
      have k : (a - P) * ((a + P) * X) = (a - P) * (π / (2 * a)) := by
        have : P ^ 2 * (π / (2 * (a * P))) = P * π / (2 * a) := by field_simp
        have t : π / 2 = a * π / (2 * a) := by field_simp
        have g : (a - P) * (π / (2 * a)) = a * π / (2 * a) - P * π / (2 * a) := by ring
        rw [g, ← t, ← this]; linarith only [h2]
      have k' := mul_left_cancel₀ d k
      rw [eq_div_iff (by positivity)]
      rw [eq_div_iff (by positivity)] at k'
      linarith only [k']
  have e : ∀ θ, cR a P A W θ = A * a ^ 2 * (cos θ ^ 2 * (gD a P θ)⁻¹) + W * P * (sin θ ^ 2 * (gD a P θ)⁻¹) := fun θ => by
    unfold cR; rw [div_eq_mul_inv]; unfold gD; ring
  simp only [e]
  rw [integral_add (ic.const_mul _) (is.const_mul _), integral_const_mul, integral_const_mul,
    show (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (gD a P θ)⁻¹) = π / (2 * (a * P)) - π / (2 * (a * (a + P))) by linarith only [h1, hc], hc]
  field_simp
  ring

/-- **The integral at the end.** -/
theorem cJ_bounds (hb : 0 < b) (hab : b ≤ a) (hP : 0 < P) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    π / 2 * ((A * a + W) / (a + P)) / a ≤ cJ a b P A W ∧ cJ a b P A W ≤ π / 2 * ((A * a + W) / (a + P)) / b := by
  have ha := hb.trans_le hab
  have c := (cR_continuous ha hP A W).mul (gD_inv_continuous ha hb)
  have cr := cR_continuous ha hP A W
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have r0 : ∀ θ, 0 ≤ cR a P A W θ := fun θ => by unfold cR; positivity
  have b1 : ∀ θ, b ≤ √(gD a b θ) ∧ √(gD a b θ) ≤ a := fun θ => by
    have t := sin_sq_add_cos_sq θ
    have q : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hab 2
    have k1 := mul_le_mul_of_nonneg_right q (sq_nonneg (cos θ))
    have k2 := mul_le_mul_of_nonneg_right q (sq_nonneg (sin θ))
    have e : ∀ z : ℝ, z ^ 2 = z ^ 2 * cos θ ^ 2 + z ^ 2 * sin θ ^ 2 := fun z => by
      rw [← mul_add, add_comm, t, mul_one]
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      rw [e b]; unfold gD; linarith only [k1]
    · refine Real.sqrt_le_iff.2 ⟨ha.le, ?_⟩
      rw [e a]; unfold gD; linarith only [k2]
  rw [← cR_integral ha hP A W, div_eq_mul_inv _ a, div_eq_mul_inv _ b, ← integral_mul_const, ← integral_mul_const]
  exact ⟨integral_mono_on hp ((cr.mul_const _).intervalIntegrable _ _) (c.intervalIntegrable _ _) fun θ _ =>
      mul_le_mul_of_nonneg_left (inv_anti₀ (hb.trans_le (b1 θ).1) (b1 θ).2) (r0 θ),
    integral_mono_on hp (c.intervalIntegrable _ _) ((cr.mul_const _).intervalIntegrable _ _) fun θ _ =>
      mul_le_mul_of_nonneg_left (inv_anti₀ hb (b1 θ).1) (r0 θ)⟩

/-! ## The iteration -/

/-- A state. -/
structure CS where
  a : ℝ
  b : ℝ
  P : ℝ
  A : ℝ
  W : ℝ

noncomputable def CS.next (s : CS) : CS :=
  ⟨(s.a + s.b) / 2, √(s.a * s.b), (s.P + s.a * s.b / s.P) / 2, (s.A + s.W / s.P) / 2, (s.A * (s.a * s.b / s.P) + s.W) / 2⟩

/-- What the states satisfy, with `a ≤ R b`. -/
structure CS.Ok (s : CS) (R : ℝ) : Prop where
  b0 : 0 < s.b
  ab : s.b ≤ s.a
  gap : s.a ≤ R * s.b
  P0 : 0 < s.P
  A0 : 0 ≤ s.A
  W0 : 0 ≤ s.W

noncomputable def CS.J (s : CS) : ℝ := cJ s.a s.b s.P s.A s.W

theorem CS.Ok.a0 {s : CS} {R : ℝ} (h : s.Ok R) : 0 < s.a := h.b0.trans_le h.ab

theorem CS.next_J {s : CS} {R : ℝ} (h : s.Ok R) : s.next.J = s.J := cJ_step h.a0 h.b0 h.P0 _ _

/-- The ratio after a step. -/
theorem CS.next_ok {s : CS} {R R' : ℝ} (h : s.Ok R) (hR : 1 ≤ R) (hR' : 0 ≤ R') (q : (R + 1) ^ 2 ≤ 4 * R * R' ^ 2) : s.next.Ok R' := by
  have a0 := h.a0
  have b0 := h.b0
  have P0 := h.P0
  have A0 := h.A0
  have W0 := h.W0
  have m := mul_pos a0 b0
  refine ⟨Real.sqrt_pos.2 m, ?_, ?_, ?_, ?_, ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by unfold CS.next; positivity, ?_⟩
    have := sq_nonneg (s.a - s.b)
    unfold CS.next; linarith only [this]
  · have k : (s.a + s.b) ^ 2 * R ≤ (R + 1) ^ 2 * (s.a * s.b) := by
      have t1 : 0 ≤ R * s.a - s.b := by
        have := mul_le_mul_of_nonneg_right hR a0.le
        linarith only [this, h.ab]
      have t2 := mul_nonneg t1 (sub_nonneg.2 h.gap)
      linarith only [t2]
    have k2 : (s.a + s.b) ^ 2 * R ≤ (2 * R') ^ 2 * (s.a * s.b) * R := by
      have := mul_le_mul_of_nonneg_right q m.le
      linarith only [k, this]
    have k3 := le_of_mul_le_mul_right k2 (by linarith only [hR])
    have k4 : s.a + s.b ≤ 2 * R' * √(s.a * s.b) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt m.le]; exact k3
    show (s.a + s.b) / 2 ≤ R' * √(s.a * s.b)
    linarith only [k4]
  all_goals unfold CS.next; positivity

/-- **Six steps** from `a ≤ 2^12·b`. -/
theorem cs_gap {s : CS} (h : s.Ok (2 ^ 12)) : (CS.next^[6] s).Ok (1 + 1 / 2 ^ 43) ∧ (CS.next^[6] s).J = s.J := by
  have h1 := CS.next_ok h (R' := 3201 / 100) (by norm_num) (by norm_num) (by norm_num)
  have h2 := CS.next_ok h1 (R' := 2918 / 1000) (by norm_num) (by norm_num) (by norm_num)
  have h3 := CS.next_ok h2 (R' := 11469 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have h4 := CS.next_ok h3 (R' := 1002351 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  have h5 := CS.next_ok h4 (R' := 1 + 7 / 10000000) (by norm_num) (by norm_num) (by norm_num)
  have h6 := CS.next_ok h5 (R' := 1 + 1 / 2 ^ 43) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h6, ?_⟩
  show s.next.next.next.next.next.next.J = s.J
  rw [CS.next_J h5, CS.next_J h4, CS.next_J h3, CS.next_J h2, CS.next_J h1, CS.next_J h]

/-- The value of the last state. -/
noncomputable def CS.Z (s : CS) : ℝ := π / 2 * ((s.A * s.a + s.W) / (s.a + s.P)) / s.a

theorem CS.Z_near {s : CS} {δ : ℝ} (h : s.Ok (1 + δ)) : 0 ≤ s.Z ∧ s.Z ≤ s.J ∧ s.J ≤ (1 + δ) * s.Z := by
  have a0 := h.a0
  have b0 := h.b0
  have P0 := h.P0
  have A0 := h.A0
  have W0 := h.W0
  obtain ⟨l, u⟩ := cJ_bounds b0 h.ab P0 A0 W0
  have n0 : 0 ≤ π / 2 * ((s.A * s.a + s.W) / (s.a + s.P)) := by positivity
  refine ⟨by unfold CS.Z; positivity, l, u.trans ?_⟩
  unfold CS.Z
  generalize π / 2 * ((s.A * s.a + s.W) / (s.a + s.P)) = X at n0 ⊢
  rw [← mul_div_assoc (1 + δ) X, div_le_div_iff₀ b0 a0]
  have := mul_le_mul_of_nonneg_left h.gap n0
  linarith only [this]

end Mathri.Real
