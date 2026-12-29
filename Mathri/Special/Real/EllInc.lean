/-
The incomplete elliptic integrals of the first and second kind, of the parameter `m = k²`:
`F(φ) = ∫₀^φ dθ/√(1 - m sin²θ)` (`incF`) and `E(φ) = ∫₀^φ √(1 - m sin²θ) dθ` (`incE`), and the halving of the
argument that is Carlson's duplication theorem: `sin²φ' = (1 - cos φ)/(1 + Δ(φ))` gives

    F(φ) = 2·F(φ')        E(φ) = 2·E(φ') - m·sin²φ'·sin φ

(`incF_half`, `incE_half`), by the derivatives of both sides.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

/-- `F(φ)` of the parameter `m`. -/
noncomputable def incF (m φ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, (√(1 - m * sin θ ^ 2))⁻¹

/-- `E(φ)` of the parameter `m`. -/
noncomputable def incE (m φ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, √(1 - m * sin θ ^ 2)

/-- `sin²` of the halved angle. -/
noncomputable def hq (m θ : ℝ) : ℝ := (1 - cos θ) / (1 + √(1 - m * sin θ ^ 2))

variable {m φ : ℝ}

/-- What the angles of an integral satisfy. -/
structure Ang (m φ : ℝ) : Prop where
  m0 : 0 ≤ m
  m1 : m ≤ 1
  p0 : 0 ≤ φ
  p1 : φ ≤ π / 2
  d : 0 < 1 - m * sin φ ^ 2

theorem Ang.sub (h : Ang m φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) : Ang m θ := by
  refine ⟨h.m0, h.m1, h0, h1.trans h.p1, ?_⟩
  have s0 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [h1, h.p1, pi_pos])
  have s1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0, pi_pos]) h.p1 h1
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s1 2) h.m0
  linarith only [this, h.d]

/-- The algebra of the halving: `c = cos θ`, `s = sin θ`, `D = Δ(θ)`. -/
private theorem alg {c s D : ℝ} (hs : s ^ 2 = 1 - c ^ 2) (hD : D ^ 2 = 1 - m * s ^ 2) (c0 : 0 ≤ c) (D0 : 0 < D) :
    1 - (1 - c) / (1 + D) = (D + c) / (1 + D) ∧ 1 - m * ((1 - c) / (1 + D)) = (D + c) / (1 + c) ∧
      (s * (1 + D) - (1 - c) * (-(m * s * c) / D)) / (1 + D) ^ 2 * D = s * (D + c) / ((1 + c) * (1 + D)) := by
  have h1 : (1 + D) ≠ 0 := by positivity
  have h2 : (1 + c) ≠ 0 := by positivity
  have h3 := D0.ne'
  have k : m * (1 - c) * (1 + c) = (1 - D) * (1 + D) := by rw [hs] at hD; linear_combination hD
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · field_simp; linear_combination -k
  · field_simp
    linear_combination s * c * k

private theorem hq_facts (h : Ang m φ) (p : 0 < φ) :
    0 < hq m φ ∧ hq m φ < 1 ∧ 0 < 1 - m * hq m φ ∧
      √(hq m φ) * √(1 - hq m φ) * √(1 - m * hq m φ) =
        sin φ * (√(1 - m * sin φ ^ 2) + cos φ) / ((1 + cos φ) * (1 + √(1 - m * sin φ ^ 2))) := by
  have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := φ) (by linarith only [p, pi_pos]) h.p1
  have c1 : cos φ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h.p1 p
    rwa [cos_zero] at this
  have s0 := sin_pos_of_pos_of_lt_pi p (by linarith only [h.p1, pi_pos])
  have D0 := Real.sqrt_pos.2 h.d
  have hD := Real.sq_sqrt h.d.le
  obtain ⟨a1, a2, -⟩ := alg (m := m) (sin_sq φ) hD c0 D0
  set D := √(1 - m * sin φ ^ 2)
  have q : hq m φ = (1 - cos φ) / (1 + D) := rfl
  rw [q]
  have q0 : 0 < (1 - cos φ) / (1 + D) := div_pos (by linarith only [c1]) (by positivity)
  have q1 : 0 < 1 - (1 - cos φ) / (1 + D) := by rw [a1]; positivity
  have q2 : 0 < 1 - m * ((1 - cos φ) / (1 + D)) := by rw [a2]; positivity
  refine ⟨q0, by linarith only [q1], q2, ?_⟩
  rw [← Real.sqrt_mul q0.le, ← Real.sqrt_mul (by positivity), a1, a2]
  refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 ?_
  have h1 : (1 + D) ≠ 0 := by positivity
  have h2 : (1 + cos φ) ≠ 0 := by positivity
  field_simp
  linear_combination (1 + D) ^ 0 * (sin_sq φ)

private theorem delta_deriv (h : Ang m φ) :
    HasDerivAt (fun θ => √(1 - m * sin θ ^ 2)) (-(m * sin φ * cos φ) / √(1 - m * sin φ ^ 2)) φ := by
  have := (((hasDerivAt_sin φ).pow 2).const_mul m).const_sub 1 |>.sqrt h.d.ne'
  refine this.congr_deriv ?_
  have := (Real.sqrt_pos.2 h.d).ne'
  simp only [Pi.pow_apply]
  field_simp; norm_num; ring

private theorem hq_deriv (h : Ang m φ) :
    HasDerivAt (hq m) ((sin φ * (1 + √(1 - m * sin φ ^ 2)) - (1 - cos φ) * (-(m * sin φ * cos φ) / √(1 - m * sin φ ^ 2))) /
      (1 + √(1 - m * sin φ ^ 2)) ^ 2) φ := by
  have a := (hasDerivAt_cos φ).const_sub 1
  have b := (delta_deriv h).const_add 1
  have := a.div b (by positivity)
  exact this.congr_deriv (by rw [neg_neg])

/-- The halved angle, and its derivative: `2h' = √(1 - m sin²h)/Δ`. -/
theorem half_deriv (h : Ang m φ) (p : 0 < φ) :
    HasDerivAt (fun θ => arcsin √(hq m θ)) (√(1 - m * hq m φ) / (2 * √(1 - m * sin φ ^ 2))) φ := by
  obtain ⟨q0, q1, q2, e⟩ := hq_facts h p
  have r0 := Real.sqrt_pos.2 q0
  have r1 : √(hq m φ) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using q1
  have d := (Real.hasDerivAt_arcsin (x := √(hq m φ)) (by linarith only [r0]) r1.ne).comp φ ((hq_deriv h).sqrt q0.ne')
  refine d.congr_deriv ?_
  have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := φ) (by linarith only [p, pi_pos]) h.p1
  have D0 := Real.sqrt_pos.2 h.d
  obtain ⟨-, -, a3⟩ := alg (m := m) (sin_sq φ) (Real.sq_sqrt h.d.le) c0 D0
  rw [Real.sq_sqrt q0.le]
  have u1 := Real.sqrt_pos.2 (by linarith only [q1] : 0 < 1 - hq m φ)
  have u2 := Real.sqrt_pos.2 q2
  rw [← e] at a3
  set N := (sin φ * (1 + √(1 - m * sin φ ^ 2)) - (1 - cos φ) * (-(m * sin φ * cos φ) / √(1 - m * sin φ ^ 2))) /
      (1 + √(1 - m * sin φ ^ 2)) ^ 2
  have : N = √(hq m φ) * √(1 - hq m φ) * √(1 - m * hq m φ) / √(1 - m * sin φ ^ 2) := by
    rw [eq_div_iff D0.ne']; exact a3
  rw [this]; field_simp

theorem half_sin (h : Ang m φ) : sin (arcsin √(hq m φ)) ^ 2 = hq m φ := by
  rcases h.p0.eq_or_lt with p | p
  · rw [← p]; simp [hq]
  · obtain ⟨q0, q1, -, -⟩ := hq_facts h p
    rw [sin_arcsin (by linarith only [Real.sqrt_nonneg (hq m φ)]) (Real.sqrt_le_one.2 q1.le), Real.sq_sqrt q0.le]

theorem half_ang (h : Ang m φ) : Ang m (arcsin √(hq m φ)) := by
  refine ⟨h.m0, h.m1, arcsin_nonneg.2 (Real.sqrt_nonneg _), arcsin_le_pi_div_two _, ?_⟩
  rw [half_sin h]
  rcases h.p0.eq_or_lt with p | p
  · rw [← p]; simp [hq]
  · exact (hq_facts h p).2.2.1

private theorem cont_delta : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop

private theorem cont_inv (h : Ang m φ) : ContinuousOn (fun θ => (√(1 - m * sin θ ^ 2))⁻¹) (Icc 0 φ) :=
  cont_delta.continuousOn.inv₀ fun _ ht => (Real.sqrt_pos.2 (h.sub ht.1 ht.2).d).ne'

theorem incF_integrable (h : Ang m φ) : IntervalIntegrable (fun θ => (√(1 - m * sin θ ^ 2))⁻¹) MeasureTheory.volume 0 φ :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h.p0]; exact cont_inv h)

private theorem cont_half : Continuous fun θ => arcsin √(hq m θ) := by
  unfold hq
  refine continuous_arcsin.comp (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_))
  have := Real.sqrt_nonneg (1 - m * sin θ ^ 2); positivity

/-- `F` on a neighbourhood of an inner angle has the derivative `1/Δ`. -/
private theorem incF_deriv (h : Ang m φ) :
    HasDerivAt (incF m) (√(1 - m * sin φ ^ 2))⁻¹ φ := by
  have o : ∀ᶠ θ in nhds φ, 0 < 1 - m * sin θ ^ 2 :=
    (continuous_const.sub (by fun_prop : Continuous fun θ => m * sin θ ^ 2)).continuousAt.eventually (lt_mem_nhds h.d)
  refine integral_hasDerivAt_right (incF_integrable h) ?_ ?_
  · refine ContinuousAt.stronglyMeasurableAtFilter (s := {θ | 0 < 1 - m * sin θ ^ 2})
      (isOpen_lt continuous_const (by fun_prop)) (fun θ ht => ?_) φ h.d
    exact cont_delta.continuousAt.inv₀ (Real.sqrt_pos.2 ht).ne'
  · exact cont_delta.continuousAt.inv₀ (Real.sqrt_pos.2 h.d).ne'

/-- `F` is continuous up to the end. -/
private theorem incF_cont (h : Ang m φ) : ContinuousOn (incF m) (Icc 0 φ) := by
  have := continuousOn_primitive_interval' (incF_integrable h) (left_mem_uIcc)
  rwa [uIcc_of_le h.p0] at this

private theorem half_mem (h : Ang m φ) {θ : ℝ} (ht : θ ∈ Icc 0 φ) :
    arcsin √(hq m θ) ∈ Icc 0 (arcsin √(hq m φ)) := by
  refine ⟨arcsin_nonneg.2 (Real.sqrt_nonneg _), monotone_arcsin (Real.sqrt_le_sqrt ?_)⟩
  have ho := (h.sub ht.1 ht.2)
  have c := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith only [h.p1, pi_pos]) ht.2
  have s0 := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith only [ht.2, h.p1, pi_pos])
  have s1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht.1, pi_pos]) h.p1 ht.2
  have d : √(1 - m * sin φ ^ 2) ≤ √(1 - m * sin θ ^ 2) :=
    Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s1 2) h.m0; linarith only [this])
  have := Real.sqrt_nonneg (1 - m * sin φ ^ 2)
  unfold hq
  exact div_le_div₀ (by linarith only [cos_le_one φ]) (by linarith only [c]) (by positivity) (by linarith only [d])

/-- **The halving of `F`.** -/
theorem incF_half (h : Ang m φ) : incF m φ = 2 * incF m (arcsin √(hq m φ)) := by
  have hh := half_ang h
  have key := integral_eq_sub_of_hasDerivAt_of_le h.p0 (f := fun θ => 2 * incF m (arcsin √(hq m θ)))
    (f' := fun θ => (√(1 - m * sin θ ^ 2))⁻¹)
    (((incF_cont hh).comp cont_half.continuousOn fun θ ht => half_mem h ht).const_smul (2 : ℝ))
    (fun θ ht => by
      have a := h.sub ht.1.le ht.2.le
      have b := half_ang a
      have q := hq_facts a ht.1
      have := ((incF_deriv b).comp θ (half_deriv a ht.1)).const_mul 2
      refine this.congr_deriv ?_
      rw [half_sin a]
      have u := (Real.sqrt_pos.2 q.2.2.1).ne'
      have v := (Real.sqrt_pos.2 a.d).ne'
      field_simp)
    (incF_integrable h)
  have z : arcsin √(hq m 0) = 0 := by simp [hq]
  rw [z] at key
  unfold incF at key ⊢
  rw [key, integral_same]; ring

/-- `E` has the derivative `Δ`. -/
private theorem incE_deriv (φ : ℝ) : HasDerivAt (incE m) (√(1 - m * sin φ ^ 2)) φ :=
  integral_hasDerivAt_right (cont_delta.intervalIntegrable _ _) (cont_delta.stronglyMeasurableAtFilter _ _) cont_delta.continuousAt

/-- **The halving of `E`.** -/
theorem incE_half (h : Ang m φ) : incE m φ = 2 * incE m (arcsin √(hq m φ)) - m * hq m φ * sin φ := by
  have ch : Continuous (hq m) := by
    unfold hq
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_
    have := Real.sqrt_nonneg (1 - m * sin θ ^ 2); positivity
  have cE : Continuous (incE m) := continuous_iff_continuousAt.2 fun x => (incE_deriv x).continuousAt
  have key := integral_eq_sub_of_hasDerivAt_of_le h.p0
    (f := fun θ => 2 * incE m (arcsin √(hq m θ)) - m * hq m θ * sin θ) (f' := fun θ => √(1 - m * sin θ ^ 2))
    (((continuous_const.mul (cE.comp cont_half)).sub ((continuous_const.mul ch).mul continuous_sin)).continuousOn)
    (fun θ ht => by
      have a := h.sub ht.1.le ht.2.le
      have q := hq_facts a ht.1
      have d1 := ((incE_deriv (m := m) (arcsin √(hq m θ))).comp θ (half_deriv a ht.1)).const_mul 2
      have d2 := ((hq_deriv a).const_mul m).mul (hasDerivAt_sin θ)
      refine (d1.sub d2).congr_deriv ?_
      rw [half_sin a]
      have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ) (by linarith only [ht.1, pi_pos]) a.p1
      have D0 := Real.sqrt_pos.2 a.d
      have hD := Real.sq_sqrt a.d.le
      obtain ⟨-, a2, a3⟩ := alg (m := m) (sin_sq θ) hD c0 D0
      have sq := Real.mul_self_sqrt q.2.2.1.le
      have e2 : 1 - m * hq m θ = (√(1 - m * sin θ ^ 2) + cos θ) / (1 + cos θ) := a2
      rw [show √(1 - m * hq m θ) * (√(1 - m * hq m θ) / (2 * √(1 - m * sin θ ^ 2))) =
        (1 - m * hq m θ) / (2 * √(1 - m * sin θ ^ 2)) by rw [← mul_div_assoc, sq]]
      set D := √(1 - m * sin θ ^ 2)
      set N := (sin θ * (1 + D) - (1 - cos θ) * (-(m * sin θ * cos θ) / D)) / (1 + D) ^ 2
      have eN : N = sin θ * (D + cos θ) / ((1 + cos θ) * (1 + D)) / D := by rw [eq_div_iff D0.ne']; exact a3
      have eq : m * hq m θ = 1 - (D + cos θ) / (1 + cos θ) := by linarith only [e2]
      have w : (1 + cos θ) ≠ 0 := by positivity
      have w' : (1 + D) ≠ 0 := by positivity
      rw [eN, eq]
      have k : m * sin θ ^ 2 = 1 - D ^ 2 := by linarith only [hD]
      field_simp
      linear_combination (-(D + cos θ)) * k)
    (cont_delta.intervalIntegrable _ _)
  have z : hq m 0 = 0 := by simp [hq]
  unfold incE at key ⊢
  rw [key, z]; simp

/-! ## The state of the iteration

`sin²φ = σ/z`; `x = z - σ` and `y = z - mσ` are Carlson's other two arguments. -/

/-- What `z` satisfies. -/
structure StZ (m σ z : ℝ) : Prop where
  m0 : 0 ≤ m
  m1 : m ≤ 1
  s0 : 0 ≤ σ
  z0 : 0 < z
  x : σ ≤ z
  y : 0 < z - m * σ

/-- The angle of `z`. -/
noncomputable def angZ (σ z : ℝ) : ℝ := arcsin √(σ / z)

/-- The next `z`. -/
noncomputable def nextZ (m σ z : ℝ) : ℝ := (√z + √(z - σ)) * (√z + √(z - m * σ))

variable {σ z : ℝ}

theorem StZ.sin (h : StZ m σ z) : Real.sin (angZ σ z) = √(σ / z) :=
  sin_arcsin (by linarith only [Real.sqrt_nonneg (σ / z)]) (Real.sqrt_le_one.2 ((div_le_one h.z0).2 h.x))

theorem StZ.sin_sq (h : StZ m σ z) : Real.sin (angZ σ z) ^ 2 = σ / z := by
  rw [h.sin, Real.sq_sqrt (div_nonneg h.s0 h.z0.le)]

theorem StZ.cos (h : StZ m σ z) : Real.cos (angZ σ z) = √(z - σ) / √z := by
  have z0 := h.z0
  unfold angZ
  rw [cos_arcsin, Real.sq_sqrt (div_nonneg h.s0 z0.le), ← Real.sqrt_div (by linarith only [h.x])]
  congr 1; field_simp

theorem StZ.ang (h : StZ m σ z) : Ang m (angZ σ z) := by
  refine ⟨h.m0, h.m1, arcsin_nonneg.2 (Real.sqrt_nonneg _), arcsin_le_pi_div_two _, ?_⟩
  rw [h.sin_sq, show 1 - m * (σ / z) = (z - m * σ) / z by have := h.z0.ne'; field_simp]
  exact div_pos h.y h.z0

theorem StZ.hq (h : StZ m σ z) : hq m (angZ σ z) = σ / nextZ m σ z := by
  have z0 := h.z0
  have r0 := Real.sqrt_pos.2 z0
  have x0 := Real.sqrt_nonneg (z - σ)
  have y0 := Real.sqrt_pos.2 h.y
  have d : √(1 - m * Real.sin (angZ σ z) ^ 2) = √(z - m * σ) / √z := by
    rw [h.sin_sq, ← Real.sqrt_div h.y.le]; congr 1; field_simp
  unfold Mathri.Real.hq nextZ
  rw [h.cos, d]
  have e1 := Real.sq_sqrt z0.le
  have e2 := Real.sq_sqrt (show 0 ≤ z - σ by linarith only [h.x])
  rw [show (1 - √(z - σ) / √z) / (1 + √(z - m * σ) / √z) = (√z - √(z - σ)) / (√z + √(z - m * σ)) by field_simp,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (√z + √(z - m * σ)) * (e1 - e2)

theorem StZ.le_next (h : StZ m σ z) : z ≤ nextZ m σ z := by
  have r := Real.sqrt_nonneg z
  have := mul_le_mul (le_add_of_nonneg_right (Real.sqrt_nonneg (z - σ)) : √z ≤ _)
    (le_add_of_nonneg_right (Real.sqrt_nonneg (z - m * σ)) : √z ≤ _) r (by positivity)
  rwa [Real.mul_self_sqrt h.z0.le] at this

theorem StZ.next (h : StZ m σ z) : StZ m σ (nextZ m σ z) :=
  ⟨h.m0, h.m1, h.s0, h.z0.trans_le h.le_next, h.x.trans h.le_next, by linarith only [h.le_next, h.y]⟩

/-- After a step `x > 0`. -/
theorem StZ.next_lt (h : StZ m σ z) : σ < nextZ m σ z := by
  have r := Real.sqrt_pos.2 h.z0
  have r' := Real.sqrt_pos.2 h.y
  have : √z * √z < nextZ m σ z :=
    mul_lt_mul' (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (lt_add_of_pos_right _ r') r.le (by positivity)
  rw [Real.mul_self_sqrt h.z0.le] at this
  exact h.x.trans_lt this

theorem StZ.incF_next (h : StZ m σ z) : incF m (angZ σ z) = 2 * incF m (angZ σ (nextZ m σ z)) := by
  rw [incF_half h.ang, h.hq]; rfl

theorem StZ.incE_next (h : StZ m σ z) :
    incE m (angZ σ z) = 2 * incE m (angZ σ (nextZ m σ z)) - m * (σ / nextZ m σ z) * √(σ / z) := by
  rw [incE_half h.ang, h.hq, h.sin]; rfl

/-! ## The integral about a center

`A = z - βσ`, `τ = σ/A`: the substitution `τw² = sin²θ/(1 - β sin²θ)` makes the integrals those of
`((1 + (β - 1)τw²)(1 + (β - m)τw²)(1 + βτw²))^(-1/2)` over `[0, 1]`. -/

/-- The radicand. -/
def cenH (m β t v : ℝ) : ℝ := (1 + (β - 1) * t * v) * (1 + (β - m) * t * v) * (1 + β * t * v)

/-- The factors of the radicand are positive. -/
theorem cen_pos (h : StZ m σ z) (hx : σ < z) {β : ℝ} (b0 : 0 ≤ β) (b1 : β < 1) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 < 1 + (β - 1) * (σ / (z - β * σ)) * w ^ 2 ∧ 0 < 1 + (β - m) * (σ / (z - β * σ)) * w ^ 2 ∧
      0 < 1 + β * (σ / (z - β * σ)) * w ^ 2 := by
  have A0 : 0 < z - β * σ := by nlinarith only [h.s0, hx, b1]
  have t0 : 0 ≤ σ / (z - β * σ) := div_nonneg h.s0 A0.le
  have w2 : w ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
  have w0 : 0 ≤ w ^ 2 := by positivity
  have k1 : (1 - β) * (σ / (z - β * σ)) < 1 := by rw [mul_div_assoc', div_lt_one A0]; linarith only [hx]
  have k2 : 0 ≤ (1 - β) * (σ / (z - β * σ)) := mul_nonneg (by linarith only [b1]) t0
  have k3 := mul_le_mul_of_nonneg_left w2 k2
  have k4 : 0 ≤ (1 - m) * (σ / (z - β * σ) * w ^ 2) := mul_nonneg (by linarith only [h.m1]) (by positivity)
  exact ⟨by linarith only [k1, k3], by linarith only [k1, k3, k4], by positivity⟩

theorem cenH_pos (h : StZ m σ z) (hx : σ < z) {β : ℝ} (b0 : 0 ≤ β) (b1 : β < 1) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 < cenH m β (σ / (z - β * σ)) (w ^ 2) := by
  obtain ⟨a, b, c⟩ := cen_pos h hx b0 b1 hw
  exact mul_pos (mul_pos a b) c

theorem cen_cont (h : StZ m σ z) (hx : σ < z) {β : ℝ} (b0 : 0 ≤ β) (b1 : β < 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun w => g (σ / (z - β * σ) * w ^ 2 / (1 + β * (σ / (z - β * σ)) * w ^ 2)) *
        (√(cenH m β (σ / (z - β * σ)) (w ^ 2)))⁻¹) (Icc 0 1) := by
  refine ContinuousOn.mul (hg.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw =>
    (cen_pos h hx b0 b1 hw).2.2.ne')) (ContinuousOn.inv₀ ?_ fun w hw => (Real.sqrt_pos.2 (cenH_pos h hx b0 b1 hw)).ne')
  unfold cenH
  fun_prop

theorem center (h : StZ m σ z) (hx : σ < z) {β : ℝ} (b0 : 0 ≤ β) (b1 : β < 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..angZ σ z, g (Real.sin θ ^ 2) * (√(1 - m * Real.sin θ ^ 2))⁻¹ =
      √(σ / (z - β * σ)) * ∫ w in (0 : ℝ)..1, g (σ / (z - β * σ) * w ^ 2 / (1 + β * (σ / (z - β * σ)) * w ^ 2)) *
        (√(cenH m β (σ / (z - β * σ)) (w ^ 2)))⁻¹ := by
  have A0 : 0 < z - β * σ := by nlinarith only [h.s0, hx, b1]
  have cg := cen_cont h hx b0 b1 hg
  have ha := h.ang
  have hs := h.sin_sq
  have hc : 0 < Real.cos (angZ σ z) := by
    rw [h.cos]; exact div_pos (Real.sqrt_pos.2 (by linarith only [hx])) (Real.sqrt_pos.2 h.z0)
  have B : ∀ θ, 0 < 1 - β * Real.sin θ ^ 2 := fun θ => by
    have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) b0
    linarith only [this, b1]
  rcases h.s0.eq_or_lt with s0 | s0
  · have e : angZ σ z = 0 := by unfold angZ; rw [← s0]; simp
    rw [e, integral_same, ← s0]; simp
  have ht : σ / z / (1 - β * (σ / z)) = σ / (z - β * σ) := by
    have z0 := h.z0.ne'
    rw [show 1 - β * (σ / z) = (z - β * σ) / z by field_simp]; field_simp
  generalize σ / (z - β * σ) = t at *
  have t0 : 0 < t := by rw [← ht, ← hs]; exact div_pos (by rw [hs]; exact div_pos s0 h.z0) (B _)
  have rt := Real.sqrt_pos.2 t0
  have dW : ∀ θ, HasDerivAt (fun θ => Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2)))
      (Real.cos θ / (√t * ((1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2)))) θ := fun θ => by
    have r := Real.sqrt_pos.2 (B θ)
    have e := Real.sq_sqrt (B θ).le
    have d1 := ((((hasDerivAt_sin θ).pow 2).const_mul β).const_sub 1 |>.sqrt (B θ).ne').const_mul √t
    refine ((hasDerivAt_sin θ).div d1 (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
    simp only [Pi.pow_apply]
    have b := (B θ).ne'
    have r' := r.ne'
    have rt' := rt.ne'
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    field_simp
    generalize √(1 - β * Real.sin θ ^ 2) = R at *
    have e' : β * Real.sin θ ^ 2 = 1 - R ^ 2 := by linarith only [e]
    linear_combination -(Real.cos θ * β * Real.sin θ ^ 2) * e'
  have cW : Continuous fun θ => Real.cos θ / (√t * ((1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2))) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => by
      have r := Real.sqrt_pos.2 (B θ); have := B θ; positivity
  have W2 : ∀ θ, t * (Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2))) ^ 2 =
      Real.sin θ ^ 2 / (1 - β * Real.sin θ ^ 2) := fun θ => by
    have b := (B θ).ne'
    rw [div_pow, mul_pow, Real.sq_sqrt t0.le, Real.sq_sqrt (B θ).le]; field_simp
  have mem : ∀ θ ∈ Icc 0 (angZ σ z), Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2)) ∈ Icc (0 : ℝ) 1 := fun θ hθ => by
    have s0 := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2, ha.p1, pi_pos])
    have s1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hθ.1, pi_pos]) ha.p1 hθ.2
    have s2 := pow_le_pow_left₀ s0 s1 2
    have p : 0 ≤ Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2)) := by positivity
    refine ⟨p, ?_⟩
    have k : Real.sin θ ^ 2 / (1 - β * Real.sin θ ^ 2) ≤ t := by
      rw [← ht, ← hs]
      exact div_le_div₀ (sq_nonneg _) s2 (B _) (by linarith only [mul_le_mul_of_nonneg_left s2 b0])
    rw [← W2] at k
    have := le_of_mul_le_mul_left (k.trans_eq (mul_one t).symm) t0
    exact (sq_le_one_iff₀ p).1 this
  have key := integral_comp_mul_deriv' (a := 0) (b := angZ σ z) (fun θ _ => dW θ) cW.continuousOn
    (g := fun w => g (t * w ^ 2 / (1 + β * t * w ^ 2)) * (√(cenH m β t (w ^ 2)))⁻¹)
    (cg.mono (by rw [uIcc_of_le ha.p0]; rintro _ ⟨θ, hθ, rfl⟩; exact mem θ hθ))
  have W0 : Real.sin 0 / (√t * √(1 - β * Real.sin 0 ^ 2)) = 0 := by simp
  have W1 : Real.sin (angZ σ z) / (√t * √(1 - β * Real.sin (angZ σ z) ^ 2)) = 1 := by
    have a := W2 (angZ σ z)
    have p := (mem _ ⟨ha.p0, le_rfl⟩).1
    rw [hs, ht] at a
    have : (Real.sin (angZ σ z) / (√t * √(1 - β * (σ / z)))) ^ 2 = 1 := mul_left_cancel₀ t0.ne' (a.trans (mul_one t).symm)
    rw [hs] at p ⊢
    nlinarith only [this, p]
  rw [W0, W1] at key
  rw [← key, ← integral_const_mul]
  refine integral_congr fun θ hθ => ?_
  rw [uIcc_of_le ha.p0] at hθ
  have o := ha.sub hθ.1 hθ.2
  have c0 : 0 < Real.cos θ := lt_of_lt_of_le hc
    (cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith only [ha.p1, pi_pos]) hθ.2)
  simp only [Function.comp]
  have r := Real.sqrt_pos.2 (B θ)
  have b := B θ
  have b' := b.ne'
  have d := Real.sqrt_pos.2 o.d
  have e1 : 1 + β * t * (Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2))) ^ 2 = 1 / (1 - β * Real.sin θ ^ 2) := by
    rw [mul_assoc, W2, eq_div_iff b', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ b']; ring
  have e2 : t * (Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2))) ^ 2 /
      (1 + β * t * (Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2))) ^ 2) = Real.sin θ ^ 2 := by
    rw [e1, W2, div_div_div_cancel_right₀ b', div_one]
  have e3 : √(cenH m β t ((Real.sin θ / (√t * √(1 - β * Real.sin θ ^ 2))) ^ 2)) =
      Real.cos θ * √(1 - m * Real.sin θ ^ 2) / ((1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2)) := by
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 ?_
    unfold cenH
    rw [e1, mul_assoc (β - 1), mul_assoc (β - m), W2]
    have q1 := Real.sq_sqrt o.d.le
    have q2 := Real.sq_sqrt b.le
    have q3 := Real.sin_sq_add_cos_sq θ
    rw [div_mul_div_comm, show Real.cos θ * √(1 - m * Real.sin θ ^ 2) * (Real.cos θ * √(1 - m * Real.sin θ ^ 2)) =
        Real.cos θ ^ 2 * √(1 - m * Real.sin θ ^ 2) ^ 2 by ring, q1,
      show (1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2) * ((1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2)) =
        (1 - β * Real.sin θ ^ 2) ^ 2 * √(1 - β * Real.sin θ ^ 2) ^ 2 by ring, q2,
      show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith only [q3]]
    have k : ∀ c : ℝ, 1 + (β - c) * (Real.sin θ ^ 2 / (1 - β * Real.sin θ ^ 2)) = (1 - c * Real.sin θ ^ 2) / (1 - β * Real.sin θ ^ 2) :=
      fun c => by rw [eq_div_iff b', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ b']; ring
    rw [k, k, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [e2, e3]
  have K : 0 < (1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2) := by positivity
  generalize (1 - β * Real.sin θ ^ 2) * √(1 - β * Real.sin θ ^ 2) = K' at *
  field_simp

end Mathri.Real
