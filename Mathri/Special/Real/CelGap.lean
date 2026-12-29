/-
How fast the steps of `Mathri.Special.Real.CelEnd` reach their end. With `g = ab/P` and the defect `E = W - P A` of a state

    P'² - b'² = ((P - g)/2)²,   A' = A + E/(2P),   E' = E (P - g)/(4P),

so `|P² - ab| ≤ τ(P² + ab)` and `|E| ≤ ρ P A` give the same with `τ' = max(τ², R' - 1)/(2 - τ²)` and `ρ' = ρτ/(2 - ρ)`
(`CS.Gap.next`), and the integral is `K = ∫ dθ/√(a²cos²θ + b²sin²θ)` times

    A + E/(2P) + E'/(2P') + E''/(a'' + P''),

the last term within the factor `a''/b''` (`CS.Gap.tail`).
-/
module

public import Mathri.Special.Real.CelEnd
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral

/-- The defect of a state. -/
noncomputable def CS.E (s : CS) : ℝ := s.W - s.P * s.A

/-- `ab/P`. -/
noncomputable def CS.g (s : CS) : ℝ := s.a * s.b / s.P

theorem CS.next_A {s : CS} (h : s.P ≠ 0) : s.next.A = s.A + s.E / (2 * s.P) := by
  show (s.A + s.W / s.P) / 2 = _
  unfold CS.E; field_simp; ring

theorem CS.next_E {s : CS} (h : s.P ≠ 0) : s.next.E = s.E * ((s.P - s.g) / (4 * s.P)) := by
  show (s.A * (s.a * s.b / s.P) + s.W) / 2 - (s.P + s.a * s.b / s.P) / 2 * ((s.A + s.W / s.P) / 2) = _
  unfold CS.E CS.g; field_simp; ring

/-- `a ≤ R b`, `P` near `√(ab)` by `τ` and `W` near `P A` by `ρ`. -/
structure CS.Gap (s : CS) (R τ ρ : ℝ) : Prop where
  b0 : 0 < s.b
  ab : s.b ≤ s.a
  gap : s.a ≤ R * s.b
  P0 : 0 < s.P
  A0 : 0 < s.A
  near : |s.P - s.g| ≤ τ * (s.P + s.g)
  def' : |s.E| ≤ ρ * (s.P * s.A)

variable {s : CS} {R R' τ τ' ρ ρ' : ℝ}

theorem CS.Gap.a0 (h : s.Gap R τ ρ) : 0 < s.a := h.b0.trans_le h.ab

theorem CS.Gap.g0 (h : s.Gap R τ ρ) : 0 < s.g := div_pos (mul_pos h.a0 h.b0) h.P0

theorem CS.Gap.ok (h : s.Gap R τ ρ) (r1 : ρ ≤ 1) : s.Ok R := by
  refine ⟨h.b0, h.ab, h.gap, h.P0, h.A0.le, ?_⟩
  have a := (abs_le.1 h.def').1
  have b := mul_le_mul_of_nonneg_right r1 (mul_pos h.P0 h.A0).le
  unfold CS.E at a; linarith only [a, b]

/-- What a step gives, from the state before it. -/
theorem CS.next_sq (b0 : 0 < s.b) (a0 : 0 < s.a) (P0 : 0 < s.P) : s.next.P ^ 2 - s.next.b ^ 2 = ((s.P - s.g) / 2) ^ 2 := by
  show ((s.P + s.g) / 2) ^ 2 - √(s.a * s.b) ^ 2 = _
  rw [Real.sq_sqrt (mul_pos a0 b0).le]
  have : s.P * s.g = s.a * s.b := by unfold CS.g; field_simp
  rw [← this]; ring

/-- `P` against `√(ab)` after a step, from `|P - g|` before it. -/
theorem CS.near_next (b0 : 0 < s.b) (P0 : 0 < s.P) (o : s.next.Ok R') (hn : |s.P - s.g| ≤ τ * (s.P + s.g))
    (t1 : τ ^ 2 ≤ 1) (h1 : τ ^ 2 ≤ τ' * (2 - τ ^ 2)) (h2 : R' - 1 ≤ τ' * (2 - τ ^ 2)) (a0 : 0 < s.a) :
    |s.next.P - s.next.g| ≤ τ' * (s.next.P + s.next.g) := by
  have q := CS.next_sq b0 a0 P0
  have e : ((s.P - s.g) / 2) ^ 2 ≤ τ ^ 2 * s.next.P ^ 2 := by
    have : s.next.P = (s.P + s.g) / 2 := rfl
    rw [this, ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_div, abs_two]; linarith only [hn]
  have P0' := o.P0
  have b0' := o.b0
  have ab := mul_le_mul_of_nonneg_right o.ab b0'.le
  have gp := mul_le_mul_of_nonneg_right o.gap b0'.le
  have bP : s.next.b ^ 2 ≤ s.next.P ^ 2 := by have := sq_nonneg ((s.P - s.g) / 2); linarith only [this, q]
  have pg : s.next.P * s.next.g = s.next.a * s.next.b := by unfold CS.g; field_simp
  have g0 : 0 < s.next.g := div_pos (mul_pos o.a0 b0') P0'
  have sq0 := sq_nonneg s.next.P
  have R1 : 0 ≤ R' - 1 := by
    by_contra c
    have := mul_lt_mul_of_pos_right (not_le.1 c) b0'
    linarith only [this, o.ab, o.gap]
  have t0 : 0 ≤ τ' := by
    by_contra c
    have := mul_nonneg (neg_nonneg.2 (not_le.1 c).le) (by linarith only [t1] : 0 ≤ 2 - τ ^ 2 - 1)
    have := sq_nonneg τ
    linarith only [‹0 ≤ -τ' * (2 - τ ^ 2 - 1)›, this, h1, not_le.1 c]
  have k1 := mul_le_mul_of_nonneg_right h1 sq0
  have k2 := mul_le_mul_of_nonneg_right h2 sq0
  have k3 := mul_le_mul_of_nonneg_left bP R1
  have low : (2 - τ ^ 2) * s.next.P ^ 2 ≤ s.next.P ^ 2 + s.next.a * s.next.b := by linarith only [q, e, ab]
  have k4 := mul_le_mul_of_nonneg_left low t0
  have key : |s.next.P ^ 2 - s.next.a * s.next.b| ≤ τ' * (s.next.P ^ 2 + s.next.a * s.next.b) :=
    abs_le.2 ⟨by linarith only [k2, k3, k4, gp, bP], by linarith only [k1, k4, q, e, ab]⟩
  rw [← pg, show s.next.P ^ 2 - s.next.P * s.next.g = s.next.P * (s.next.P - s.next.g) by ring,
    show τ' * (s.next.P ^ 2 + s.next.P * s.next.g) = s.next.P * (τ' * (s.next.P + s.next.g)) by ring, abs_mul, abs_of_pos P0'] at key
  exact le_of_mul_le_mul_left key P0'

theorem CS.Gap.next (h : s.Gap R τ ρ) (hR : 1 ≤ R) (hR' : 0 ≤ R') (q : (R + 1) ^ 2 ≤ 4 * R * R' ^ 2) (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (h1 : τ ^ 2 ≤ τ' * (2 - τ ^ 2)) (h2 : R' - 1 ≤ τ' * (2 - τ ^ 2)) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (hr : ρ * τ ≤ ρ' * (2 - ρ)) :
    s.next.Gap R' τ' ρ' := by
  have o := CS.next_ok (h.ok r1) hR hR' q
  have P0 := h.P0
  have A0 := h.A0
  have g0 := h.g0
  have PA := mul_pos P0 A0
  have dn := div_le_div_of_nonneg_right h.def' (by positivity : 0 ≤ 2 * s.P)
  have A1 : (1 - ρ / 2) * s.A ≤ s.next.A := by
    rw [CS.next_A P0.ne']
    have := (abs_le.1 ((abs_div s.E (2 * s.P)).trans_le (by rw [abs_of_pos (by positivity : 0 < 2 * s.P)]))).1
    have e : ρ * (s.P * s.A) / (2 * s.P) = ρ / 2 * s.A := by field_simp
    linarith only [this, e, dn]
  have A1' : 0 < s.next.A := (mul_pos (by linarith only [r1]) A0).trans_le A1
  refine ⟨o.b0, o.ab, o.gap, o.P0, A1', CS.near_next h.b0 P0 o h.near (pow_le_one₀ t0 t1) h1 h2 h.a0, ?_⟩
  have r0' : 0 ≤ ρ' := by
    by_contra c
    have := mul_pos (neg_pos.2 (not_le.1 c)) (by linarith only [r1] : 0 < 2 - ρ)
    have := mul_nonneg r0 t0
    linarith only [‹0 < -ρ' * (2 - ρ)›, this, hr]
  rw [CS.next_E P0.ne', abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * s.P)]
  refine (mul_le_mul h.def' (div_le_div_of_nonneg_right h.near (by positivity)) (by positivity) (by positivity)).trans ?_
  have e : ρ * (s.P * s.A) * (τ * (s.P + s.g) / (4 * s.P)) = ρ * τ * (s.A * (s.P + s.g) / 4) := by field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  have k := mul_le_mul_of_nonneg_left A1 (by positivity : 0 ≤ ρ' * ((s.P + s.g) / 2))
  have : s.next.P = (s.P + s.g) / 2 := rfl
  rw [this]
  linarith only [k]

/-- The factor of the next defect. -/
theorem CS.Gap.q_le (h : s.Gap R τ ρ) (t1 : τ < 1) : |(s.P - s.g) / (4 * s.P)| ≤ τ / (2 * (1 - τ)) := by
  have P0 := h.P0
  have g0 := h.g0
  have n := h.near
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * s.P), div_le_div_iff₀ (by positivity) (by linarith only [t1])]
  have t0 : 0 ≤ τ := by
    by_contra c
    have := mul_pos (neg_pos.2 (not_le.1 c)) (add_pos P0 g0)
    linarith only [this, n, abs_nonneg (s.P - s.g)]
  have a := (abs_le.1 n).1
  have k := mul_le_mul_of_nonneg_left (by linarith only [a] : (1 - τ) * (s.P + s.g) ≤ 2 * s.P) t0
  have k2 := mul_le_mul_of_nonneg_right n (by linarith only [t1] : 0 ≤ 1 - τ)
  linarith only [k, k2]

/-! ## The end -/

/-- `∫ dθ/√(a²cos²θ + b²sin²θ)` of a state. -/
noncomputable def CS.K (s : CS) : ℝ := gaussI s.a s.b

theorem CS.next_K (b0 : 0 < s.b) (a0 : 0 < s.a) : s.next.K = s.K := gaussI_step a0 b0

private theorem cJ_split {a b P : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (A E : ℝ) :
    cJ a b P A (E + P * A) = A * gaussI a b + E * cJ a b P 0 1 := by
  have c1 := (gD_inv_continuous ha hb).intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 2)
  have c2 : IntervalIntegrable (fun θ => cR a P 0 1 θ * (√(gD a b θ))⁻¹) MeasureTheory.volume 0 (π / 2) :=
    ((cR_continuous ha hP 0 1).mul (gD_inv_continuous ha hb)).intervalIntegrable 0 (π / 2)
  unfold cJ gaussI
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (c1.const_mul _) (c2.const_mul _)]
  refine integral_congr fun θ _ => ?_
  have d := (gD_pos ha hP θ).ne'
  unfold gD at d
  unfold cR
  field_simp
  ring

/-- **The integral from a state**, with the last term within the factor of `a''` and `b''`. -/
theorem CS.Gap.tail (h : s.Gap R τ ρ) (r1 : ρ ≤ 1) {R1 R2 : ℝ} (o1 : s.next.Ok R1) (o2 : s.next.next.Ok R2) :
    ∃ θ : ℝ, |θ| ≤ R2 - 1 ∧
      s.J = s.K * (s.A + s.E / (2 * s.P) + s.next.E / (2 * s.next.P) + s.next.next.E / (s.next.next.a + s.next.next.P) * (1 + θ)) := by
  have a0 := o2.a0
  have b0 := o2.b0
  have P0 := o2.P0
  have J : s.J = s.next.next.J := by rw [CS.next_J o1, CS.next_J (h.ok r1)]
  have K : s.K = s.next.next.K := by rw [CS.next_K o1.b0 o1.a0, CS.next_K h.b0 h.a0]
  rw [J, K, ← CS.next_A h.P0.ne', ← CS.next_A o1.P0.ne']
  generalize s.next.next = u at *
  have e : u.J = u.A * u.K + u.E * cJ u.a u.b u.P 0 1 := by
    rw [CS.K, ← cJ_split a0 b0 P0]; unfold CS.J CS.E; congr 1; ring
  have p := pi_pos
  obtain ⟨k1, k2⟩ := gaussI_bounds (a := u.a) (b := u.b) b0 o2.ab le_rfl le_rfl o2.ab
  obtain ⟨c1, c2⟩ := cJ_bounds b0 o2.ab P0 (le_refl 0) zero_le_one
  have K0 : 0 < u.K := (by positivity : 0 < π / 2 * u.a⁻¹).trans_le k1
  have S0 : 0 < u.a + u.P := add_pos a0 P0
  rw [zero_mul, zero_add] at c1 c2
  refine ⟨(u.a + u.P) * cJ u.a u.b u.P 0 1 / u.K - 1, ?_, ?_⟩
  · have l : π / 2 / u.a ≤ u.K := by unfold CS.K; exact k1
    have r : u.K ≤ π / 2 / u.b := by unfold CS.K; exact k2
    have c1' : π / 2 / u.a ≤ (u.a + u.P) * cJ u.a u.b u.P 0 1 := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c1 S0.le); field_simp
    have c2' : (u.a + u.P) * cJ u.a u.b u.P 0 1 ≤ π / 2 / u.b := by
      refine (mul_le_mul_of_nonneg_left c2 S0.le).trans (le_of_eq ?_); field_simp
    generalize (u.a + u.P) * cJ u.a u.b u.P 0 1 = C at c1' c2' ⊢
    have g : π / 2 / u.b ≤ R2 * (π / 2 / u.a) := by
      rw [← mul_div_assoc, div_le_div_iff₀ b0 a0]
      have := mul_le_mul_of_nonneg_left o2.gap (by positivity : 0 ≤ π / 2)
      linarith only [this]
    have R0 : 1 ≤ R2 := by
      by_contra c
      have := mul_lt_mul_of_pos_right (not_le.1 c) b0
      linarith only [this, o2.ab, o2.gap]
    have x0 : 0 < π / 2 / u.a := by positivity
    rw [abs_le]
    constructor
    · refine le_sub_iff_add_le.2 ?_
      rw [le_div_iff₀ K0, show -(R2 - 1) + 1 = 1 - (R2 - 1) by ring]
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 R0) (sub_nonneg.2 R0)) x0.le
      by_cases w : 1 - (R2 - 1) ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg w K0.le).trans (x0.le.trans c1')
      · have := mul_le_mul_of_nonneg_left (r.trans g) (not_le.1 w).le
        linarith only [this, c1', ‹0 ≤ (R2 - 1) * (R2 - 1) * (π / 2 / u.a)›]
    · rw [sub_le_sub_iff_right, div_le_iff₀ K0]
      have := mul_le_mul_of_nonneg_left l (by linarith only [R0] : 0 ≤ R2)
      linarith only [this, c2', g]
  · rw [e]; have := K0.ne'; field_simp; ring

end Mathri.Real
