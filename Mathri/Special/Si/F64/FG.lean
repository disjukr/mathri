/-
The auxiliary functions `f` and `g` of `Si` and `Ci` (`Mathri.Special.SinInt.fR`, `gR`) for `x ≥ 8`, as functions of `w = 1/x`:
`fw w = x·f(x)` and `gw w = x·g(x)`. Two polynomials are near them when they nearly satisfy the differential equations
(`fg_spec`): checks by computation.
-/
module

public import Mathri.Special.Real.SinInt
public import Mathri.Special.F64.LogRow

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.Real Mathri.Poly Mathri.Special.F64.LogRow Mathri.Special.SinInt Filter Topology

/-- `x·f(x)` and `x·g(x)`, `x = 1/w`. -/
noncomputable def fw (w : ℝ) : ℝ := fR (1 / w) / w
noncomputable def gw (w : ℝ) : ℝ := gR (1 / w) / w

/-- The residual of `f' = -g` over `w²`, for `x·f = (2^P + w·pf(w))/2^P` and `x·g = w·pg(w)/2^P`. -/
def res1 (P : ℕ) (pf pg : List ℤ) : List ℤ :=
  add pg (smul (-1) (add (((2 ^ P : ℕ) : ℤ) :: pf) (0 :: deriv (((2 ^ P : ℕ) : ℤ) :: pf))))

/-- The residual of `g' = f - 1/x` over `w²`. -/
def res2 (pf pg : List ℤ) : List ℤ := smul (-1) (add pf (add (0 :: pg) (0 :: deriv (0 :: pg))))

/-- Their bounds for `0 ≤ w ≤ 2n/2^s`. -/
def supR1 (P : ℕ) (pf pg : List ℤ) (s n E : ℕ) : Bool := force (res1 P pf pg) fun r => supP s n r E
def supR2 (pf pg : List ℤ) (s n E : ℕ) : Bool := force (res2 pf pg) fun r => supP s n r E

private theorem hasDerivAt_inv' {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x * (1 / x))) x := by
  refine ((hasDerivAt_inv hx.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
  · exact Eventually.of_forall fun y => (one_div y)

/-- The derivative of `p(1/x)/x`. -/
private theorem hasDerivAt_wq (P : ℕ) (p : List ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => 1 / x * (ev p (1 / x) / 2 ^ P))
      (-(1 / x * (1 / x) * ((ev p (1 / x) + 1 / x * ev (deriv p) (1 / x)) / 2 ^ P))) x := by
  have a1 := hasDerivAt_inv' hx
  have a2 := ((hasDerivAt_ev p (1 / x)).comp x a1).div_const ((2 : ℝ) ^ P)
  refine (a1.mul a2).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

private theorem wq_lim (P : ℕ) (p : List ℤ) : Tendsto (fun x : ℝ => 1 / x * (ev p (1 / x) / 2 ^ P)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : ContinuousAt (fun u : ℝ => u * (ev p u / 2 ^ P)) 0 :=
    continuousAt_id.mul ((hasDerivAt_ev p 0).continuousAt.div_const _)
  have h3 := h2.tendsto
  rw [zero_mul] at h3
  exact h3.comp h1

/-- **The polynomials.** -/
theorem fg_spec {P : ℕ} {pf pg : List ℤ} {s n E1 E2 : ℕ} (h1 : supR1 P pf pg s n E1 = true) (h2 : supR2 pf pg s n E2 = true)
    {X e : ℚ} (hX : X ≤ (2 * n : ℕ) / 2 ^ s) (he : ((E1 : ℚ) + E2) / 2 ^ P ≤ e) :
    LogFn fw ⟨0, P, ((2 ^ P : ℕ) : ℤ) :: pf, X, e⟩ ∧ LogFn gw ⟨0, P, 0 :: pg, X, e⟩ := by
  unfold supR1 at h1
  unfold supR2 at h2
  rw [force_eq] at h1 h2
  have hX' : (X : ℝ) ≤ (2 * n : ℕ) / 2 ^ s := by
    have := (Rat.cast_le (K := ℝ)).2 hX; push_cast at this ⊢; exact this
  have he' : ((E1 : ℝ) + E2) / 2 ^ P ≤ e := by
    have := (Rat.cast_le (K := ℝ)).2 he; push_cast at this; exact this
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have key : ∀ w : ℝ, 0 < w → w ≤ X → |ev (((2 ^ P : ℕ) : ℤ) :: pf) w / 2 ^ P - fw w| ≤ e ∧ |ev (0 :: pg) w / 2 ^ P - gw w| ≤ e := by
    intro w w0 hw
    set p := ((2 ^ P : ℕ) : ℤ) :: pf with hp
    set q := (0 : ℤ) :: pg with hq
    have ep : ∀ u, ev p u = 2 ^ P + u * ev pf u := fun u => by rw [hp, ev]; push_cast; ring
    have eq : ∀ u, ev q u = u * ev pg u := fun u => by rw [hq, ev]; push_cast; ring
    have e0 : ∀ (a : List ℤ) (u : ℝ), ev (0 :: a) u = u * ev a u := fun a u => by rw [ev]; push_cast; ring
    have e1 : ∀ u, ev (res1 P pf pg) u = ev pg u - (ev p u + u * ev (deriv p) u) := fun u => by
      show ev (add pg (smul (-1) (add p (0 :: deriv p)))) u = _
      rw [ev_add, ev_smul, ev_add, e0 (deriv p)]; push_cast; ring
    have e2 : ∀ u, ev (res2 pf pg) u = -(ev pf u + (ev q u + u * ev (deriv q) u)) := fun u => by
      show ev (smul (-1) (add pf (add q (0 :: deriv q)))) u = _
      rw [ev_smul, ev_add, ev_add, e0 (deriv q)]; push_cast; ring
    obtain ⟨x, hx⟩ : ∃ x, x = 1 / w := ⟨_, rfl⟩
    have x0 : 0 < x := by rw [hx]; positivity
    have hxw : 1 / x = w := by rw [hx, one_div_one_div]
    have H := aux_approx (A := fun x => 1 / x * (ev p (1 / x) / 2 ^ P)) (B := fun x => 1 / x * (ev q (1 / x) / 2 ^ P))
      (r1 := fun x => 1 / x * (1 / x) * (ev (res1 P pf pg) (1 / x) / 2 ^ P))
      (r2 := fun x => 1 / x * (1 / x) * (ev (res2 pf pg) (1 / x) / 2 ^ P)) (a := x) (R := ((E1 : ℝ) + E2) / 2 ^ P) x0
      (fun t ht => by
        refine (hasDerivAt_wq P p (x0.trans_le ht)).congr_deriv ?_
        rw [e1, eq]; ring)
      (fun t ht => by
        refine (hasDerivAt_wq P q (x0.trans_le ht)).congr_deriv ?_
        rw [e2, ep, add_div (2 ^ P : ℝ), div_self hP.ne']; ring)
      (fun t ht => by
        have t0 := x0.trans_le ht
        have u0 : 0 < 1 / t := by positivity
        have u1 : 1 / t ≤ (2 * n : ℕ) / 2 ^ s := by
          refine le_trans ?_ (hw.trans hX'); rw [← hxw]; exact one_div_le_one_div_of_le x0 ht
        have a1 := supP_spec h1 u0 u1
        have a2 := supP_spec h2 u0 u1
        rw [abs_mul (1 / t * (1 / t)), abs_mul (1 / t * (1 / t)), abs_of_pos (mul_pos u0 u0), abs_div, abs_div, abs_of_pos hP, ← mul_add, ← add_div,
          show ((E1 : ℝ) + E2) / 2 ^ P / t ^ 2 = 1 / t * (1 / t) * (((E1 : ℝ) + E2) / 2 ^ P) by field_simp]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add a1 a2) hP.le) (mul_pos u0 u0).le)
      (wq_lim P p) (wq_lim P q)
    rw [hxw] at H
    have fin : ∀ a F : ℝ, |w * a - F| ≤ ((E1 : ℝ) + E2) / 2 ^ P / x → |a - F / w| ≤ e := by
      intro a F h
      rw [show a - F / w = (w * a - F) / w by field_simp, abs_div, abs_of_pos w0, div_le_iff₀ w0]
      refine h.trans ?_
      rw [div_eq_mul_one_div, hxw]
      exact mul_le_mul_of_nonneg_right he' w0.le
    unfold fw gw
    rw [← hx]
    exact ⟨fin _ _ H.1, fin _ _ H.2⟩
  constructor <;> intro w w0 hw <;> dsimp only at hw ⊢ <;> rw [Int.cast_zero, zero_mul, sub_zero, abs_sub_comm]
  · exact (key w w0 hw).1
  · exact (key w w0 hw).2

end Mathri.Special.Si.F64
