/-
Polynomials in pieces along a curve, for `a, b ≠ 0`. Polynomials equal everywhere have equal `a·∂/∂a` and `b·∂/∂b` (`Eqv.tA`,
`Eqv.tB`); with the product rule (`eqv_tA_mul`) the first two derivatives of `(k·a - l)³·Q` vanish at `a = l/k` (`J2.cube`), so that a
function that has it added from there on is twice differentiable (`ite_has`).
-/
module

public import Mathri.Special.BesselV.Pol
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Filter Topology

theorem ev2_dA {a : ℝ} (ha : a ≠ 0) (b : ℝ) (M : List (List ℤ)) : HasDerivAt (fun a => ev2 a b M) (a⁻¹ * ev2 a b (tA M)) a := by
  have h1 : HasDerivAt (fun a : ℝ => a) (a * a⁻¹) a := (hasDerivAt_id a).congr_deriv (by rw [mul_inv_cancel₀ ha])
  have h2 : HasDerivAt (fun _ : ℝ => b) (b * 0) a := (hasDerivAt_const a b).congr_deriv (by ring)
  exact (ev2_has h1 h2 M).congr_deriv (by ring)

theorem ev2_dB (a : ℝ) {b : ℝ} (hb : b ≠ 0) (M : List (List ℤ)) : HasDerivAt (fun b => ev2 a b M) (b⁻¹ * ev2 a b (tB M)) b := by
  have h1 : HasDerivAt (fun b : ℝ => b) (b * b⁻¹) b := (hasDerivAt_id b).congr_deriv (by rw [mul_inv_cancel₀ hb])
  have h2 : HasDerivAt (fun _ : ℝ => a) (a * 0) b := (hasDerivAt_const b a).congr_deriv (by ring)
  exact (ev2_has h2 h1 M).congr_deriv (by ring)

/-- Equal as functions. -/
def Eqv (M N : List (List ℤ)) : Prop := ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ev2 a b M = ev2 a b N

theorem eqv_of_dA {M N : List (List ℤ)} (h : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → HasDerivAt (fun a => ev2 a b M) (a⁻¹ * ev2 a b N) a) : Eqv (tA M) N :=
  fun a b ha hb => mul_left_cancel₀ (inv_ne_zero ha) ((ev2_dA ha b M).unique (h a b ha hb))

theorem eqv_of_dB {M N : List (List ℤ)} (h : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → HasDerivAt (fun b => ev2 a b M) (b⁻¹ * ev2 a b N) b) : Eqv (tB M) N :=
  fun a b ha hb => mul_left_cancel₀ (inv_ne_zero hb) ((ev2_dB a hb M).unique (h a b ha hb))

theorem Eqv.tA {M N : List (List ℤ)} (h : Eqv M N) : Eqv (tA M) (tA N) := eqv_of_dA fun a b ha hb =>
  (ev2_dA ha b N).congr_of_eventuallyEq (by filter_upwards [isOpen_ne.mem_nhds ha] with c hc using h c b hc hb)

theorem Eqv.tB {M N : List (List ℤ)} (h : Eqv M N) : Eqv (tB M) (tB N) := eqv_of_dB fun a b ha hb =>
  (ev2_dB a hb N).congr_of_eventuallyEq (by filter_upwards [isOpen_ne.mem_nhds hb] with c hc using h a c ha hc)

theorem eqv_tA_mul (P Q : List (List ℤ)) : Eqv (tA (mul2 P Q)) (add2 (mul2 (tA P) Q) (mul2 P (tA Q))) := eqv_of_dA fun a b ha _ => by
  simp only [mul2_ev]
  exact ((ev2_dA ha b P).mul (ev2_dA ha b Q)).congr_deriv (by rw [add2_ev, mul2_ev, mul2_ev]; ring)

theorem eqv_tB_mul (P Q : List (List ℤ)) : Eqv (tB (mul2 P Q)) (add2 (mul2 (tB P) Q) (mul2 P (tB Q))) := eqv_of_dB fun a b _ hb => by
  simp only [mul2_ev]
  exact ((ev2_dB a hb P).mul (ev2_dB a hb Q)).congr_deriv (by rw [add2_ev, mul2_ev, mul2_ev]; ring)

theorem eqv_tA_add (P Q : List (List ℤ)) : Eqv (tA (add2 P Q)) (add2 (tA P) (tA Q)) := eqv_of_dA fun a b ha _ => by
  simp only [add2_ev]
  exact ((ev2_dA ha b P).add (ev2_dA ha b Q)).congr_deriv (by ring)

theorem eqv_tB_add (P Q : List (List ℤ)) : Eqv (tB (add2 P Q)) (add2 (tB P) (tB Q)) := eqv_of_dB fun a b _ hb => by
  simp only [add2_ev]
  exact ((ev2_dB a hb P).add (ev2_dB a hb Q)).congr_deriv (by ring)

/-- `M` and `N` agree at `(a, b)` with their first two derivatives. -/
structure J2 (a b : ℝ) (M N : List (List ℤ)) : Prop where
  o : ev2 a b M = ev2 a b N
  da : ev2 a b (tA M) = ev2 a b (tA N)
  db : ev2 a b (tB M) = ev2 a b (tB N)
  daa : ev2 a b (tA (tA M)) = ev2 a b (tA (tA N))
  dab : ev2 a b (tB (tA M)) = ev2 a b (tB (tA N))
  dba : ev2 a b (tA (tB M)) = ev2 a b (tA (tB N))
  dbb : ev2 a b (tB (tB M)) = ev2 a b (tB (tB N))

/-- `(k·a - l)³`. -/
def cube (k l : ℤ) : List (List ℤ) := [[-l ^ 3], [3 * k * l ^ 2], [-3 * k ^ 2 * l], [k ^ 3]]

/-- Adding `(k·a - l)³·Q` changes nothing at `k·a = l`. -/
theorem J2.cube {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k l : ℤ) (h : k * a = l) (M Q : List (List ℤ)) :
    J2 a b (add2 M (mul2 (cube k l) Q)) M := by
  have c0 : ev2 a b (BesselV.cube k l) = 0 := by simp only [BesselV.cube, ev2, ev1]; push_cast; rw [← h]; ring
  have cA : ev2 a b (tA (BesselV.cube k l)) = 0 := by
    simp only [BesselV.cube, tA, tA', List.map, ev2, ev1, show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl,
      show ∀ x y : ℤ, Int.add x y = x + y from fun _ _ => rfl]; push_cast; rw [← h]; ring
  have cAA : ev2 a b (tA (tA (BesselV.cube k l))) = 0 := by
    simp only [BesselV.cube, tA, tA', List.map, ev2, ev1, show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl,
      show ∀ x y : ℤ, Int.add x y = x + y from fun _ _ => rfl]; push_cast; rw [← h]; ring
  have cB : ∀ a b : ℝ, ev2 a b (tB (BesselV.cube k l)) = 0 := fun a b => by
    simp only [BesselV.cube, tB, tR, List.map, ev2, ev1, show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]; push_cast; ring
  have cBA : ev2 a b (tB (tA (BesselV.cube k l))) = 0 := by
    simp only [BesselV.cube, tA, tA', tB, tR, List.map, ev2, ev1, show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]; push_cast; ring
  have cAB : ev2 a b (tA (tB (BesselV.cube k l))) = 0 := by
    simp only [BesselV.cube, tA, tA', tB, tR, List.map, ev2, ev1, show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]; push_cast; ring
  have cBB : ev2 a b (tB (tB (BesselV.cube k l))) = 0 := by
    simp only [BesselV.cube, tB, tR, List.map, ev2, ev1, show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]; push_cast; ring
  generalize BesselV.cube k l = P at *
  have eA := (eqv_tA_add M (mul2 P Q))
  have eB := (eqv_tB_add M (mul2 P Q))
  have mA := eqv_tA_mul P Q
  have mB := eqv_tB_mul P Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add2_ev, mul2_ev, c0]; ring
  · rw [eA a b ha hb, add2_ev, mA a b ha hb, add2_ev, mul2_ev, mul2_ev, c0, cA]; ring
  · rw [eB a b ha hb, add2_ev, mB a b ha hb, add2_ev, mul2_ev, mul2_ev, c0, cB]; ring
  · rw [eA.tA a b ha hb, eqv_tA_add _ _ a b ha hb, add2_ev, mA.tA a b ha hb, eqv_tA_add _ _ a b ha hb, add2_ev, eqv_tA_mul _ _ a b ha hb,
      eqv_tA_mul _ _ a b ha hb, add2_ev, add2_ev, mul2_ev, mul2_ev, mul2_ev, c0, cA, cAA]; ring
  · rw [eA.tB a b ha hb, eqv_tB_add _ _ a b ha hb, add2_ev, mA.tB a b ha hb, eqv_tB_add _ _ a b ha hb, add2_ev, eqv_tB_mul _ _ a b ha hb,
      eqv_tB_mul _ _ a b ha hb, add2_ev, add2_ev, mul2_ev, mul2_ev, mul2_ev, mul2_ev, c0, cA, cB, cBA]; ring
  · rw [eB.tA a b ha hb, eqv_tA_add _ _ a b ha hb, add2_ev, mB.tA a b ha hb, eqv_tA_add _ _ a b ha hb, add2_ev, eqv_tA_mul _ _ a b ha hb,
      eqv_tA_mul _ _ a b ha hb, add2_ev, add2_ev, mul2_ev, mul2_ev, mul2_ev, mul2_ev, c0, cA, cB, cAB]; ring
  · rw [eB.tB a b ha hb, eqv_tB_add _ _ a b ha hb, add2_ev, mB.tB a b ha hb, eqv_tB_add _ _ a b ha hb, add2_ev, eqv_tB_mul _ _ a b ha hb,
      eqv_tB_mul _ _ a b ha hb, add2_ev, add2_ev, mul2_ev, mul2_ev, mul2_ev, c0, cB, cBB]; ring

/-- A function in two pieces, with one value and one derivative where they meet. -/
theorem ite_has {a f g : ℝ → ℝ} {k d e x : ℝ} (ha : ContinuousAt a x) (hf : HasDerivAt f d x) (hg : HasDerivAt g e x)
    (h : a x = k → f x = g x ∧ d = e) : HasDerivAt (fun y => if a y ≤ k then f y else g y) (if a x ≤ k then d else e) x := by
  rcases lt_trichotomy (a x) k with hk | hk | hk
  · rw [ite_eq_left hk.le]
    exact hf.congr_of_eventuallyEq (by filter_upwards [ha.eventually_lt_const hk] with y hy using ite_eq_left hy.le)
  · obtain ⟨h1, rfl⟩ := h hk
    rw [ite_self]
    rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
    refine (Tendsto.if' (p := fun y => a y ≤ k) hf hg).congr fun y => ?_
    rw [slope_def_field, slope_def_field, slope_def_field, ite_eq_left hk.le]
    split_ifs
    · rfl
    · rw [h1]
  · rw [ite_eq_right (not_le.2 hk)]
    exact hg.congr_of_eventuallyEq (by filter_upwards [ha.eventually_const_lt hk] with y hy using ite_eq_right (not_le.2 hy))

end Mathri.Special.BesselV
