/-
The approximation `iT v x = e^E/√(2πR)·T(3s/2, p)` of `I_v x`, `T` in the three pieces `iPc` (`iJ`: a derivative of `T` along `x`,
piece by piece): its derivative (`iTD`), and the residual of Bessel's equation, `e^E/√(2πR)·c²·iL/(54s)` (`iTD_has`).
-/
module

public import Mathri.Special.BesselV.FarIPc
public import Mathri.Special.BesselV.Pre
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Set Filter Topology

variable {v x : ℝ}

/-- `e^E/√(2πR)`. -/
noncomputable def iF (v x : ℝ) : ℝ := 1 / √(2 * Real.pi) * (Real.exp (aE v x) / √(aR v x))

theorem iF_pos (v : ℝ) (hx : 0 < x) : 0 < iF v x :=
  mul_pos (one_div_pos.2 (Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos))) (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (aR_pos v hx)))

theorem iF_has (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (iF v) (iF v x * (aR v x - aP v x / 2 - aC v x ^ 2 / 2) / x) x := by
  have h0 := aR_pos v hx
  have h1 := Real.sqrt_pos.2 h0
  have h2 := Real.mul_self_sqrt h0.le
  refine (((aE_has hv hx).exp.div ((aR_has v hx).sqrt h0.ne') h1.ne').const_mul (1 / √(2 * Real.pi))).congr_deriv ?_
  rw [iF, Real.sq_sqrt h0.le]
  generalize √(aR v x) = r at *
  rw [← h2]
  field_simp

/-- The piece of `a`. -/
noncomputable def iKx (a : ℝ) : ℕ := if a ≤ 1 / 9 then 0 else if a ≤ 1 / 3 then 1 else 2

/-- `f T` at `(3s/2, p)`. -/
noncomputable def iJ (f : List (List ℤ) → List (List ℤ)) (v x : ℝ) : ℝ := ev2 (3 / 2 * aS v x) (aP v x) (f (iPc (iKx (3 / 2 * aS v x))))

private theorem iJ_eq (f : List (List ℤ) → List (List ℤ)) (v x : ℝ) : iJ f v x = if 3 / 2 * aS v x ≤ 1 / 9 then ev2 (3 / 2 * aS v x) (aP v x) (f (iPc 0)) else
    if 3 / 2 * aS v x ≤ 1 / 3 then ev2 (3 / 2 * aS v x) (aP v x) (f (iPc 1)) else ev2 (3 / 2 * aS v x) (aP v x) (f (iPc 2)) := by
  rw [iJ, iKx]; split_ifs <;> rfl

private theorem a_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x => 3 / 2 * aS v x) (3 / 2 * aS v x * (-((1 - aS v x) * aC v x ^ 2) / x)) x :=
  ((aS_has v hx).const_mul (3 / 2)).congr_deriv (by ring)

/-- The derivative of `f T`, if the values and the derivatives of the pieces agree where they meet. -/
private theorem iJ_has (f : List (List ℤ) → List (List ℤ)) (v : ℝ) (hx : 0 < x)
    (h : ∀ k : ℕ, k < 2 → 3 / 2 * aS v x = (if k = 0 then 1 / 9 else 1 / 3 : ℝ) → ev2 (3 / 2 * aS v x) (aP v x) (f (iPc (k + 1))) = ev2 (3 / 2 * aS v x) (aP v x) (f (iPc k)) ∧
      ev2 (3 / 2 * aS v x) (aP v x) (tA (f (iPc (k + 1)))) = ev2 (3 / 2 * aS v x) (aP v x) (tA (f (iPc k))) ∧
      ev2 (3 / 2 * aS v x) (aP v x) (tB (f (iPc (k + 1)))) = ev2 (3 / 2 * aS v x) (aP v x) (tB (f (iPc k)))) :
    HasDerivAt (iJ f v) (-(aC v x ^ 2 * ((1 - aS v x) * iJ (tA ∘ f) v x + iJ (tB ∘ f) v x)) / x) x := by
  have ha := a_has v hx
  have d := fun k => ev2_has ha (aP_has v hx) (f (iPc k))
  have h1 := h 1 (by norm_num)
  have h0 := h 0 (by norm_num)
  simp only [one_ne_zero, ite_false, ite_true, zero_add, one_add_one_eq_two] at h0 h1
  have i1 := ite_has (k := 1 / 3) ha.continuousAt (d 1) (d 2) fun e => by
    obtain ⟨e1, e2, e3⟩ := h1 e
    exact ⟨e1.symm, by rw [e2, e3]⟩
  have i0 := ite_has (k := 1 / 9) ha.continuousAt (d 0) i1 fun e => by
    have k3 : 3 / 2 * aS v x ≤ 1 / 3 := by rw [e]; norm_num
    obtain ⟨e1, e2, e3⟩ := h0 e
    rw [ite_eq_left k3, ite_eq_left k3]
    exact ⟨e1.symm, by rw [e2, e3]⟩
  have e : iJ f v = _ := funext (iJ_eq f v)
  rw [e]
  refine i0.congr_deriv ?_
  rw [iJ_eq, iJ_eq]
  simp only [Function.comp_apply]
  split_ifs <;> ring

private theorem knot (hv : 0 ≤ v) (hx : 0 < x) (k : ℕ) (hk : k < 2) (e : 3 / 2 * aS v x = (if k = 0 then 1 / 9 else 1 / 3 : ℝ)) :
    J2 (3 / 2 * aS v x) (aP v x) (iPc (k + 1)) (iPc k) := by
  have a0 : 3 / 2 * aS v x ≠ 0 := (mul_pos (by norm_num) (aS_pos v hx)).ne'
  have b0 := (aP_pos hv hx).ne'
  interval_cases k
  · simp only [ite_true] at e
    exact J2.cube a0 b0 9 1 (by rw [e]; norm_num) iQ0 iQ1
  · simp only [one_ne_zero, ite_false] at e
    exact J2.cube a0 b0 3 1 (by rw [e]; norm_num) _ iQ2

/-- `D = (1-s)·a∂T/∂a + p∂T/∂p`. -/
noncomputable def iDD (v x : ℝ) : ℝ := (1 - aS v x) * iJ tA v x + iJ tB v x

theorem iJ_id (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (iJ id v) (-(aC v x ^ 2 * iDD v x) / x) x :=
  iJ_has id v hx fun k hk e => ⟨(knot hv hx k hk e).o, (knot hv hx k hk e).da, (knot hv hx k hk e).db⟩

theorem iDD_has (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (iDD v)
    ((aS v x * (1 - aS v x) * (1 - aP v x ^ 2) * iJ tA v x
      + (1 - aS v x) * (-(1 - aP v x ^ 2) * ((1 - aS v x) * iJ (tA ∘ tA) v x + iJ (tB ∘ tA) v x))
      + -(1 - aP v x ^ 2) * ((1 - aS v x) * iJ (tA ∘ tB) v x + iJ (tB ∘ tB) v x)) / x) x := by
  have hA := iJ_has tA v hx fun k hk e => ⟨(knot hv hx k hk e).da, (knot hv hx k hk e).daa, (knot hv hx k hk e).dab⟩
  have hB := iJ_has tB v hx fun k hk e => ⟨(knot hv hx k hk e).db, (knot hv hx k hk e).dba, (knot hv hx k hk e).dbb⟩
  refine (((aS_has v hx).const_sub 1).mul hA |>.add hB).congr_deriv ?_
  rw [show 1 - aP v x ^ 2 = aC v x ^ 2 by linear_combination -(cp_sq v hx)]
  ring

/-- `e^E/√(2πR)·T(3s/2, p)`. -/
noncomputable def iT (v x : ℝ) : ℝ := iF v x * iJ id v x

/-- `x·(iT)'`. -/
noncomputable def iTD (v x : ℝ) : ℝ := iF v x * ((aR v x - aP v x / 2 - aC v x ^ 2 / 2) * iJ id v x - aC v x ^ 2 * iDD v x)

theorem iT_has (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (iT v) (iTD v x / x) x := by
  refine ((iF_has hv hx).mul (iJ_id hv hx)).congr_deriv ?_
  rw [iTD]; ring

/-- **The residual.** -/
theorem iTD_has (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (iTD v)
    ((x ^ 2 + v ^ 2) / x * iT v x + iF v x * aC v x ^ 2 * (iJ iL v x / (54 * aS v x)) / x) x := by
  have a1 := (((aR_has v hx).sub ((aP_has v hx).div_const 2)).sub (((aC_has v hx).pow 2).div_const 2)).mul (iJ_id hv hx)
  have h := (iF_has hv hx).mul (a1.sub (((aC_has v hx).pow 2).mul (iDD_has hv hx)))
  refine h.congr_deriv ?_
  have s0 := aS_pos v hx
  have eL : iJ iL v x = -54 * ((2 * aS v x * aP v x ^ 2 + 2 * ((1 - aS v x) - aS v x * (aP v x + (1 - aP v x ^ 2)) / 2)) * iDD v x
      + aS v x * (aS v x * (1 - aS v x) * (1 - aP v x ^ 2) * iJ tA v x
      + (1 - aS v x) * (-(1 - aP v x ^ 2) * ((1 - aS v x) * iJ (tA ∘ tA) v x + iJ (tB ∘ tA) v x))
      + -(1 - aP v x ^ 2) * ((1 - aS v x) * iJ (tA ∘ tB) v x + iJ (tB ∘ tB) v x)) - aS v x * aP v x * (1 - 5 * aP v x / 4) * iJ id v x) :=
    iL_ev (s := aS v x) rfl _ rfl rfl
  have e := aS_mul v hx
  have hc := cp_sq v hx
  have hv2 : x ^ 2 + v ^ 2 = aR v x ^ 2 - aP v x * aR v x + 1 / 4 := by
    linear_combination -(aR_sq v x) - v_eq v hx
  rw [eL]
  generalize aS v x * (1 - aS v x) * (1 - aP v x ^ 2) * iJ tA v x
      + (1 - aS v x) * (-(1 - aP v x ^ 2) * ((1 - aS v x) * iJ (tA ∘ tA) v x + iJ (tB ∘ tA) v x))
      + -(1 - aP v x ^ 2) * ((1 - aS v x) * iJ (tA ∘ tB) v x + iJ (tB ∘ tB) v x) = Dt
  have e1 : ∀ D T : ℝ, -54 * ((2 * aS v x * aP v x ^ 2 + 2 * ((1 - aS v x) - aS v x * (aP v x + (1 - aP v x ^ 2)) / 2)) * D
      + aS v x * Dt - aS v x * aP v x * (1 - 5 * aP v x / 4) * T) / (54 * aS v x) =
      -((2 * aP v x ^ 2 + 2 * aR v x - aP v x - (1 - aP v x ^ 2)) * D + Dt - aP v x * (1 - 5 * aP v x / 4) * T) := fun D T => by
    rw [div_eq_iff (by positivity)]
    linear_combination 54 * (2 * D) * e
  rw [e1, hv2, iT]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  generalize iDD v x = D
  generalize iJ id v x = T
  generalize iF v x = F
  clear * - hc hx
  generalize aR v x = R at *
  generalize aP v x = p at *
  generalize aC v x = c at *
  push_cast
  field_simp
  linear_combination 4 * F * (T * (c ^ 2 + 1) + 4 * c ^ 2 * D) * hc

end Mathri.Special.BesselV
