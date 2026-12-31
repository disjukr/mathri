/-
What the functions of the program that are out of line compute: `ratF`, `bigF`, and `farF` or `lowF` (`Fn.lean`).
-/
module

public import Mathri.Special.GammaIncInv.F32.Fn

@[expose] public section

namespace Mathri.Special.GammaIncInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Data Mathri.Special.GammaInc

abbrev pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem tbIR_eval {Γ : List Ty} (r : Var Γ .u32) (ρ : Env Γ) (k : ℕ) : (tbIR r k).evalP pool ρ = tbF (ρ.get r) k := rfl

theorem est_tb {Γ : List Ty} (vs : List (Var Γ .f64)) (r : Var Γ .u32) (l : List ℕ) (ρ : Env Γ) :
    (estIR vs (l.map (tbIR r))).evalP pool ρ = estF (vs.map ρ.get) (l.map (tbF (ρ.get r))) := by
  rw [estIR_eval, List.map_map]; rfl

theorem est_w (ws : List Nat) {Γ : List Ty} (vs : List (Var Γ .f64)) (ρ : Env Γ) :
    (estIR vs (f64s ws)).evalP pool ρ = estF (vs.map ρ.get) (cs64 ws) := by
  rw [estIR_eval]; congr 1; simp only [f64s, List.map_map]; rfl

theorem est_two {Γ : List Ty} (xs vs : List (Var Γ .f64)) (r : Var Γ .u32) (ll : List (List ℕ)) (ρ : Env Γ) :
    (estIR xs (ll.map fun l => estIR vs (l.map (tbIR r)))).evalP pool ρ =
      estF (xs.map ρ.get) (ll.map fun l => estF (vs.map ρ.get) (l.map (tbF (ρ.get r)))) := by
  rw [estIR_eval, List.map_map]; congr 1; apply List.map_congr_left; intro l _; exact est_tb vs r l ρ

theorem est_two' {Γ : List Ty} (xs vs : List (Var Γ .f64)) (r : Var Γ .u32) (l0 : List ℕ) (ll : List (List ℕ)) (ρ : Env Γ) :
    (estIR xs (estIR vs (.f64 (wN 1) :: l0.map (tbIR r)) :: ll.map fun l => estIR vs (l.map (tbIR r)))).evalP pool ρ =
      estF (xs.map ρ.get) (estF (vs.map ρ.get) (cN 1 :: l0.map (tbF (ρ.get r))) :: ll.map fun l => estF (vs.map ρ.get) (l.map (tbF (ρ.get r)))) := by
  rw [estIR_eval, List.map_cons, List.map_map, estIR_eval, List.map_cons, List.map_map]
  congr 1; congr 1; apply List.map_congr_left; intro l _; exact est_tb vs r l ρ

theorem ratBody_eval (s w : Binary64) (r : BitVec 32) : ratBody.evalP pool (.cons r (.cons w (.cons s .nil))) = ratF s w r := by
  simp only [ratBody, Exp.evalP, est_two, est_two', tbIR_eval, List.map_cons, List.map_nil, Env.get]; rfl

theorem call_rat (nm : String) {Γ : List Ty} (S W : Exp Γ .f64) (r : Exp Γ .u32) (ρ : Env Γ) :
    (ratCall nm S W r).evalP pool ρ = ratF (S.evalP pool ρ) (W.evalP pool ρ) (r.evalP pool ρ) := ratBody_eval _ _ _

theorem callD_evalP (nm : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (callD nm f a).evalP pool ρ = f.run (a.evalP pool ρ) := rfl

theorem bigIR_eval (n : Names) (K : Ker) (a p q : Binary64) :
    (bigIR n K).evalP pool (.cons q (.cons p (.cons a .nil))) = bigF K a p q := by
  simp only [bigIR, Exp.evalP, est_w, call_rat, callD_evalP, List.map_cons, List.map_nil, Env.get, decide_eq_true_eq]
  unfold bigF etaF
  by_cases h : p < q
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h]; rfl

theorem smallIR_eval (n : Names) (K : Ker) (a p q : Binary64) :
    (smallIR n K).evalP pool (.cons q (.cons p (.cons a .nil))) = if tailF a q then farF K a q else lowF K a p q := by
  simp only [smallIR, Exp.evalP, est_tb, tbIR_eval, call_rat, callD_evalP, List.map_cons, List.map_nil, Env.get, decide_eq_true_eq]
  have e : tailF a q = (if a < cN 1 then decide (q < a * ((c64 wPhi2 * a + c64 wPhi1) * a + c64 wPhi0)) else false) := rfl
  by_cases h : tailF a q = true
  · have h' := h
    rw [e] at h'
    rw [ite_eq_left h]
    refine (ite_eq_left h').trans ?_
    have m : ∀ x y : Binary64, (if (if a < cN 1 then decide (q < a * ((c64 wPhi2 * a + c64 wPhi1) * a + c64 wPhi0)) else false) = true then x else y) = x :=
      fun x y => ite_eq_left h'
    unfold farF
    erw [m]
    rfl
  · have h' := h
    rw [e] at h'
    rw [ite_eq_right h]
    refine (ite_eq_right h').trans ?_
    have m : ∀ x y : Binary64, (if (if a < cN 1 then decide (q < a * ((c64 wPhi2 * a + c64 wPhi1) * a + c64 wPhi0)) else false) = true then x else y) = y :=
      fun x y => ite_eq_right h'
    unfold lowF lbF
    erw [m]
    rfl

end Mathri.Special.GammaIncInv.F32
