/-
The program of `Mathri.Special.GammaInc.F32.Fn` computes its model: `fn_run`.
-/
module

public import Mathri.Special.GammaInc.F32.Fn

@[expose] public section

namespace Mathri.Special.GammaInc.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Data

abbrev pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem est_eval (ws : List Nat) {Γ : List Ty} (vs : List (Var Γ .f64)) (ρ : Env Γ) :
    (estIR vs (f64s ws)).evalP pool ρ = estF (vs.map ρ.get) (cs64 ws) := by
  rw [estIR_eval]; congr 1; simp only [f64s, List.map_map]; rfl

theorem gBody_eval (a x : Binary64) : gBody.evalP pool (.cons x (.cons a .nil)) = gF a x := by
  simp only [gBody, Exp.evalP, gIR_eval, Env.get]; rfl

theorem sBody_eval (a w : Binary64) : sBody.evalP pool (.cons w (.cons a .nil)) = sF a w := by
  simp only [sBody, Exp.evalP, estIR_eval, List.map_cons, List.map_nil, Env.get]; rfl

theorem call_s (nm : String) {Γ : List Ty} (A W : Exp Γ .f64) (ρ : Env Γ) :
    (call2 nm sBody A W).evalP pool ρ = sF (A.evalP pool ρ) (W.evalP pool ρ) := sBody_eval _ _
theorem call_g (nm : String) {Γ : List Ty} (A X : Exp Γ .f64) (ρ : Env Γ) :
    (call2 nm gBody A X).evalP pool ρ = gF (A.evalP pool ρ) (X.evalP pool ρ) := gBody_eval _ _
theorem callD_evalP (nm : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (callD nm f a).evalP pool ρ = f.run (a.evalP pool ρ) := rfl

theorem smallBody_eval (n : Names) (K : Ker) (a x : Binary64) :
    (smallBody n K).evalP pool (.cons x (.cons a .nil)) = smallF K a x := by
  simp only [smallBody, Exp.evalP, est_eval, call_g, callD_evalP, List.map_cons, List.map_nil, Env.get]; rfl

theorem call_small (nm : String) (n : Names) (K : Ker) {Γ : List Ty} (A X : Exp Γ .f64) (ρ : Env Γ) :
    (call2 nm (smallBody n K) A X).evalP pool ρ = smallF K (A.evalP pool ρ) (X.evalP pool ρ) := smallBody_eval _ _ _ _

theorem outIR_eval (c q : Bool) {Γ : List Ty} (e : Exp Γ .f64) (ρ : Env Γ) :
    (outIR c q e).evalP pool ρ = outF c q (e.evalP pool ρ) := by
  unfold outIR outF; split_ifs <;> rfl

theorem p0_eval (c : Bool) {Γ : List Ty} (ρ : Env Γ) : (endIR.p0 c : Exp Γ .f32).evalP pool ρ = atP0 c := by cases c <;> rfl
theorem atP0_not (c : Bool) : atP0 (!c) = atP1 c := by cases c <;> rfl

theorem endIR_eval (c : Bool) {Γ : List Ty} (D : Var Γ .f64) (ρ : Env Γ) :
    (endIR c D).evalP pool ρ = if ρ.get D < cN 0 then atP0 c else atP1 c := by
  simp only [endIR, Exp.evalP, p0_eval, atP0_not]; rfl

theorem rtIR_eval {Γ : List Ty} (A : Var Γ .f64) (ρ : Env Γ) : (rtIR A).evalP pool ρ = rtF (ρ.get A) := rfl

theorem ec_eval {Γ : List Ty} (Z : Binary64) (ρ : Env Γ) : (ecBody (Γ := Γ)).evalP pool (.cons Z ρ) = ecF Z := ecBody_eval Z ρ

theorem midIR_eval (n : Names) (K : Ker) (c : Bool) (a x d : Binary64) :
    (midIR n K c).evalP pool (.cons d (.cons x (.cons a .nil))) = midF K c a x d := by
  simp only [midIR, Exp.evalP, est_eval, endIR_eval, rtIR_eval, call_s, callD_evalP, ec_eval, List.map_cons, List.map_nil, Env.get,
    decide_eq_true_eq]
  unfold midF temF
  by_cases h : d < cN 0
  · have h' : d < ExecFloat.Binary.ofNatBits (wN 0) := h
    simp only [ite_eq_left h, ite_eq_left h']; cases c <;> rfl
  · have h' : ¬ d < ExecFloat.Binary.ofNatBits (wN 0) := h
    simp only [ite_eq_right h, ite_eq_right h']; cases c <;> rfl

theorem prIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) : (prIR (Γ := Γ)).evalP pool (.cons (a * a + cN 17 * a) ρ) = prF a := rfl

theorem farIR_eval (n : Names) (K : Ker) (c : Bool) (a x d : Binary64) :
    (farIR n K c).evalP pool (.cons d (.cons x (.cons a .nil))) = farF K c a x d := by
  simp only [farIR, Exp.evalP, est_eval, endIR_eval, outIR_eval, rtIR_eval, call_serH, call_cf, callD_evalP, List.map_cons, List.map_nil,
    Env.get, decide_eq_true_eq]
  unfold farF feF dsF
  by_cases h : a < cN 8
  · have h' : a < ExecFloat.Binary.ofNatBits (wN 8) := h
    simp only [ite_eq_left h, ite_eq_left h']; rfl
  · have h' : ¬ a < ExecFloat.Binary.ofNatBits (wN 8) := h
    simp only [ite_eq_right h, ite_eq_right h']; rfl

theorem farTest_eval (a x d : Binary64) :
    farTest.evalP pool (.cons d (.cons x (.cons a .nil))) = decide (nearF a x < (if x < a then a else x)) := by
  simp only [farTest, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem kerIR_eval (n : Names) (K : Ker) (c : Bool) (a x : Binary64) :
    (kerIR n K c).evalP pool (.cons x (.cons a .nil)) = kerF K c a x := by
  cases c
  · simp only [kerIR, Exp.evalP, midIR_eval, farIR_eval, farTest_eval, Env.get, decide_eq_true_eq]
    simp only [kerF, Bool.false_eq_true, ite_false]
  · simp only [kerIR, Exp.evalP, midIR_eval, farIR_eval, farTest_eval, call_small, Env.get, decide_eq_true_eq]
    simp only [kerF, isSmall, ite_true, decide_eq_true_eq]
    rfl

theorem badIR_eval {Γ : List Ty} (u : Var Γ .u32) (ρ : Env Γ) : (badIR u).evalP pool ρ = badW (ρ.get u) := by
  rfl
theorem zeroIR_eval {Γ : List Ty} (u : Var Γ .u32) (ρ : Env Γ) : (zeroIR u).evalP pool ρ = zeroW (ρ.get u) := rfl
theorem infIR_eval {Γ : List Ty} (u : Var Γ .u32) (ρ : Env Γ) : (infIR u).evalP pool ρ = infW (ρ.get u) := rfl

theorem coldIR_eval (c : Bool) (ua ux : BitVec 32) : (coldIR c).evalP pool (.cons ux (.cons ua .nil)) = coldF c ua ux := by
  simp only [coldIR, Exp.evalP, p0_eval, atP0_not, badIR_eval, zeroIR_eval, infIR_eval]
  rfl

theorem fn_run (name cold : String) (n : Names) (K : Ker) (c : Bool) (a x : Binary32) : (fn name cold n K c).run a x = fnF K c a x := by
  have h1 := kerIR_eval n K c (extF a) (extF x)
  have h2 := coldIR_eval c (F32.wordOf a) (F32.wordOf x)
  unfold fnF goodW
  rw [← h1, ← h2]
  change (fn name cold n K c).body.evalP pool (.cons x (.cons a .nil)) = _
  simp only [fn, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.GammaInc.F32
