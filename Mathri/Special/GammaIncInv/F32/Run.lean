/-
The program of `Mathri.Special.GammaIncInv.F32.Fn` computes its model: `fn_run`.
-/
module

public import Mathri.Special.GammaIncInv.F32.Fn
public import Mathri.Special.GammaIncInv.F32.RunParts

@[expose] public section

namespace Mathri.Special.GammaIncInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Data Mathri.Special.GammaInc

theorem call3_eval (nm : String) (b : Exp [.f64, .f64, .f64] .f64) {Γ : List Ty} (A P Q : Exp Γ .f64) (ρ : Env Γ) :
    (call3 nm b A P Q).evalP pool ρ = b.evalP pool (.cons (Q.evalP pool ρ) (.cons (P.evalP pool ρ) (.cons (A.evalP pool ρ) .nil))) := rfl

theorem e0_eval (c : Bool) {Γ : List Ty} (ρ : Env Γ) : (e0 c : Exp Γ .f32).evalP pool ρ = at0 c := by cases c <;> rfl
theorem at0_not (c : Bool) : at0 (!c) = at1 c := by cases c <;> rfl

theorem coldIR_eval (c : Bool) (ua up : BitVec 32) : (coldIR c).evalP pool (.cons up (.cons ua .nil)) = coldF c ua up := by
  simp only [coldIR, Exp.evalP, e0_eval, at0_not]; rfl

theorem inIR_eval (n : Names) (K : Ker) (c : Bool) (a p : Binary32) (ua up : BitVec 32) :
    (inIR n K c).evalP pool (.cons up (.cons ua (.cons p (.cons a .nil)))) = inF K c a p := by
  cases c <;>
  · simp only [inIR, Exp.evalP, call3_eval, bigIR_eval, smallIR_eval, Env.get, decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true]
    rfl

theorem fn_run (name cold : String) (n : Names) (K : Ker) (c : Bool) (a p : Binary32) : (fn name cold n K c).run a p = fnF K c a p := by
  have h1 := inIR_eval n K c a p (F32.wordOf a) (F32.wordOf p)
  have h2 := coldIR_eval c (F32.wordOf a) (F32.wordOf p)
  unfold fnF goodW posW
  rw [← h1, ← h2]
  change (fn name cold n K c).body.evalP pool (.cons p (.cons a .nil)) = _
  simp only [fn, posIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.GammaIncInv.F32
