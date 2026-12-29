/-
The program of `Mathri.Special.BetaincReg.F32.Fn` computes its model: `fn_run`.
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.GammaInc.F32.Run
import Mathri.Special.BetaincReg.F32.RunKer

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data

private theorem badXI_eval {Γ : List Ty} (u : Var Γ .u32) (ρ : Env Γ) : (badXI u).evalP pool ρ = badX (ρ.get u) := rfl
private theorem bothI_eval {Γ : List Ty} (p q : Exp Γ .bool) (ρ : Env Γ) :
    (bothI p q).evalP pool ρ = (p.evalP pool ρ && q.evalP pool ρ) := by
  simp only [bothI, Exp.evalP]; cases p.evalP pool ρ <;> simp

private theorem coldIR_eval (ua ub ux : BitVec 32) : coldIR.evalP pool (.cons ux (.cons ub (.cons ua .nil))) = coldF ua ub ux := by
  simp only [coldIR, Exp.evalP, badIR_eval, badXI_eval, bothI_eval, zeroIR_eval, infIR_eval]
  rfl

theorem fn_run (name cold : String) (n : Names) (K : Ker) (f : Bool) (a b x : Binary32) : (fn name cold n K f).run a b x = fnF K f a b x := by
  have h1 := kerIR_eval n f K (extF a) (extF b) (extF x)
  have h2 := coldIR_eval (F32.wordOf a) (F32.wordOf b) (F32.wordOf x)
  unfold fnF goodW
  rw [← h1, ← h2]
  change (fn name cold n K f).body.evalP pool (.cons x (.cons b (.cons a .nil))) = _
  unfold fn
  generalize kerIR n f K = k
  generalize coldIR = c
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.BetaincReg.F32
