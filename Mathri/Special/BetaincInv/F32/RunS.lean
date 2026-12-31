/-
The program of the small form (`IrS.lean`) computes its model (`SFn.lean`, `AtS.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.RunK
public import Mathri.Special.BetaincInv.F32.RunTree
public import Mathri.Special.BetaincReg.F32.RunParts

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

theorem ex_eval (n : Nms) {Γ : List Ty} (T : Exp Γ .f64) (ρ : Env Γ) : (exC n T).evalP pool ρ = expsF (T.evalP pool ρ) := rfl

theorem sm_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B X Y K : Exp Γ .f64) (ρ : Env Γ) :
    (smC n f A B X Y K).evalP pool ρ =
      (smU f (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (K.evalP pool ρ),
        smG f (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ), ()) := by
  change (smB n f).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize X.evalP pool ρ = x
  generalize Y.evalP pool ρ = y
  generalize K.evalP pool ρ = k
  simp only [smB, Exp.evalP, tree_eval, ex_eval, lg_eval, lg0_eval, Env.get, decide_eq_true_eq]
  simp only [smU, smG, smqF, smrF]
  rfl

end Mathri.Special.BetaincInv.F32
