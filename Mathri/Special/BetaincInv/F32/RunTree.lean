/-
The program of the series as a tree (`IrS.lean`) computes its model (`SFn.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.IrS
public import Mathri.Special.BetaincReg.F32.RunParts

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

set_option maxRecDepth 20000 in
theorem tree_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B X : Exp Γ .f64) (ρ : Env Γ) :
    (treeC n f A B X).evalP pool ρ = treeF f (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) := by
  change (treeB f).evalP pool (.cons _ (.cons _ (.cons _ .nil))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize X.evalP pool ρ = x
  simp only [treeB, Exp.evalP, ma_eval, Env.get]
  simp only [treeF, j8F, j4F, j2F, lfF, jnF]
  rfl

end Mathri.Special.BetaincInv.F32
