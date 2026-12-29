/-
The kernel of the program of `Mathri.Special.BetaincReg.F32.Fn` computes its model (`kerIR_eval`).
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.GammaInc.F32.Run
import Mathri.Special.BetaincReg.F32.RunParts
import Mathri.Special.BetaincReg.F32.RunFar

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data

theorem kerIR_eval (n : Names) (f : Bool) (K : Ker) (a b x : Binary64) :
    (kerIR n f K).evalP pool (.cons x (.cons b (.cons a .nil))) = kerF K f a b x := by
  simp only [kerIR, Exp.evalP, lam_eval, sm_eval, mid_eval, far_eval, Env.get, decide_eq_true_eq]
  simp only [kerF, sideF]
  rfl

end Mathri.Special.BetaincReg.F32
