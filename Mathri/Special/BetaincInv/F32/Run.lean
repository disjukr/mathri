/-
The whole program computes its model (`fn_run`): `coreF` in the domain, the ends elsewhere.
-/
module

public import Mathri.Special.BetaincInv.F32.Fn
public import Mathri.Special.BetaincInv.F32.RunC

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32

/-- `inIR`. -/
def inF (n : Nms) (f c : Bool) (a b p : Binary32) : Binary32 :=
  coreF n f (extF a) (extF b) (if c then cN 1 - extF p else extF p) (if c then extF p else cN 1 - extF p)

private theorem in_eval (n : Nms) (f c : Bool) (a b p : Binary32) (ua ub up : BitVec 32) :
    (inIR n f c).evalP pool (.cons up (.cons ub (.cons ua (.cons p (.cons b (.cons a .nil)))))) = inF n f c a b p := by
  rw [inIR]
  iterate 4 (refine let_step fun _ h => ?_; simp only [Exp.evalP, Env.get] at h)
  rw [core_eval, inF]
  subst_vars
  cases c
  · simp only [Exp.evalP, Env.get, Bool.false_eq_true, ite_false]; rfl
  · simp only [Exp.evalP, Env.get, ite_true]; rfl

private theorem ends_eval (c : Bool) (ua ub up : BitVec 32) :
    (endsIR c).evalP pool (.cons up (.cons ub (.cons ua .nil))) = endsF c ua ub up := by
  cases c <;> rfl

private theorem gen_run (name ends : String) (e : Exp [.u32, .u32, .u32, .f32, .f32, .f32] .f32) (h : Exp [.u32, .u32, .u32] .f32)
    (a b p : Binary32) :
    (⟨name, .let_ "ua" (.bits (v# 2)) <| .let_ "ub" (.bits (v# 2)) <| .let_ "up" (.bits (v# 2)) <|
      .ite (.ite (.ite (posIR (.succ (.succ .zero))) (posIR (.succ .zero)) (.bconst false)) (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) (.bconst false))
        e (.call (ps := [.u32, .u32, .u32]) (params := ["ua", "ub", "up"]) ends .cold h (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))⟩ : Fn3).run a b p =
      if goodW (F32.wordOf a) (F32.wordOf b) (F32.wordOf p) then
        e.evalP pool (.cons (F32.wordOf p) (.cons (F32.wordOf b) (.cons (F32.wordOf a) (.cons p (.cons b (.cons a .nil))))))
      else h.evalP pool (.cons (F32.wordOf p) (.cons (F32.wordOf b) (.cons (F32.wordOf a) .nil))) := rfl

theorem fn_run (name ends : String) (n : Nms) (f c : Bool) (a b p : Binary32) :
    (fn name ends n f c).run a b p = if goodW (F32.wordOf a) (F32.wordOf b) (F32.wordOf p) then inF n f c a b p
      else endsF c (F32.wordOf a) (F32.wordOf b) (F32.wordOf p) := by
  rw [fn, gen_run, in_eval, ends_eval]

end Mathri.Special.BetaincInv.F32
