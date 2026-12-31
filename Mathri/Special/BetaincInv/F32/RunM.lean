/-
The end of the program (`fin` of `Prog.lean`), the step and its check, computes its model `finF` (`HotF.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.RunB
public import Mathri.Special.BetaincInv.F32.Prog
public import Mathri.Special.BetaincInv.F32.HotF

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

/-- A truth value as a word. -/
def bw (p : Bool) : BitVec 32 := if p then 1#32 else 0#32

theorem bwI_bw {Γ : List Ty} (p : Exp Γ .bool) (ρ : Env Γ) : (bwI p).evalP pool ρ = bw (p.evalP pool ρ) := rfl
theorem bw_and (p q : Bool) : bw p &&& bw q = bw (andb p q) := by cases p <;> cases q <;> rfl
theorem bw_or (p q : Bool) : bw p ||| bw q = bw (orb p q) := by cases p <;> cases q <;> rfl
theorem bw_xor (p q : Bool) : bw p ^^^ bw q = bw (xor p q) := by cases p <;> cases q <;> rfl
theorem bw_not (p : Bool) : bw p ^^^ 1#32 = bw (if p then false else true) := by cases p <;> rfl
theorem bw_eq (p : Bool) : decide (bw p = 1#32) = p := by cases p <;> rfl

/-- Bind the value of the next `let_`, evaluated. -/
macro "bind_let" : tactic => `(tactic| (refine let_step fun _ h => ?_; simp only [Exp.evalP, abs_eval, ge0_eval, side_eval, lam_eval, k_eval,
  bwI_bw, bw_and, bw_or, bw_xor, bw_not, bw_eq, Env.get] at h))

theorem fin_eval (n : Nms) (f : Bool) (g u d w z : Binary64) (ok tiny up rt uk : Bool) (k0 s dd y x : Binary64) (un : Bool)
    (r q p b a : Binary64) (sw : Bool) (q0 p0 b0 a0 : Binary64) :
    (fin n f).evalP pool (.cons g (.cons u (.cons d (.cons w (.cons z (.cons ok (.cons tiny (.cons up (.cons rt (.cons uk (.cons k0
      (.cons s (.cons dd (.cons y (.cons x (.cons un (.cons r (.cons q (.cons p (.cons b (.cons a (.cons sw (.cons q0 (.cons p0
      (.cons b0 (.cons a0 .nil)))))))))))))))))))))))))) = finF rt up tiny ok z w d r u g (coldF f a0 b0 p0 q0) := by
  rw [fin]
  iterate 2 refine note_step ?_
  iterate 17 bind_let
  refine note_step ?_
  iterate 10 bind_let
  simp only [Exp.evalP, cold_eval, abs_eval, bwI_bw, bw_and, bw_or, bw_xor, bw_eq, Env.get]
  subst_vars
  rfl

end Mathri.Special.BetaincInv.F32
