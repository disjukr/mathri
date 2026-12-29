/-
The fraction in the program of `Mathri.Special.BetaincReg.F32.Fn` computes its model (`far_eval`).
-/
module

public import Mathri.Special.BetaincReg.F32.RunParts

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data

/-- The functions of the parameters with the inputs of the branches not taken made harmless. -/
private theorem nF_alt (c : Bool) (Z : Binary64) :
    (if c then hF (if c then ExecFloat.Binary.ofNatBits (wN 1) / Z else ExecFloat.Binary.ofNatBits (wN 0))
      else rgF (if c then ExecFloat.Binary.ofNatBits (wN 0) else Z) * Z) = nF c Z := by
  cases c
  · simp only [nF, Bool.false_eq_true, ite_false]
  · simp only [nF, ite_true]; rfl

private theorem farF_def (K : Ker) (f : Bool) (A B X Y D R : Binary64) (s : Bool) :
    farF K f A B X Y D R s = outV s (expF (gfl (D * (cN 1 / A)) (ge8 A)) (ge8 A) (ge8 B) (crF A B R) A B R X Y D)
      (vF K f (gfl (D * (cN 1 / A)) (ge8 A)) (ge8 A) (ge8 B) (crF A B R) A B R X Y D) := rfl

private theorem out_eval (s : Bool) {E E' V V' : Binary64} (hE : E' = E) (hV : V' = V) :
    (if E' < ExecFloat.Binary.ofNatBits wEm then end32 s else rndF (if s = true then ExecFloat.Binary.ofNatBits (wN 1) - V' else V')) =
      outV s E V := by rw [hE, hV]; rfl

private theorem v_eval (K : Ker) (f g cA cB cR : Bool) (A B X Y D R : Binary64) :
    ExecFloat.Binary.sqrt ((if cA then A * c64 wI2pi else cN 1) * (if cB then B * c64 wI2pi else cN 1) * (if cR then cN 1 / R * c64 w2pi else cN 1)) *
      ((if cA then hF (if cA then cN 1 / A else cN 0) else rgF (if cA then cN 0 else A) * A) *
        (if cB then hF (if cB then cN 1 / B else cN 0) else rgF (if cB then cN 0 else B) * B) /
        (if cR then hF (if cR then cN 1 / R else cN 0) else rgF (if cR then cN 0 else R) * R)) *
      K.ex.run (expF g cA cB cR A B R X Y D) * loF f A B R X Y (-D) = vF K f g cA cB cR A B R X Y D := by
  have h : ∀ (c : Bool) (Z : Binary64), (if c then hF (if c then cN 1 / Z else cN 0) else rgF (if c then cN 0 else Z) * Z) = nF c Z := nF_alt
  rw [h, h, h]; rfl

theorem far_eval (n : Names) (f : Bool) (K : Ker) {Γ : List Ty} (A B X Y D R : Exp Γ .f64) (s : Exp Γ .bool) (ρ : Env Γ) :
    (farC n f K A B X Y D R s).evalP pool ρ = farF K f (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (D.evalP pool ρ)
      (R.evalP pool ρ) (s.evalP pool ρ) := by
  change (farIR n f K).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize X.evalP pool ρ = x
  generalize Y.evalP pool ρ = y
  generalize D.evalP pool ρ = d
  generalize R.evalP pool ρ = r
  generalize s.evalP pool ρ = s
  simp only [farIR, Exp.evalP, lg_eval, h_eval, rg_eval, lo_eval, ge8_eval, crI_eval, gflI_eval, endI_eval, callD_evalP, Env.get, decide_eq_true_eq]
  refine (out_eval s ?_ ?_).trans (farF_def K f a b x y d r s).symm
  · rfl
  · exact v_eval K f (gfl (d * (cN 1 / a)) (ge8 a)) (ge8 a) (ge8 b) (crF a b r) a b x y d r

end Mathri.Special.BetaincReg.F32
