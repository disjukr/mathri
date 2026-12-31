/-
The programs of the fraction, of the uniform form, of the side and of the residual (`IrF.lean`) compute their models (`AtF.lean`,
`Eps.lean`, `SideI.lean`, `Res.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.IrF
public import Mathri.Special.BetaincInv.F32.RunS
public import Mathri.Special.BetaincInv.F32.Res

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

/-- The functions of the parameters with the inputs of the branches not taken made harmless. -/
private theorem nF_alt (c : Bool) (Z : Binary64) :
    (if c then hF (if c then cN 1 / Z else cN 0) else rgF (if c then cN 0 else Z) * Z) = nF c Z := by
  cases c
  · simp only [nF, Bool.false_eq_true, ite_false]
  · simp only [nF, ite_true]

private theorem fr_eval (g cA cB cR : Bool) (A B X Y D R V L : Binary64) :
    (if expF g cA cB cR A B R X Y D < c64 w124 then c64 wInf else
      (lg0F (V / (ExecFloat.Binary.sqrt ((if cA then A * c64 wI2pi else cN 1) * (if cB then B * c64 wI2pi else cN 1) *
          (if cR then cN 1 / R * c64 w2pi else cN 1)) *
        ((if cA then hF (if cA then cN 1 / A else cN 0) else rgF (if cA then cN 0 else A) * A) *
          (if cB then hF (if cB then cN 1 / B else cN 0) else rgF (if cB then cN 0 else B) * B) /
          (if cR then hF (if cR then cN 1 / R else cN 0) else rgF (if cR then cN 0 else R) * R)) * L)) - expF g cA cB cR A B R X Y D) * L) =
      if expF g cA cB cR A B R X Y D < c64 w124 then c64 wInf else farRF g cA cB cR A B R X Y D L V * L := by
  rw [nF_alt, nF_alt, nF_alt]; rfl

theorem far_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B X Y D R V : Exp Γ .f64) (ρ : Env Γ) :
    (farC n f A B X Y D R V).evalP pool ρ =
      (frU (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (D.evalP pool ρ) (R.evalP pool ρ) (V.evalP pool ρ)
          (loF f (A.evalP pool ρ) (B.evalP pool ρ) (R.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (-(D.evalP pool ρ))),
        cN 1 / loF f (A.evalP pool ρ) (B.evalP pool ρ) (R.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (-(D.evalP pool ρ)), ()) := by
  change (farB n f).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize X.evalP pool ρ = x
  generalize Y.evalP pool ρ = y
  generalize D.evalP pool ρ = d
  generalize R.evalP pool ρ = r
  generalize V.evalP pool ρ = v
  simp only [farB, Exp.evalP, lg_eval, lg0_eval, h_eval, rg_eval, lo_eval, ge8_eval, crI_eval, gflI_eval, Env.get, decide_eq_true_eq]
  exact congrArg (·, _, ()) (fr_eval (gA a d) (ge8 a) (ge8 b) (crF a b r) a b x y d r v (loF f a b r x y (-d)))

theorem un_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B D S V : Exp Γ .f64) (ρ : Env Γ) :
    (unC n f A B D S V).evalP pool ρ =
      (uuF f (A.evalP pool ρ) (B.evalP pool ρ) (D.evalP pool ρ) (S.evalP pool ρ) (V.evalP pool ρ),
        ungF f (A.evalP pool ρ) (B.evalP pool ρ) (D.evalP pool ρ) (S.evalP pool ρ), ()) := by
  change (unB n f).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize D.evalP pool ρ = d
  generalize S.evalP pool ρ = s
  generalize V.evalP pool ρ = v
  simp only [unB, Exp.evalP, e_eval, s_eval, ec_eval, h_eval, lg0_eval, ge0_eval, Env.get, decide_eq_true_eq]
  rw [uuF]
  by_cases h : c64 w110 < miE a b d
  · rw [ite_eq_left h]; exact congrArg (·, _, ()) (ite_eq_left h)
  · rw [ite_eq_right h, unirF, ite_eq_right h]; exact congrArg (·, _, ()) (ite_eq_right h)

theorem side_eval (n : Nms) {Γ : List Ty} (A B X Y R D : Exp Γ .f64) (ρ : Env Γ) :
    (sideC n A B X Y R D).evalP pool ρ = sideIF (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (R.evalP pool ρ)
      (D.evalP pool ρ) := by
  change sideB.evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) = _
  simp only [sideB, Exp.evalP, Env.get, decide_eq_true_eq]
  simp only [sideIF, tIF]
  rfl

end Mathri.Special.BetaincInv.F32
