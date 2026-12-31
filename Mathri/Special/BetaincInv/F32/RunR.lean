/-
The program of the residual (`IrF.lean`) computes its model (`Res.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.RunF
public import Mathri.Special.BetaincInv.F32.IrC
public import Mathri.Special.BetaincInv.F32.Cold

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

theorem bwI_eval {Γ : List Ty} (p : Exp Γ .bool) (ρ : Env Γ) : (bwI p).evalP pool ρ = if p.evalP pool ρ then 1#32 else 0#32 := rfl

/-- The step and the slope, from `K` of the program. -/
theorem at_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B X Y D R V K : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.ite (.lt64 A (.f64 (wN 2))) (smC n f A B X Y K) (farC n f A B X Y D R V)).evalP pool ρ =
      (atU f (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (D.evalP pool ρ) (R.evalP pool ρ) (V.evalP pool ρ) (K.evalP pool ρ),
        atG f (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (D.evalP pool ρ) (R.evalP pool ρ), ()) := by
  simp only [Exp.evalP]
  rw [sm_eval, far_eval, atU, atG]
  by_cases h : A.evalP pool ρ < cN 2
  · rw [ite_eq_left h, ite_eq_left h]; exact ite_eq_left h
  · rw [ite_eq_right h, ite_eq_right h]; exact ite_eq_right h

private theorem runi_eval {a b d s : Binary64} (c1 c2 : Bool) (h1 : c1 = decide ((if a < b then a else b) < cN 8))
    (h2 : c2 = decide (s < c64 w3 * ExecFloat.Binary.abs d)) :
    decide ((((if c1 then 1#32 else 0#32) ^^^ 1#32) &&& ((if c2 then 1#32 else 0#32) ^^^ 1#32)) = 1#32) =
      if (if a < b then a else b) < cN 8 then false else if s < c64 w3 * ExecFloat.Binary.abs d then false else true := by
  by_cases h : (if a < b then a else b) < cN 8
  · rw [ite_eq_left h, h1, decide_eq_true h]; cases c2 <;> rfl
  · rw [ite_eq_right h, h1, decide_eq_false h]
    by_cases k : s < c64 w3 * ExecFloat.Binary.abs d
    · rw [ite_eq_left k, h2, decide_eq_true k]; rfl
    · rw [ite_eq_right k, h2, decide_eq_false k]; rfl

/-- One binding, its value a variable: the terms stay small. -/
theorem let_step {Γ : List Ty} {s t : Ty} {nm : String} {x : Exp Γ s} {e : Exp (s :: Γ) t} {ρ : Env Γ} {r : t.denote}
    (h : ∀ v, v = x.evalP pool ρ → e.evalP pool (.cons v ρ) = r) : (Exp.let_ nm x e).evalP pool ρ = r := h _ rfl
theorem note_step {Γ : List Ty} {t : Ty} {n : Note} {e : Exp Γ t} {ρ : Env Γ} {r : t.denote} (h : e.evalP pool ρ = r) :
    (Exp.note n e).evalP pool ρ = r := h

theorem res_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B V W X : Exp Γ .f64) (ρ : Env Γ) :
    (resC' n f A B V W X).evalP pool ρ =
      resC f (A.evalP pool ρ) (B.evalP pool ρ) (V.evalP pool ρ) (W.evalP pool ρ) (X.evalP pool ρ) := by
  change (resI n f).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize V.evalP pool ρ = v
  generalize W.evalP pool ρ = w
  generalize X.evalP pool ρ = x
  have hr := runi_eval (a := a) (b := b) (d := lamF a b x) (s := s0F a b x) _ _ rfl rfl
  rw [resC, runi, ← hr]
  rw [resI]
  refine note_step ?_
  iterate 4 (refine let_step fun _ h => ?_; simp only [Exp.evalP, lam_eval, Env.get] at h)
  subst_vars
  refine ite_congr ?_ (fun _ => ?_) (fun _ => ?_)
  · simp only [Exp.evalP, abs_eval, bwI_eval, Env.get]; rfl
  · simp only [Exp.evalP, un_eval, ge0_eval, Env.get]; rfl
  · iterate 9 (refine let_step fun _ h => ?_; simp only [Exp.evalP, side_eval, Env.get] at h)
    simp only [Exp.evalP, ↓at_eval, k_eval, Env.get]
    subst_vars
    rfl

end Mathri.Special.BetaincInv.F32
