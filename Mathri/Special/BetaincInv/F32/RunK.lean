/-
The programs of the constant of the small form (`IrS.lean`) compute their models (`SFn.lean`, `AtS.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.IrS
public import Mathri.Special.BetaincReg.F32.RunParts
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

private theorem p7_run (a b : Binary64) : p7B.evalP pool (.cons b (.cons a .nil)) = ((p7F a b).1, (p7F a b).2, ()) := by
  simp only [p7B, Exp.evalP, Env.get]
  simp only [p7F]
  rfl

theorem p7_eval (n : Nms) {Γ : List Ty} (A B : Exp Γ .f64) (ρ : Env Γ) :
    (p7C n A B).evalP pool ρ = ((p7F (A.evalP pool ρ) (B.evalP pool ρ)).1, (p7F (A.evalP pool ρ) (B.evalP pool ρ)).2, ()) :=
  p7_run _ _

/-- `|x|` by the word. -/
theorem abs_eval {Γ : List Ty} (X : Exp Γ .f64) (ρ : Env Γ) : (absI X).evalP pool ρ = ExecFloat.Binary.abs (X.evalP pool ρ) := by
  have h := sp64_absW (X.evalP pool ρ)
  change ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (X.evalP pool ρ)) &&& 0x7fffffffffffffff#64).toNat = _
  rw [h, ← abs_eq_word]

private theorem lgt_eval {Γ : List Ty} (vs : List (Var Γ .f64)) (i : Var Γ .u32) (ρ : Env Γ) :
    (estIR vs ((List.range 12).map (lgtI i))).evalP pool ρ = estF (vs.map ρ.get) ((List.range 12).map fun k =>
      ExecFloat.Binary.ofNatBits (lgTab.getD ((ρ.get i + BitVec.ofNat 32 k : BitVec 32).toNat % lgTab.length) 0).toNat) := by
  rw [estIR_eval, List.map_map]; rfl

private theorem lga_eval (a : Binary64) :
    estF (sqs (cN 2 * a - if a < cN 1 then cN 1 else cN 3) 4) ((List.range 12).map fun k => ExecFloat.Binary.ofNatBits
      (lgTab.getD (((if a < cN 1 then 0#32 else 12#32) + BitVec.ofNat 32 k : BitVec 32).toNat % lgTab.length) 0).toNat) = lgaF a := by
  unfold lgaF
  by_cases h : a < cN 1
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; rfl

theorem mr_eval (n : Nms) {Γ : List Ty} (A C : Exp Γ .f64) (ρ : Env Γ) :
    (mrC n A C).evalP pool ρ = mrF (A.evalP pool ρ) (C.evalP pool ρ) := by
  change (mrB n).evalP pool (.cons _ (.cons _ .nil)) = _
  generalize A.evalP pool ρ = a
  generalize C.evalP pool ρ = c
  rw [mrF, ← lga_eval]
  simp only [mrB, Exp.evalP, lgt_eval, est_eval, lg0_eval, List.map_cons, List.map_nil, Env.get, decide_eq_true_eq]
  rfl

theorem k_eval (n : Nms) {Γ : List Ty} (A B V W : Exp Γ .f64) (ρ : Env Γ) :
    (kC n A B V W).evalP pool ρ = kF (A.evalP pool ρ) (B.evalP pool ρ) (V.evalP pool ρ) (W.evalP pool ρ) := by
  change (kB n).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize V.evalP pool ρ = v
  generalize W.evalP pool ρ = w
  simp only [kB, Exp.evalP, p7_eval, mr_eval, lg_eval, abs_eval, Env.pushT, Env.get, decide_eq_true_eq]
  simp only [kF, hKF, r6F, nnF, logF]
  rfl

end Mathri.Special.BetaincInv.F32
