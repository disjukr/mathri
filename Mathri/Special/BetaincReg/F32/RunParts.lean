/-
The functions called by the program of `Mathri.Special.BetaincReg.F32.Fn` compute their models, up to the uniform form (`mid_eval`).
-/
module

public import Mathri.Special.BetaincReg.F32.Fn
public import Mathri.Special.GammaInc.F32.Run

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data

theorem ma_eval (f : Bool) {Γ : List Ty} (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (maIR f x y z).evalP pool ρ = ma f (x.evalP pool ρ) (y.evalP pool ρ) (z.evalP pool ρ) := by cases f <;> rfl

theorem ge8_eval {Γ : List Ty} (Z : Exp Γ .f64) (ρ : Env Γ) : (ge8I Z).evalP pool ρ = ge8 (Z.evalP pool ρ) := by
  simp only [ge8I, Exp.evalP]; rfl
theorem ge0_eval {Γ : List Ty} (Z : Exp Γ .f64) (ρ : Env Γ) : (ge0I Z).evalP pool ρ = ge0 (Z.evalP pool ρ) := by
  simp only [ge0I, Exp.evalP]; rfl
theorem crI_eval {Γ : List Ty} (A B R : Exp Γ .f64) (ρ : Env Γ) :
    (crI A B R).evalP pool ρ = crF (A.evalP pool ρ) (B.evalP pool ρ) (R.evalP pool ρ) := by
  simp only [crI, Exp.evalP, decide_eq_true_eq]; rfl
theorem gflI_eval {Γ : List Ty} (Q : Exp Γ .f64) (c : Exp Γ .bool) (ρ : Env Γ) :
    (gflI Q c).evalP pool ρ = gfl (Q.evalP pool ρ) (c.evalP pool ρ) := by
  simp only [gflI, Exp.evalP]; rfl
theorem endI_eval {Γ : List Ty} (s : Exp Γ .bool) (ρ : Env Γ) : (endI s).evalP pool ρ = end32 (s.evalP pool ρ) := rfl

theorem lam_eval (nm : String) (ps : List String) {Γ : List Ty} (A B X : Exp Γ .f64) (ρ : Env Γ) :
    (call3 nm ps lamBody A B X .hot).evalP pool ρ = lamF (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) := rfl

private theorem lg0Body_eval (h : Binary64) : lg0Body.evalP pool (.cons h .nil) = lg0F h := by
  simp only [lg0Body, Exp.evalP, est_eval, List.map_cons, List.map_nil, Env.get]; rfl

theorem lg0_eval (n : Names) {Γ : List Ty} (H : Exp Γ .f64) (ρ : Env Γ) : (lg0C n H).evalP pool ρ = lg0F (H.evalP pool ρ) := lg0Body_eval _

theorem lg_eval (n : Names) (nm : String) (ps : List String) {Γ : List Ty} (H L : Exp Γ .f64) (ρ : Env Γ) :
    (call2n nm ps (lgBody n) H L).evalP pool ρ = lgF (H.evalP pool ρ) (L.evalP pool ρ) := by
  change (lgBody n).evalP pool (.cons _ (.cons _ .nil)) = _
  simp only [lgBody, Exp.evalP, lg0_eval, Env.get]; rfl

theorem rg_eval (nm : String) {Γ : List Ty} (Z : Exp Γ .f64) (ρ : Env Γ) : (call1 nm rgBody Z).evalP pool ρ = rgF (Z.evalP pool ρ) := by
  change rgBody.evalP pool (.cons _ .nil) = _
  simp only [rgBody, Exp.evalP, estIR_eval, List.map_cons, List.map_nil, List.map_map, Env.get]; rfl

theorem h_eval (nm : String) {Γ : List Ty} (Z : Exp Γ .f64) (ρ : Env Γ) : (call1 nm hBody Z .hot).evalP pool ρ = hF (Z.evalP pool ρ) := by
  change hBody.evalP pool (.cons _ .nil) = _
  simp only [hBody, Exp.evalP, est_eval, List.map_cons, List.map_nil, Env.get]; rfl

theorem e_eval (nm : String) (ps : List String) {Γ : List Ty} (A D : Exp Γ .f64) (ρ : Env Γ) :
    (call2n nm ps eBody A D).evalP pool ρ = eSF (A.evalP pool ρ) (D.evalP pool ρ) := by
  change eBody.evalP pool (.cons _ (.cons _ .nil)) = _
  simp only [eBody, Exp.evalP, est_eval, List.map_cons, List.map_nil, Env.get]; rfl

theorem s_eval (nm : String) (ps : List String) (f : Bool) {Γ : List Ty} (C M W : Exp Γ .f64) (ρ : Env Γ) :
    (call3 nm ps (sBody f) C M W).evalP pool ρ = sF f (C.evalP pool ρ) (M.evalP pool ρ) (W.evalP pool ρ) := by
  change (sBody f).evalP pool (.cons _ (.cons _ (.cons _ .nil))) = _
  simp only [sBody, Exp.evalP, Pl.ir_eval, ma_eval, List.map_cons, List.map_nil, Env.get]; rfl

theorem loIR_eval (f : Bool) : ∀ (m n : ℕ) {Γ : List Ty} (A B R X Y L I P' P Q' Q : Var Γ .f64) (ρ : Env Γ),
    (loIR f m n A B R X Y L I P' P Q' Q).evalP pool ρ =
      loG f (ρ.get A) (ρ.get B) (ρ.get R) (ρ.get X) (ρ.get Y) (ρ.get L) m n (ρ.get I) (ρ.get P') (ρ.get P) (ρ.get Q') (ρ.get Q)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | m + 1, n, _, A, B, R, X, Y, L, I, P', P, Q', Q, ρ => by
    rw [loIR, loG]
    simp only [Exp.evalP, loIR_eval f m (n + 1), icIR, nbIR, alIR, beIR, ma_eval, Env.get]
    rfl

theorem lo_eval (n : Names) (f : Bool) {Γ : List Ty} (A B R X Y L : Exp Γ .f64) (ρ : Env Γ) :
    (loC n f A B R X Y L).evalP pool ρ =
      loF f (A.evalP pool ρ) (B.evalP pool ρ) (R.evalP pool ρ) (X.evalP pool ρ) (Y.evalP pool ρ) (L.evalP pool ρ) := by
  change (loBody f).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) = _
  simp only [loBody, Exp.evalP, loIR_eval, icIR, nbIR, alIR, beIR, ma_eval, Env.get]
  rfl

theorem gsIR_eval : ∀ (k : ℕ) {Γ : List Ty} (A B X N D : Var Γ .f64) (ρ : Env Γ),
    (gsIR k A B X N D).evalP pool ρ = gsG (ρ.get A) (ρ.get B) (ρ.get X) k (ρ.get N) (ρ.get D)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, _, A, B, X, N, D, ρ => by
    rw [gsIR, gsG]
    simp only [Exp.evalP, gsIR_eval k, Env.get]
    rfl

theorem gs_eval (nm : String) (ps : List String) {Γ : List Ty} (A B X : Exp Γ .f64) (ρ : Env Γ) :
    (call3 nm ps gsBody A B X).evalP pool ρ = gsF (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) := by
  change gsBody.evalP pool (.cons _ (.cons _ (.cons _ .nil))) = _
  simp only [gsBody, Exp.evalP, gsIR_eval, Env.get]; rfl

theorem sm_eval (n : Names) (K : Ker) (nm : String) (ps : List String) {Γ : List Ty} (A B X : Exp Γ .f64) (ρ : Env Γ) :
    (call3 nm ps (smBody n K) A B X).evalP pool ρ = smF K (A.evalP pool ρ) (B.evalP pool ρ) (X.evalP pool ρ) := by
  change (smBody n K).evalP pool (.cons _ (.cons _ (.cons _ .nil))) = _
  simp only [smBody, Exp.evalP, est_eval, lg0_eval, gs_eval, callD_evalP, List.map_cons, List.map_nil, Env.get]
  rfl

theorem mid_eval (n : Names) (f : Bool) (K : Ker) {Γ : List Ty} (A B D S : Exp Γ .f64) (ρ : Env Γ) :
    (midC n f K A B D S).evalP pool ρ = midF K f (A.evalP pool ρ) (B.evalP pool ρ) (D.evalP pool ρ) (S.evalP pool ρ) := by
  change (midIR n f K).evalP pool (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) = _
  generalize A.evalP pool ρ = a
  generalize B.evalP pool ρ = b
  generalize D.evalP pool ρ = d
  generalize S.evalP pool ρ = s0
  simp only [midIR, Exp.evalP, e_eval, s_eval, ge0_eval, endI_eval, callD_evalP, ec_eval, Env.get, decide_eq_true_eq]
  simp only [midF, outM, miE]
  by_cases h : c64 w110 < eSF a d + eSF b (-d)
  · have h' : ExecFloat.Binary.ofNatBits w110 < eSF a d + eSF b (-d) := h
    exact (ite_eq_left h').trans (ite_eq_left h).symm
  · have h' : ¬ ExecFloat.Binary.ofNatBits w110 < eSF a d + eSF b (-d) := h
    refine (ite_eq_right h').trans (Eq.trans ?_ (ite_eq_right h).symm)
    unfold miV miR
    cases ge0 d
    · simp only [Bool.false_eq_true, ite_false]; rfl
    · simp only [ite_true]; rfl

end Mathri.Special.BetaincReg.F32
