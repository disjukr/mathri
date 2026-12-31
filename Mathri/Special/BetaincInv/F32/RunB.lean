/-
The slow path, a bisection (`IrC.lean`), computes its model (`Cold.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.RunR
public import Mathri.Special.BetaincInv.F32.Cold

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32

/-- The point of the bisection. -/
theorem hv_eval {Γ : List Ty} (m : Exp Γ .u32) (ρ : Env Γ) : (hvI m).evalP pool ρ = hvF (m.evalP pool ρ) := rfl

/-- The comparison of the bisection. -/
def bsc (f : Bool) (a b v w : Binary64) (c : BitVec 32) : Bool := decide (resC f a b v w (hvF c) < cN 0)

theorem bs1_eval (n : Nms) (f : Bool) (a b v w : Binary64) (m k : BitVec 32) :
    (bs1I n f).evalP pool (.cons k (.cons m (.cons w (.cons v (.cons b (.cons a .nil)))))) = bs1 (bsc f a b v w) m k := by
  simp only [bs1I, Exp.evalP, res_eval, hv_eval, Env.get]; rfl

theorem bs_eval (n : Nms) (f : Bool) (a b v w : Binary64) : ∀ (j : ℕ) (m k : BitVec 32),
    (bsI n f j).evalP pool (.cons k (.cons m (.cons w (.cons v (.cons b (.cons a .nil)))))) = bsF (bsc f a b v w) j m k
  | 0, m, k => bs1_eval n f a b v w m k
  | j + 1, m, k => by
    rw [bsF, ← bs_eval n f a b v w j m k, ← bs_eval n f a b v w j _ (k >>> 2 ^ j)]; rfl

theorem st_eval (nm : String) (e : Exp [.u32, .u32, .f64, .f64, .f64, .f64] .u32) {Γ : List Ty} (A B V W : Exp Γ .f64) (N K : Exp Γ .u32)
    (ρ : Env Γ) : (stC nm e A B V W N K).evalP pool ρ = e.evalP pool (.cons (K.evalP pool ρ) (.cons (N.evalP pool ρ)
      (.cons (W.evalP pool ρ) (.cons (V.evalP pool ρ) (.cons (B.evalP pool ρ) (.cons (A.evalP pool ρ) .nil)))))) := rfl

theorem call4_eval (nm : String) (h : Inline) (ps : List String) {t : Ty} (e : Exp [.f64, .f64, .f64, .f64] t) {Γ : List Ty}
    (A B C D : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64, .f64]) (params := ps) nm h e (.tcons A (.tcons B (.tcons C (.tcons D .tnil))))).evalP pool ρ =
      e.evalP pool (.cons (D.evalP pool ρ) (.cons (C.evalP pool ρ) (.cons (B.evalP pool ρ) (.cons (A.evalP pool ρ) .nil)))) := rfl

/-- `coldF` from the side on. -/
private def coldM (f s : Bool) (A B P Q : Binary64) : Binary32 :=
  if s then rndF (cN 1 - extF (wf ((bsF (bsc f B A Q P) 5 1#32 0x80000000#32 + 1#32) >>> 1)))
  else wf ((bsF (bsc f A B P Q) 5 1#32 0x80000000#32 + 1#32) >>> 1)

private theorem coldF_eq (f : Bool) (A B P Q : Binary64) :
    coldF f A B P Q = coldM f (if resC f A B P Q (c64 wHalf) < cN 0 then false else true) A B P Q := by
  unfold coldF coldM
  by_cases h : resC f A B P Q (c64 wHalf) < cN 0
  · simp only [h, ite_true, Bool.false_eq_true, ite_false]; rfl
  · simp only [h, ite_true, ite_false]; rfl

theorem let_eval {Γ : List Ty} {s t : Ty} (nm : String) (x : Exp Γ s) (e : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm x e).evalP pool ρ = e.evalP pool (.cons (x.evalP pool ρ) ρ) := rfl

theorem note_eval {Γ : List Ty} {t : Ty} (r : Note) (e : Exp Γ t) (ρ : Env Γ) : (Exp.note r e).evalP pool ρ = e.evalP pool ρ := rfl

private theorem coldB_eval (n : Nms) (f : Bool) (a b p q : Binary64) :
    (coldB n f).evalP pool (.cons q (.cons p (.cons b (.cons a .nil)))) = coldF f a b p q := by
  have hb := fun a b v w => bs_eval n f a b v w 5
  rw [coldF_eq, coldB, note_eval, let_eval]
  have hs : (Exp.ite (.lt64 (resC' n f (v# 3) (v# 2) (v# 1) (v# 0) (.f64 wHalf)) (.f64 (wN 0))) (.bconst false) (.bconst true)).evalP pool
      (.cons q (.cons p (.cons b (.cons a .nil)))) = if resC f a b p q (c64 wHalf) < cN 0 then false else true := by
    simp only [Exp.evalP, res_eval, Env.get, decide_eq_true_eq]; rfl
  rw [hs]
  generalize (if resC f a b p q (c64 wHalf) < cN 0 then false else true) = s
  generalize bsI n f 5 = e at hb ⊢
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, st_eval, hb]
  cases s
  · change (Exp.let_ _ _ _).evalP pool (Env.cons (t := .u32) (bsF (bsc f a b p q) 5 1#32 0x80000000#32) _) = _
    unfold coldM
    generalize bsF (bsc f a b p q) 5 1#32 0x80000000#32 = m
    simp only [Exp.evalP, Env.get, Bool.false_eq_true, ite_false]
  · change (Exp.let_ _ _ _).evalP pool (Env.cons (t := .u32) (bsF (bsc f b a q p) 5 1#32 0x80000000#32) _) = _
    unfold coldM
    generalize bsF (bsc f b a q p) 5 1#32 0x80000000#32 = m
    simp only [Exp.evalP, Env.get, ite_true]
    rfl

theorem cold_eval (n : Nms) (f : Bool) {Γ : List Ty} (A B P Q : Exp Γ .f64) (ρ : Env Γ) :
    (coldC n f A B P Q).evalP pool ρ = coldF f (A.evalP pool ρ) (B.evalP pool ρ) (P.evalP pool ρ) (Q.evalP pool ρ) := by
  rw [coldC, call4_eval, coldB_eval]

end Mathri.Special.BetaincInv.F32
