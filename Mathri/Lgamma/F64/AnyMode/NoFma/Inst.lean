/-
`mathri_lgamma` without FMA in the caller's rounding mode, at the ends of its range, from
`Mathri.Lgamma.F64.AnyMode.NoFma`: the `_cr` entry of the directed modes (`altDir`,
`Mathri.AltDir64`), the pN entry (`altP0`, `Mathri.TryMode`) and `mathri_lgamma_in` (`tryIn`,
`Mathri.TryIn`), and on `|x| < 4` through the cells of `tgamma`. Elsewhere the program returns NaN and the present one runs.
-/
module

public import Mathri.Lgamma.F64.AnyMode.NoFma.Tiny
public import Mathri.Lgamma.F64.AnyMode.NoFma.Large
public import Mathri.Lgamma.F64.AnyMode.NoFma.Typ
public import Mathri.Lgamma.F64.P0.Gen
public import Mathri.Lgamma.Promise
public import Mathri.Promise.AltDir64
public import Mathri.Promise.Try
public import Mathri.Promise.TryIn
public import Mathri.F64.Directed
public import Mathri.F64.Interval
import Mathri.Tgamma.F64.CR.Bounds
import Mathri.Tgamma.F64.AnyMode.NoFma.Ker
import Mathri.Log.F64.AnyMode.CrKer
public import Mathri.Log.F64.AnyMode.NoFma.In
import Mathri.F64.ModeEnds
import Mathri.F64.ModeOut
import Mathri.F64.TwoProdM
import Mathri.F64.Ovf
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Ops
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Attribute
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma.Inst

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Lgamma Mathri.Lgamma.F64.AnyMode.NoFma
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
  FloatLib.Numerics
open Mathri.Tgamma (Reg)
open Mathri.Tgamma.F64.AnyMode.NoFma (f2sM kM EM domM)

/-! ## The programs -/

private theorem tinyIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ)
    (a : Exp Γ .f64) (x : Binary64) (h : a.evalM m pool ρ = x) :
    ((tinyIR a).evalM m pool ρ : Bool) = decide (Tiny x) := by
  simp only [tinyIR, Exp.evalM, h]
  unfold Tiny bx
  simp only [← BitVec.lt_def]
  rfl

private theorem largeIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ((largeIR (v# 0)).evalM m pool (.cons x .nil) : Bool) = decide (Large x) := by
  simp only [largeIR, Exp.evalM, Env.get]
  unfold Large bx
  simp only [← BitVec.lt_def]
  rfl

private theorem f2sIR_evalM {Γ : List Ty} (a b : Exp Γ .f64) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (f2sIR a b).evalM m pool ρ =
      ((f2sM m (a.evalM m pool ρ) (b.evalM m pool ρ)).1,
        (f2sM m (a.evalM m pool ρ) (b.evalM m pool ρ)).2, ()) := by
  simp only [f2sIR, f2sB, Exp.evalM, f2sM]
  rfl

private theorem body_gen {T : Ty}
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: KCtx) T) (m : Mode)
    (pool : Nat → Binary32) (x h l a b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Binary64)
    (w1 w2 w3 w4 : BitVec 64) :
    let env : Env KCtx := .cons l (.cons b1 (.cons h (.cons b2 (.cons b3 (.cons b4 (.cons b5
      (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons w1 (.cons w2 (.cons w3 (.cons w4
      (.cons a (.cons x .nil)))))))))))))))))
    ∃ ρ, (bodyIR e).evalM m pool env =
      e.evalM m pool (.cons (endOf m x h l).2 (.cons (endOf m x h l).1 ρ)) := by
  intro env
  have c : ((tinyIR (v# 17)).evalM m pool env : Bool) = decide (Tiny x) :=
    tinyIR_evalM m pool env (v# 17) x rfl
  unfold endOf pairOf
  by_cases t : Tiny x
  · have p : (pairIR.evalM m pool env) = (ExecFloat.Binary.sub zero64 h m,
        ExecFloat.Binary.sub zero64 l m, one64, ()) := by
      have q : pairIR.evalM m pool env =
          if ((tinyIR (v# 17)).evalM m pool env : Bool) then
            (ExecFloat.Binary.sub zero64 h m, ExecFloat.Binary.sub zero64 l m, one64, ())
          else pairIR.evalM m pool env := by
        unfold pairIR
        simp only [Exp.evalM]
        split_ifs <;> rfl
      rw [q, c, ite_eq_left (decide_eq_true t)]
    rw [ite_eq_left t]
    unfold bodyIR
    simp only [Exp.evalM, p, f2sIR_evalM]
    exact ⟨_, rfl⟩
  · have p : (pairIR.evalM m pool env) =
        (let s := mant x
         let p := ExecFloat.Binary.mul s h m
         let qr := f2sM m p (ExecFloat.Binary.sub zero64 s m)
         (qr.1, ExecFloat.Binary.add qr.2 (ExecFloat.Binary.add (dkPM m s h p)
           (ExecFloat.Binary.mul s l m) m) m, scale x, ())) := by
      unfold pairIR
      have d : ∀ (u v : Exp KCtx (.tup [.f64, .f64, .f64])),
          (Exp.ite (tinyIR (v# 17)) u v).evalM m pool env = v.evalM m pool env := by
        intro u v
        have q : (Exp.ite (tinyIR (v# 17)) u v).evalM m pool env =
            if ((tinyIR (v# 17)).evalM m pool env : Bool) then u.evalM m pool env
            else v.evalM m pool env := by
          simp only [Exp.evalM]
        rw [q, c, ite_eq_right (by rw [decide_eq_false t]; decide)]
      rw [d]
      simp only [Exp.evalM, Env.get, Env.pushT, dkPCall_evalM, f2sIR_evalM]
      rfl
    rw [ite_eq_right t]
    unfold bodyIR
    simp only [Exp.evalM, p, f2sIR_evalM]
    exact ⟨_, rfl⟩

private theorem body_evalM {T : Ty}
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: KCtx) T) (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) :
    ∃ ρ, (lfCoreNIR true P N (bodyIR e)).evalM m pool (.cons (absx x) (.cons x .nil)) =
      e.evalM m pool (.cons (endM m x).2 (.cons (endM m x).1 ρ)) := by
  rw [lnaCore_evalM]
  exact body_gen e m pool x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem kerIR_evalM {T : Ty}
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: KCtx) T)
    (typ no : Exp [.f64] T) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ((Tiny x ∨ Large x) ∧ ∃ ρ, (kerIR e typ no).evalM m pool (.cons x .nil) =
        e.evalM m pool (.cons (endM m x).2 (.cons (endM m x).1 ρ))) ∨
      (¬ Tiny x ∧ ¬ Large x ∧
        ((kerIR e typ no).evalM m pool (.cons x .nil) = typ.evalM m pool (.cons x .nil) ∨
          (kerIR e typ no).evalM m pool (.cons x .nil) = no.evalM m pool (.cons x .nil))) := by
  have c : ((Exp.ite (tinyIR (v# 0)) (.bconst true) (largeIR (v# 0))).evalM m pool
      (.cons x .nil) : Bool) = decide (Tiny x ∨ Large x) := by
    have e0 : (Exp.ite (tinyIR (v# 0)) (.bconst true) (largeIR (v# 0))).evalM m pool
        (.cons x .nil) = if ((tinyIR (v# 0)).evalM m pool (.cons x .nil) : Bool) then true
          else (largeIR (v# 0)).evalM m pool (.cons x .nil) := by
      simp only [Exp.evalM]
    rw [e0, tinyIR_evalM m pool (.cons x .nil) (v# 0) x rfl, largeIR_evalM]
    by_cases t : Tiny x <;> simp [t]
  have d : (kerIR e typ no).evalM m pool (.cons x .nil) =
      if ((Exp.ite (tinyIR (v# 0)) (.bconst true) (largeIR (v# 0))).evalM m pool
        (.cons x .nil) : Bool)
      then (lfCoreNIR true P N (bodyIR e)).evalM m pool (.cons (absx x) (.cons x .nil))
      else if ((smallIR (v# 0)).evalM m pool (.cons x .nil) : Bool)
      then typ.evalM m pool (.cons x .nil) else no.evalM m pool (.cons x .nil) := by
    unfold kerIR
    simp only [Exp.evalM]; rfl
  rw [d, c]
  by_cases h : Tiny x ∨ Large x
  · rw [ite_eq_left (decide_eq_true h)]
    exact .inl ⟨h, body_evalM e m pool x⟩
  · rw [ite_eq_right (by rw [decide_eq_false h]; decide)]
    refine .inr ⟨fun t => h (.inl t), fun l => h (.inr l), ?_⟩
    split_ifs
    · exact .inl rfl
    · exact .inr rfl

/-! ## The typical range -/

private theorem two_tests {p q : Prop} {_ : Decidable p} {_ : Decidable q}
    (g : (if decide p = true then (if decide q = true then false else true) else false) = true) :
    p ∧ ¬ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

private theorem gate_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    (a W h : Exp Γ .f64) (av Wv hv : Binary64) (ha : a.evalM m pool ρ = av)
    (hW : W.evalM m pool ρ = Wv) (hh : h.evalM m pool ρ = hv)
    (g : ((gateIR a W h).evalM m pool ρ : Bool) = true) :
    Wv < ExecFloat.Binary.mul (absx hv) gW m ∧ bx av ≠ 0x3ff0000000000000#64 := by
  subst ha hW hh
  simp only [gateIR, Exp.evalM] at g
  exact two_tests g

private theorem tail_evalM {T : Ty} (fin : (Γ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Γ) T)
    (no : (Γ : List Ty) → Exp Γ T) (m : Mode) (pool : Nat → Binary32) (v : T.denote)
    (hno : ∀ (Γ : List Ty) (ρ : Env Γ), (no Γ).evalM m pool ρ = v)
    (l v2 h b1 b2 b3 b4 b5 b6 b7 b8 b9 : Binary64) (w1 w2 w3 w4 : BitVec 64)
    (a E t s : Binary64) (ρ : Env (Mathri.Tgamma.F64.AnyMode.NoFma.ECtx.drop 3)) :
    let env : Env TCtx := .cons l (.cons v2 (.cons h (.cons b1 (.cons b2 (.cons b3 (.cons b4
      (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons w1 (.cons w2 (.cons w3 (.cons w4
      (.cons a (.cons E (.cons t (.cons s ρ)))))))))))))))))))
    let r := f2sM m h (ExecFloat.Binary.add l (ExecFloat.Binary.div t s m) m)
    let W := ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul v2 (d64 (lnaW P)) m)
      (ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m) m)
      (ExecFloat.Binary.mul E (d64 wSh) m) m
    (tailIR fin no).evalM m pool env = v ∨
      ((W < ExecFloat.Binary.mul (absx r.1) gW m ∧ bx a ≠ 0x3ff0000000000000#64) ∧
        ∃ (Γ : List Ty) (σ : Env Γ), (tailIR fin no).evalM m pool env =
          (fin Γ).evalM m pool (.cons W (.cons r.2 (.cons r.1 σ)))) := by
  intro env r W
  unfold tailIR
  simp only [Exp.evalM, f2sIR_evalM]
  split_ifs with g
  · exact .inr ⟨gate_evalM m pool _ _ _ _ a W r.1 rfl rfl rfl g, _, _, rfl⟩
  · exact .inl (hno _ _)

private theorem typ_evalM {T : Ty} (fin : (Γ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Γ) T)
    (no : (Γ : List Ty) → Exp Γ T) (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (v : T.denote) (hno : ∀ (Γ : List Ty) (ρ : Env Γ), (no Γ).evalM m pool ρ = v) :
    (typIR fin no).evalM m pool (.cons x .nil) = v ∨
      (domM m x ∧ tyGate m x ∧ ∃ (Γ : List Ty) (σ : Env Γ),
        (typIR fin no).evalM m pool (.cons x .nil) =
          (fin Γ).evalM m pool (.cons (tyW m x) (.cons (tyR m x).2 (.cons (tyR m x).1 σ)))) := by
  unfold typIR
  rcases Mathri.Tgamma.F64.AnyMode.NoFma.kerIR_evalM _ no m pool x v hno with h | ⟨d, ρ, h⟩
  · exact .inl h
  rw [h]
  have e : ∀ ρ : Env (Mathri.Tgamma.F64.AnyMode.NoFma.ECtx.drop 3),
      (Exp.let_ "a" (.ofBits64 (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)))
        (lfCoreNIR true P N (tailIR fin no))).evalM m pool
          (.cons (EM m x) (.cons (kM m x).2 (.cons (kM m x).1 ρ))) =
      (lfCoreNIR true P N (tailIR fin no)).evalM m pool
        (.cons (tyA m x) (.cons (EM m x) (.cons (kM m x).2 (.cons (kM m x).1 ρ)))) := by
    intro ρ
    simp only [Exp.evalM]
    rfl
  erw [e ρ, lnaCore_evalM]
  rcases tail_evalM fin no m pool v hno _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyA m x) (EM m x)
    (kM m x).2 (kM m x).1 ρ with h | ⟨g, Γ, σ, h⟩
  · exact .inl h
  · exact .inr ⟨d, g, Γ, σ, h⟩

/-! ## The other classes -/

def Over (x : Binary64) : Prop := bx x - 0x7f60000000000000#64 < 0x0090000000000000#64

def Neg (x : Binary64) : Prop := bx x - 0xc330000000000000#64 < 0x3cc0000000000000#64

instance (x : Binary64) : Decidable (Over x) := by unfold Over; infer_instance
instance (x : Binary64) : Decidable (Neg x) := by unfold Neg; infer_instance

def max64w : Binary64 := ExecFloat.Binary.ofNatBits 0x7fefffffffffffff

private theorem overIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ((overIR (v# 0)).evalM m pool (.cons x .nil) : Bool) = decide (Over x) := by
  simp only [overIR, Exp.evalM, Env.get]
  unfold Over bx
  simp only [← BitVec.lt_def]
  rfl

private theorem negIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ((negIR (v# 0)).evalM m pool (.cons x .nil) : Bool) = decide (Neg x) := by
  simp only [negIR, Exp.evalM, Env.get]
  unfold Neg bx
  simp only [← BitVec.lt_def]
  rfl

private theorem nanIR_evalM (m : Mode) (pool : Nat → Binary32) (Γ : List Ty) (ρ : Env Γ) :
    (nanIR (Γ := Γ)).evalM m pool ρ = altNaN64 := by
  simp only [nanIR, Exp.evalM]; rfl

private theorem nan2IR_evalM (m : Mode) (pool : Nat → Binary32) (Γ : List Ty) (ρ : Env Γ) :
    (nan2IR (Γ := Γ)).evalM m pool ρ = (altNaN64, altNaN64, ()) := by
  simp only [nan2IR, Exp.evalM, nanIR_evalM]

private theorem ovfIR_evalM (m : Mode) (pool : Nat → Binary32) (Γ : List Ty) (ρ : Env Γ) :
    (ovfIR (Γ := Γ)).evalM m pool ρ = ExecFloat.Binary.mul max64w max64w m := by
  simp only [ovfIR, Exp.evalM]; rfl

private theorem crNoIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    crNoIR.evalM m pool (.cons x .nil) =
      if Over x then ExecFloat.Binary.mul max64w max64w m else altNaN64 := by
  have e : crNoIR.evalM m pool (.cons x .nil) =
      if ((overIR (v# 0)).evalM m pool (.cons x .nil) : Bool)
      then (ovfIR (Γ := [.f64])).evalM m pool (.cons x .nil)
      else (nanIR (Γ := [.f64])).evalM m pool (.cons x .nil) := by
    simp only [crNoIR, Exp.evalM]
  rw [e, overIR_evalM, ovfIR_evalM, nanIR_evalM]
  simp only [decide_eq_true_eq]

private theorem crPoleIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    crPoleIR.evalM m pool (.cons x .nil) =
      if Neg x then pinf else if Over x then ExecFloat.Binary.mul max64w max64w m
      else altNaN64 := by
  have e : crPoleIR.evalM m pool (.cons x .nil) =
      if ((negIR (v# 0)).evalM m pool (.cons x .nil) : Bool) then pinf
      else crNoIR.evalM m pool (.cons x .nil) := by
    simp only [crPoleIR, poleIR, infIR, Exp.evalM]
    rfl
  rw [e, negIR_evalM, crNoIR_evalM]
  simp only [decide_eq_true_eq]

private theorem zivWIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (h l w : Binary64)
    (ρ : Env Γ) : zivWIR.evalM m pool (.cons w (.cons l (.cons h ρ))) = lcrTest m h l w := by
  simp only [zivWIR, lcrTest, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem fixWIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (h l w : Binary64)
    (ρ : Env Γ) : fixWIR.evalM m pool (.cons w (.cons l (.cons h ρ))) = fixDD m h l := by
  simp only [fixWIR, Exp.evalM, Env.get]
  rfl

private theorem ovf_big (m : Mode) :
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) <
      ExecFloat.Binary.mul max64w max64w m := by
  cases m <;> decide +kernel

private theorem pnNoIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    pnNoIR.evalM m pool (.cons x .nil) =
      if Neg x then pinf else if Over x then pinf else altNaN64 := by
  have e : pnNoIR.evalM m pool (.cons x .nil) =
      if ((negIR (v# 0)).evalM m pool (.cons x .nil) : Bool) then pinf
      else if ((overIR (v# 0)).evalM m pool (.cons x .nil) : Bool) then
        (if (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) <
            (ovfIR (Γ := [.f64])).evalM m pool (.cons x .nil) then pinf
          else (nanIR (Γ := [.f64])).evalM m pool (.cons x .nil))
      else (nanIR (Γ := [.f64])).evalM m pool (.cons x .nil) := by
    simp only [pnNoIR, poleIR, infIR, Exp.evalM]
    rfl
  rw [e, negIR_evalM, overIR_evalM, ovfIR_evalM, nanIR_evalM, ite_eq_left (ovf_big m)]
  by_cases n : Neg x <;> by_cases o : Over x <;>
    simp only [n, o, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

private theorem inNoIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    inNoIR.evalM m pool (.cons x .nil) =
      if Neg x then (pinf, pinf, ()) else if Over x then (max64w, pinf, ())
      else (altNaN64, altNaN64, ()) := by
  have e : inNoIR.evalM m pool (.cons x .nil) =
      if ((negIR (v# 0)).evalM m pool (.cons x .nil) : Bool) then (pinf, pinf, ())
      else if ((overIR (v# 0)).evalM m pool (.cons x .nil) : Bool) then (max64w, pinf, ())
      else (nan2IR (Γ := [.f64])).evalM m pool (.cons x .nil) := by
    simp only [inNoIR, infIR, Exp.evalM]; rfl
  rw [e, negIR_evalM, overIR_evalM, nan2IR_evalM]
  simp only [decide_eq_true_eq]

/-! ## What the programs return -/

theorem crFn_runM (m : Mode) (x : Binary64) :
    ((Tiny x ∨ Large x) ∧ crFn.runM m x =
        zivDDN m (ExecFloat.Binary.ofNatBits wE62) (endM m x).1 (endM m x).2) ∨
      (domM m x ∧ tyGate m x ∧ crFn.runM m x = lcrTest m (tyR m x).1 (tyR m x).2 (tyW m x)) ∨
      (Neg x ∧ crFn.runM m x = pinf) ∨
      (Over x ∧ crFn.runM m x = ExecFloat.Binary.mul max64w max64w m) ∨
      crFn.runM m x = altNaN64 := by
  have e : crFn.runM m x =
      (kerIR (zivDDNIR wE62) (typIR (fun _ => zivWIR) (fun _ => nanIR)) crPoleIR).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl
  rcases kerIR_evalM (zivDDNIR wE62) (typIR (fun _ => zivWIR) (fun _ => nanIR)) crPoleIR m
      (fun w => ExecFloat.Binary.ofNatBits w) x with ⟨c, ρ, h⟩ | ⟨-, -, h | h⟩
  · exact .inl ⟨c, by rw [e, h, zivDDNIR_evalM]⟩
  · rcases typ_evalM (fun _ => zivWIR) (fun _ => nanIR) m (fun w => ExecFloat.Binary.ofNatBits w)
        x altNaN64 (fun Γ ρ => nanIR_evalM m _ Γ ρ) with t | ⟨d, g, Γ, σ, t⟩
    · exact .inr (.inr (.inr (.inr (by rw [e, h, t]))))
    · exact .inr (.inl ⟨d, g, by rw [e, h, t, zivWIR_evalM]⟩)
  rw [e, h, crPoleIR_evalM]
  by_cases n : Neg x
  · exact .inr (.inr (.inl ⟨n, ite_eq_left n⟩))
  by_cases o : Over x
  · exact .inr (.inr (.inr (.inl ⟨o, by rw [ite_eq_right n, ite_eq_left o]⟩)))
  · exact .inr (.inr (.inr (.inr (by rw [ite_eq_right n, ite_eq_right o]))))

theorem pnFn_runM (m : Mode) (x : Binary64) :
    ((Tiny x ∨ Large x) ∧ pnFn.runM m x = fixDD m (endM m x).1 (endM m x).2) ∨
      (domM m x ∧ tyGate m x ∧ pnFn.runM m x = fixDD m (tyR m x).1 (tyR m x).2) ∨
      (Neg x ∧ pnFn.runM m x = pinf) ∨ (Over x ∧ pnFn.runM m x = pinf) ∨
      pnFn.runM m x = altNaN64 := by
  have e : pnFn.runM m x =
      (kerIR fixDDIR (typIR (fun _ => fixWIR) (fun _ => nanIR)) pnNoIR).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl
  rcases kerIR_evalM fixDDIR (typIR (fun _ => fixWIR) (fun _ => nanIR)) pnNoIR m
      (fun w => ExecFloat.Binary.ofNatBits w) x with ⟨c, ρ, h⟩ | ⟨-, -, h | h⟩
  · exact .inl ⟨c, by rw [e, h, fixDDIR_evalM]⟩
  · rcases typ_evalM (fun _ => fixWIR) (fun _ => nanIR) m (fun w => ExecFloat.Binary.ofNatBits w)
        x altNaN64 (fun Γ ρ => nanIR_evalM m _ Γ ρ) with t | ⟨d, g, Γ, σ, t⟩
    · exact .inr (.inr (.inr (.inr (by rw [e, h, t]))))
    · exact .inr (.inl ⟨d, g, by rw [e, h, t, fixWIR_evalM]⟩)
  rw [e, h, pnNoIR_evalM]
  by_cases n : Neg x
  · exact .inr (.inr (.inl ⟨n, ite_eq_left n⟩))
  by_cases o : Over x
  · exact .inr (.inr (.inr (.inl ⟨o, by rw [ite_eq_right n, ite_eq_left o]⟩)))
  · exact .inr (.inr (.inr (.inr (by rw [ite_eq_right n, ite_eq_right o]))))

theorem inFn_runM (m : Mode) (x : Binary64) :
    ((Tiny x ∨ Large x) ∧ inFn.runM m x = endsDD m (ExecFloat.Binary.ofNatBits wE62) (endM m x).1
        (endM m x).2 (altNaN64, altNaN64)) ∨
      (domM m x ∧ tyGate m x ∧
        inFn.runM m x = endsW m (tyW m x) (tyR m x).1 (tyR m x).2 (altNaN64, altNaN64)) ∨
      (Neg x ∧ inFn.runM m x = (pinf, pinf)) ∨ (Over x ∧ inFn.runM m x = (max64w, pinf)) ∨
      inFn.runM m x = (altNaN64, altNaN64) := by
  have e : inFn.runM m x =
      (((kerIR (endsDDIR wE62 nan2IR)
          (typIR (fun _ => Mathri.Log.endsWIR nan2IR) (fun _ => nan2IR)) inNoIR).evalM m
            (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        ((kerIR (endsDDIR wE62 nan2IR)
          (typIR (fun _ => Mathri.Log.endsWIR nan2IR) (fun _ => nan2IR)) inNoIR).evalM m
            (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := rfl
  rcases kerIR_evalM (endsDDIR wE62 nan2IR)
      (typIR (fun _ => Mathri.Log.endsWIR nan2IR) (fun _ => nan2IR)) inNoIR m
      (fun w => ExecFloat.Binary.ofNatBits w) x with ⟨c, ρ, h⟩ | ⟨-, -, h | h⟩
  · refine .inl ⟨c, ?_⟩
    rw [e, h, endsDDIR_evalM m wE62 nan2IR _ _ _ (altNaN64, altNaN64)
      (fun _ _ _ _ => nan2IR_evalM m _ _ _)]
  · rcases typ_evalM (fun _ => Mathri.Log.endsWIR nan2IR) (fun _ => nan2IR) m
        (fun w => ExecFloat.Binary.ofNatBits w) x (altNaN64, altNaN64, ())
        (fun Γ ρ => nan2IR_evalM m _ Γ ρ) with t | ⟨d, g, Γ, σ, t⟩
    · exact .inr (.inr (.inr (.inr (by rw [e, h, t]))))
    · refine .inr (.inl ⟨d, g, ?_⟩)
      rw [e, h, t, Mathri.Log.endsWIR_evalM m nan2IR _ _ _ _ (altNaN64, altNaN64)
        (fun _ _ _ => nan2IR_evalM m _ _ _)]
  rw [e, h, inNoIR_evalM]
  by_cases n : Neg x
  · exact .inr (.inr (.inl ⟨n, by rw [ite_eq_left n]⟩))
  by_cases o : Over x
  · exact .inr (.inr (.inr (.inl ⟨o, by rw [ite_eq_right n, ite_eq_left o]⟩)))
  · exact .inr (.inr (.inr (.inr (by rw [ite_eq_right n, ite_eq_right o]))))

/-! ## The classes of the other arms -/

private theorem over_val {x : Binary64} (h : Over x) :
    Fin64 x ∧ (2 : ℝ) ^ (1015 : ℤ) ≤ val x := by
  have hl := toNatBits_lt64 x
  have e0 : (bx x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [bx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  unfold Over at h
  rw [BitVec.lt_def, BitVec.toNat_sub, e0,
    show (0x7f60000000000000#64).toNat = 0x7f60000000000000 from rfl,
    show (0x0090000000000000#64).toNat = 0x0090000000000000 from rfl] at h
  set n := ExecFloat.Binary.toNatBits x with hn
  have fx : Fin64 x := fin_of_magword (by rw [← hn]; omega)
  have v := val_of_word x fx (by rw [← hn]; omega)
  rw [← hn, ite_eq_right (by omega), one_mul] at v
  refine ⟨fx, ?_⟩
  rw [v]
  have a : (2 : ℝ) ^ (52 : ℤ) ≤ ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℕ) : ℝ) by norm_num]
    exact_mod_cast Nat.le_add_right _ _
  have b : (2 : ℝ) ^ (963 : ℤ) ≤ (2 : ℝ) ^ (((n / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine le_trans (le_of_eq ?_) (mul_le_mul a b (two_zpow_pos _).le (Nat.cast_nonneg _))
  rw [← zpow_add₀ (by norm_num)]; norm_num

private theorem neg_val {x : Binary64} (h : Neg x) :
    Fin64 x ∧ val x ≤ -2 ^ (52 : ℤ) ∧ ∃ n : ℕ, 0 < n ∧ val x = -(n : ℝ) := by
  have hl := toNatBits_lt64 x
  have e0 : (bx x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [bx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  unfold Neg at h
  rw [BitVec.lt_def, BitVec.toNat_sub, e0,
    show (0xc330000000000000#64).toNat = 0xc330000000000000 from rfl,
    show (0x3cc0000000000000#64).toNat = 0x3cc0000000000000 from rfl] at h
  set n := ExecFloat.Binary.toNatBits x with hn
  have fx : Fin64 x := fin_of_magword (by rw [← hn]; omega)
  have v := val_of_word x fx (by rw [← hn]; omega)
  rw [← hn, ite_eq_left (by omega)] at v
  have a : (2 : ℝ) ^ (52 : ℤ) ≤ ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℕ) : ℝ) by norm_num]
    exact_mod_cast Nat.le_add_right _ _
  have b : (1 : ℝ) ≤ (2 : ℝ) ^ (((n / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) :=
    one_le_zpow₀ (by norm_num) (by omega)
  have le : val x ≤ -2 ^ (52 : ℤ) := by
    rw [v, neg_one_mul, neg_mul, neg_le_neg_iff]
    exact a.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) b)
  have a52 : (2 : ℝ) ^ (52 : ℤ) ≤ |val x| := by
    have := neg_le_abs (val x)
    linarith only [le, this]
  obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) 52 a52
  rw [sub_self, zpow_zero, mul_one] at hk
  have k0 : k < 0 := by
    have p := two_zpow_pos (52 : ℤ)
    have : (k : ℝ) < 0 := by rw [← hk]; linarith only [le, p]
    exact_mod_cast this
  refine ⟨fx, le, (-k).toNat, by omega, ?_⟩
  have c : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
  have d : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by exact_mod_cast c
  rw [hk, d, neg_neg]

private theorem over_spec {x : Binary64} (h : Over x) :
    Fin64 x ∧ Reg (val x) ∧ (2 : ℝ) ^ 1024 ≤ lgam (val x) := by
  obtain ⟨fx, v⟩ := over_val h
  have v0 : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) v
  refine ⟨fx, fun n hn => ?_, ?_⟩
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this, v0, hn]
  have top : Mathri.TMD.lgammaTop < val x := by
    refine lt_of_lt_of_le ?_ v
    unfold Mathri.TMD.lgammaTop
    rw [show (2 : ℝ) ^ (1015 : ℤ) = 2 ^ 53 * 2 ^ 962 by
      rw [← pow_add, ← zpow_natCast]; norm_num]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have o := Mathri.Tgamma.lgamma_overflow (onGrid_val fx) top
  unfold lgam
  rwa [abs_of_pos (Real.Gamma_pos_of_pos v0)]

/-! ## The overflow -/

private theorem rz_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Model.roundAt fmt z .down ≤ Model.roundAt fmt z .towardZero := by
  have h1 := (round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz
  rw [show Model.roundAt fmt z .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound z from rfl]
  exact h1.2.2 _ (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1

private theorem max_words :
    ExecFloat.Binary.mul max64w max64w .down = max64w ∧
      ExecFloat.Binary.mul max64w max64w .towardZero = max64w ∧
      ExecFloat.Binary.mul max64w max64w .up = pinf := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem max_val : Fin64 max64w ∧ val max64w = max64 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x7fefffffffffffff) (q := 9007199254740991 * 2 ^ 971)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  unfold max64w
  rw [v, max64_def]
  push_cast
  rw [show (1024 : ℕ) = 53 + 971 from rfl, pow_add]
  ring

private theorem max_lt : max64 < (2 : ℝ) ^ 1024 := by
  rw [max64_def]; exact sub_lt_self _ (by positivity)

private theorem max_pos : (0 : ℝ) < max64 := by
  rw [max64_def, show (1024 : ℕ) = 53 + 971 from rfl, pow_add, sub_pos]
  exact lt_mul_of_one_lt_left (by positivity) (by norm_num)

private theorem over_round {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {G : ℝ}
    (hG : (2 : ℝ) ^ 1024 ≤ G) : IsRound m G (ExecFloat.Binary.mul max64w max64w m) := by
  have gr : OnGrid ((2 : ℝ) ^ 1024) :=
    ⟨1, 1024, by
      rw [Int.cast_one, one_mul, show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast],
      by norm_num, by norm_num⟩
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have d : (2 : ℝ) ^ 1024 ≤ Model.roundAt fmt G .down :=
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) G).2.2 _ ((onGrid_iff _).2 gr) hG
  have big : (2 : ℝ) ^ 1024 ≤ Model.roundAt fmt G m := by
    rcases hm with rfl | rfl | rfl
    · exact d
    · exact hG.trans (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) G).2.1
    · exact d.trans (rz_nonneg G0.le)
  have mx : maxR < (2 : ℝ) ^ 1024 := by
    unfold maxR
    rw [posMax_eq, show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ (971 : ℤ) by
      rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_add]]
    exact mul_lt_mul_of_pos_right (by norm_num) (two_zpow_pos _)
  have pos : 0 < Model.roundAt fmt G m := lt_of_lt_of_le (by positivity) big
  have nle : ¬ |Model.roundAt fmt G m| ≤ maxR := by
    rw [abs_of_pos pos, not_le]; exact lt_of_lt_of_le mx big
  unfold IsRound
  rw [ite_eq_right nle, ite_eq_left pos]
  have mv : Fin64 max64w ∧ val max64w = maxR := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x7fefffffffffffff) (q := 9007199254740991 * 2 ^ 971)
      (by decide +kernel)
    refine ⟨f, ?_⟩
    unfold max64w maxR
    rw [v, posMax_eq, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
    push_cast; rfl
  obtain ⟨w1, w2, w3⟩ := max_words
  rcases hm with rfl | rfl | rfl
  · rw [ite_eq_left (Or.inl rfl), w1]; exact mv
  · rw [ite_eq_right (by decide)]; exact w3
  · rw [ite_eq_left (Or.inr rfl), w2]; exact mv

private theorem over_encl {G : ℝ} (hG : (2 : ℝ) ^ 1024 ≤ G) : EnclX max64w pinf G := by
  obtain ⟨fm, vm⟩ := max_val
  have lt := max_lt
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have le : ∀ z : Binary64, Fin64 z → val z ≤ max64 := fun z fz => by
    have a := abs_val_le_max fz
    rw [posMax_eq] at a
    have e : max64 = 9007199254740991 * 2 ^ (971 : ℤ) := by
      rw [max64_def, show (1024 : ℕ) = 53 + 971 from rfl, pow_add,
        show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
      ring
    rw [e]; exact (le_abs_self _).trans a
  refine ⟨⟨.inr ⟨fm, by rw [vm]; exact (lt.trans_le hG).le⟩, .inl rfl, fun z fz a1 _ => ?_⟩,
    fun _ z fz c => ?_, fun _ _ c => ?_, fun c => absurd c (not_lt.2 G0.le)⟩
  · rcases a1 with c | ⟨-, c⟩
    · exact ninf_not_fin (c ▸ fm)
    rw [vm] at c
    exact absurd (le z fz) (not_le.2 c)
  · exact absurd (le z fz) (not_le.2 (c ▸ lt.trans_le hG))
  · rw [vm] at c; exact absurd c max_pos.ne'

/-! ## What the arguments that `alt` decides keep -/

/-- Not one of the points of `LgammaEnds64`: finite, not `0`, `1` or `2`. -/
def Good (x : Binary64) : Prop := Fin64 x ∧ val x ≠ 0 ∧ val x ≠ 1 ∧ val x ≠ 2

private theorem good_ker {x : Binary64} (h : Tiny x ∨ Large x) : Good x ∧ Reg (val x) := by
  rcases h with t | l
  · obtain ⟨fx, lo, hi⟩ := tiny_val t
    have a0 : 0 < |val x| := lt_of_lt_of_le (two_zpow_pos _) lo
    have s : |val x| < 1 := lt_of_le_of_lt hi (by norm_num)
    have v0 : val x ≠ 0 := abs_pos.1 a0
    refine ⟨⟨fx, v0, fun c => by rw [c] at s; norm_num at s,
      fun c => by rw [c] at s; norm_num at s⟩, fun n hn => ?_⟩
    rcases Nat.eq_zero_or_pos n with c | c
    · exact v0 (by rw [hn, c]; simp)
    · have c1 : (1 : ℝ) ≤ n := by exact_mod_cast c
      have c2 : |val x| = n := by rw [hn, abs_neg, Nat.abs_cast]
      linarith only [c1, c2, s]
  · have v := (large_val l).2.1
    have fx := (large_val l).1
    have b : (2 : ℝ) < 2 ^ (70 : ℤ) := by norm_num
    have v2 : (2 : ℝ) < val x := lt_of_lt_of_le b v
    refine ⟨⟨fx, by intro c; linarith only [c, v2], by intro c; linarith only [c, v2],
      by intro c; linarith only [c, v2]⟩, fun n hn => ?_⟩
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this, v2, hn]

private theorem good_over {x : Binary64} (h : Over x) : Good x := by
  obtain ⟨fx, v⟩ := over_val h
  have b : (2 : ℝ) < 2 ^ (1015 : ℤ) :=
    lt_of_lt_of_le (show (2 : ℝ) < 2 ^ (2 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have v2 : (2 : ℝ) < val x := lt_of_lt_of_le b v
  exact ⟨fx, by intro c; linarith only [c, v2], by intro c; linarith only [c, v2],
    by intro c; linarith only [c, v2]⟩

private theorem good_neg {x : Binary64} (h : Neg x) : Good x := by
  obtain ⟨fx, v, -⟩ := neg_val h
  have p := two_zpow_pos (52 : ℤ)
  exact ⟨fx, by intro c; linarith only [c, v, p], by intro c; linarith only [c, v, p],
    by intro c; linarith only [c, v, p]⟩

private theorem good_typ {m : Mode} {x : Binary64} (T : TypOK m x) : Good x :=
  ⟨T.fx, fun c => T.reg 0 (by rw [c, Nat.cast_zero, neg_zero]), T.x1, T.x2⟩

/-- The words of `0`, `-0`, `1`, `2` and the infinities are not `Good`. -/
private theorem not_good (w : ℕ) (hw : w = 0 ∨ w = 0x8000000000000000 ∨
    w = 0x3ff0000000000000 ∨ w = 0x4000000000000000 ∨ w = 0x7ff0000000000000 ∨
    w = 0xfff0000000000000) : ¬ Good (ExecFloat.Binary.ofNatBits w) := by
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  have dv : ∀ (w : ℕ) (q : ℚ), decodes w q = true →
      val (ExecFloat.Binary.ofNatBits w) = (q : ℝ) := fun w q h => (of_decodes h).2
  rintro ⟨f, v0, v1, v2⟩
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact v0 (by rw [dv 0 0 (by decide +kernel)]; norm_num)
  · exact v0 (by rw [dv 0x8000000000000000 0 (by decide +kernel)]; norm_num)
  · exact v1 (by rw [dv 0x3ff0000000000000 1 (by decide +kernel)]; norm_num)
  · exact v2 (by rw [dv 0x4000000000000000 2 (by decide +kernel)]; norm_num)
  · exact nf _ (by decide +kernel) f
  · exact nf _ (by decide +kernel) f

private theorem ends_congr {f g : Binary64 → Binary64} (hf : LgammaEnds64 f)
    (h : ∀ x, g x = f x ∨
      (Good x ∧ (∀ n : ℕ, 0 < n → val x = -(n : ℝ) → g x = pinf))) : LgammaEnds64 g := by
  obtain ⟨a, b, c, d, e, i, j, k⟩ := hf
  have same : ∀ w : ℕ, ¬ Good (ExecFloat.Binary.ofNatBits w) →
      g (ExecFloat.Binary.ofNatBits w) = f (ExecFloat.Binary.ofNatBits w) := fun w hw =>
    (h _).resolve_right fun c => hw c.1
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [(h x).resolve_right fun c => Mathri.F64.nan_not_fin hx c.1.1]; exact a x hx
  · rw [same _ (not_good _ (by simp))]; exact b
  · rw [same _ (not_good _ (by simp))]; exact c
  · rw [same _ (not_good _ (by simp))]; exact d
  · rw [same _ (not_good _ (by simp))]; exact e
  · rw [same _ (not_good _ (by simp))]; exact i
  · rw [same _ (not_good _ (by simp))]; exact j
  · rcases h x with e | ⟨-, e⟩
    · rw [e]; exact k x hx n hn hv
    · exact e n hn hv

/-! ## The entries -/

/-- The value of the promise where rounding `lgam` does not say it: `+∞` at the negative integers
from `-2^52` down. -/
def poleSpecial (x : Binary64) : Option Binary64 := if Neg x then some pinf else none

/-- **What `poleSpecial` gives is what the promise states**: `+∞` (`LgammaEnds64`, the negative
integers). -/
theorem poleSpecial_ok {x y : Binary64} (h : poleSpecial x = some y) :
    y = pinf ∧ Fin64 x ∧ ∃ n : ℕ, 0 < n ∧ val x = -(n : ℝ) := by
  unfold poleSpecial at h
  split_ifs at h with n
  obtain ⟨fx, -, k⟩ := neg_val n
  exact ⟨(Option.some.inj h).symm, fx, k⟩

theorem cr_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) :
    crFn.runM m x = altNaN64 ∨
      AltDirOK (poleSpecial x) m (lgam (val x)) (crFn.runM m x) := by
  have round : ∀ y, IsRound m (lgam (val x)) y → AltDirOK (poleSpecial x) m (lgam (val x)) y :=
    fun _ h => AltDirOK.of (.inl h)
  rcases crFn_runM m x with ⟨c, h⟩ | ⟨d, g, h⟩ | ⟨n, h⟩ | ⟨o, h⟩ | h
  · have K : KerOK m x := c.elim (ker_tiny m) (ker_large m)
    obtain ⟨e, B, -, H⟩ := K
    rw [h]
    exact (zivDDN_spec m H).imp_right (round _)
  · obtain ⟨M, E⟩ := (typ_spec m d g).dd
    rw [h]
    exact (lcrTest_spec m E.fh E.fl E.fe le_rfl E.e0 E.e1 E.hl E.hH E.hm E.hY1 E.hY2).imp_right
      (round _)
  · exact .inr (AltDirOK.of (.inr (by rw [h]; exact ite_eq_left n)))
  · rw [h]; exact .inr (round _ (over_round hm (over_spec o).2.2))
  · exact .inl h

/-- `mathri_lgamma_cr` without FMA in the directed modes, on finite `x`. -/
def altDir : AltDir64 where
  func := "lgamma"
  F := .mk lgam
  alt := crFn
  lo := 0x0000000000000000#64
  bound := 0x7ff0000000000000#64
  special := poleSpecial
  anyMode := fun m hm x _ _ _ => by rw [Erased.out_mk]; exact cr_spec m hm x
  theorem_ := "Mathri.Lgamma.F64.AnyMode.NoFma.Inst.cr_spec"

/-- A directed rounding is within an ulp. -/
private theorem directed_err (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (v : ℝ) :
    |Model.roundAt Mathri.F64.fmt v m - v| ≤ F64.ulp v := by
  refine (Model.abs_roundAt_sub_le_halfUlps_mul _ v m).trans (le_of_eq ?_)
  rcases hm with rfl | rfl | rfl <;>
    simp [Model.IEEERoundingMode.halfUlps, F64.ulp] <;> ring

theorem pn_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) :
    pnFn.runM m x = altNaN64 ∨
      (Good x ∧ (Reg (val x) → Close64 (pnFn.runM m x) (lgam (val x)) 0) ∧
        (∀ n : ℕ, 0 < n → val x = -(n : ℝ) → pnFn.runM m x = pinf)) := by
  rcases pnFn_runM m x with ⟨c, h⟩ | ⟨d, g, h⟩ | ⟨n, h⟩ | ⟨o, h⟩ | h
  · have K : KerOK m x := c.elim (ker_tiny m) (ker_large m)
    obtain ⟨e, B, hB, H⟩ := K
    obtain ⟨g, reg⟩ := good_ker c
    obtain ⟨f, b⟩ := H.faithful hB hm
    refine .inr ⟨g, fun _ => ?_, fun n _ hv => absurd hv (reg n)⟩
    rw [h]
    exact .inl ⟨f, by rw [zpow_zero, one_mul]; exact b⟩
  · have T := typ_spec m d g
    obtain ⟨M, E⟩ := T.dd
    obtain ⟨f, b⟩ := fixDD_faithful hm E.fh E.fl T.hh T.hh' T.hl T.hv T.hV
    refine .inr ⟨good_typ T, fun _ => ?_, fun n _ hv => absurd hv (T.reg n)⟩
    rw [h]
    exact .inl ⟨f, by rw [zpow_zero, one_mul]; exact b⟩
  · obtain ⟨-, -, k, -, hk⟩ := neg_val n
    exact .inr ⟨good_neg n, fun reg => absurd hk (reg k), fun _ _ _ => h⟩
  · obtain ⟨-, reg, hG⟩ := over_spec o
    refine .inr ⟨good_over o, fun _ => ?_, fun n _ hv => absurd hv (reg n)⟩
    rw [h]
    have G0 : 0 < lgam (val x) := lt_of_lt_of_le (by positivity) hG
    refine .inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 G0.le)]; rfl
    · rw [abs_of_pos G0, zpow_zero, one_mul]
      have u0 : 0 ≤ F64.ulp (lgam (val x)) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      have := max_lt
      linarith only [this, hG, u0]
  · exact .inl h

theorem try_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : LgammaSpec64 f.run p) (m : Mode)
    (hm : m.InC) : LgammaSpec64 (Kind.runTry .f64 f pnFn m) p := by
  have key : ∀ x, Kind.runTry .f64 f pnFn m x = f.run x ∨
      (Good x ∧ (Reg (val x) → Close64 (Kind.runTry .f64 f pnFn m x) (lgam (val x)) 0) ∧
        (∀ n : ℕ, 0 < n → val x = -(n : ℝ) → Kind.runTry .f64 f pnFn m x = pinf)) := by
    intro x
    have e : Kind.runTry .f64 f pnFn m x =
        if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (pnFn.runM m x) = false
        then pnFn.runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rcases pn_spec m (hm.resolve_left hn) x with c | c
    · rw [c] at hnan
      exact absurd hnan (by decide +kernel)
    · exact .inr c
  obtain ⟨h1, h2⟩ := hf
  refine ⟨fun x hx hr => ?_, ?_⟩
  · rcases key x with e | ⟨-, c, -⟩
    · rw [e]; exact h1 x hx hr
    exact (c hr).mono hp
  · exact ends_congr h2 fun x => (key x).imp_right fun c => ⟨c.1, c.2.2⟩

/-- A `pN` entry: the program, `c` where it returns NaN. -/
def alt (c : CertifiedLgamma) (hp : 0 ≤ c.p) (thm : String) : TryMode :=
  ⟨lgamma64, fun g _ => fun
      | .cr => LgammaSpec64CR g
      | .p n => LgammaSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofLgamma c, pnFn,
    fun m hm => try_spec hp c.sound m hm, thm⟩

/-- `mathri_lgamma_p0` without FMA in the directed modes. -/
def altP0 : TryMode := alt Lgamma.F64.P0.Gen.p0NoFma (by decide)
  "Mathri.Lgamma.F64.AnyMode.NoFma.Inst.altP0"

/-- `mathri_lgamma_p0` with FMA in the directed modes. -/
def altP0Fma : TryMode := alt Lgamma.F64.P0.Gen.p0 (by decide)
  "Mathri.Lgamma.F64.AnyMode.NoFma.Inst.altP0Fma"

theorem in_orElse (m : Mode) (f : Binary64 → Binary64 × Binary64) (hf : LgammaSpec64In f) :
    LgammaSpec64In (InKind.orElse .f64 (inFn.runM m) f) := by
  have nan : ExecFloat.Binary.isNaN altNaN64 = true := by decide +kernel
  have key : ∀ x, InKind.orElse .f64 (inFn.runM m) f x = f x ∨
      (Good x ∧ (Reg (val x) → EnclX (InKind.orElse .f64 (inFn.runM m) f x).1
        (InKind.orElse .f64 (inFn.runM m) f x).2 (lgam (val x))) ∧
        (∀ n : ℕ, 0 < n → val x = -(n : ℝ) →
          InKind.orElse .f64 (inFn.runM m) f x = (pinf, pinf))) := by
    intro x
    have e : InKind.orElse .f64 (inFn.runM m) f x =
        if ExecFloat.Binary.isNaN (inFn.runM m x).1 then f x else inFn.runM m x := rfl
    rw [e]
    split_ifs with h
    · exact .inl rfl
    rcases inFn_runM m x with ⟨c, r⟩ | ⟨d, g, r⟩ | ⟨n, r⟩ | ⟨o, r⟩ | r
    · have K : KerOK m x := c.elim (ker_tiny m) (ker_large m)
      obtain ⟨e, B, -, H⟩ := K
      obtain ⟨g, reg⟩ := good_ker c
      rw [r] at h ⊢
      unfold endsDD at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢ with hc
      · exact .inr ⟨g, fun _ => enclX_ends (endsDD_ok H hc), fun n _ hv => absurd hv (reg n)⟩
      · exact absurd nan h
    · have T := typ_spec m d g
      obtain ⟨M, E⟩ := T.dd
      rw [r] at h ⊢
      by_cases hc : endsOKDD m (tyW m x) (tyR m x).1 (tyR m x).2
      · exact .inr ⟨good_typ T, fun _ => endsW_enclX m E fun c => absurd hc c,
          fun n _ hv => absurd hv (T.reg n)⟩
      · unfold endsW at h
        rw [ite_eq_right hc] at h
        exact absurd nan h
    · obtain ⟨-, -, k, -, hk⟩ := neg_val n
      exact .inr ⟨good_neg n, fun reg => absurd hk (reg k), fun _ _ _ => r⟩
    · obtain ⟨-, reg, hG⟩ := over_spec o
      rw [r]
      exact .inr ⟨good_over o, fun _ => over_encl hG, fun n _ hv => absurd hv (reg n)⟩
    · rw [r] at h; exact absurd nan h
  obtain ⟨h1, h2⟩ := hf
  refine ⟨fun x hx hr => ?_,
    ends_congr h2.1 fun x => (key x).imp (congrArg Prod.fst) fun c =>
      ⟨c.1, fun n hn hv => congrArg Prod.fst (c.2.2 n hn hv)⟩,
    ends_congr h2.2 fun x => (key x).imp (congrArg Prod.snd) fun c =>
      ⟨c.1, fun n hn hv => congrArg Prod.snd (c.2.2 n hn hv)⟩⟩
  rcases key x with e | ⟨-, c, -⟩
  · rw [e]; exact h1 x hx hr
  · exact c hr

/-- `mathri_lgamma_in` without FMA tries `inFn` in the directed modes. -/
def tryIn : TryIn where
  F := lgammaIn
  onRun f := LgammaSpec64In f
  promise_iff f := by
    show LgammaSpec64In f.run ↔ LgammaSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  anyMode := in_orElse
  theorem_ := "Mathri.Lgamma.F64.AnyMode.NoFma.Inst.in_orElse"

end Mathri.Lgamma.F64.AnyMode.NoFma.Inst
