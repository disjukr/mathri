/-
The value of `expoE`: `expo_eval`, the `expoV` of `Mathri.Special.BesselN.F64.ExpVal`.
-/
module

public import Mathri.Special.BesselN.F64.ExpVal
public import Mathri.Special.BesselN.F64.ExpFn
import Mathri.Special.BesselN.F64.ExpKer
import Mathri.Special.BesselJ.F64.IRKit
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64 Mathri.Special.F64 Mathri.Special.BesselN.F64.ExpFit
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

attribute [local irreducible] kerP kerE1

private theorem ucall {Γ ps : List Ty} {k : ℕ} {t : Ty} {n : String} {h : Inline} {body : Exp (ps.reverseAux []) (.tup (f64s k))} {args : Exp Γ (.tup ps)} {p nm : List String}
    {B : Exp ((f64s k).reverseAux Γ) t} {ρ : Env Γ} {l : List Binary64} (H : body.evalP rw32 (Env.nil.pushT (args.evalP rw32 ρ)) = tupD k l) :
    (Exp.unpack (ts := f64s k) (.call n h body args p) B nm).evalP rw32 ρ = B.evalP rw32 (Env.pushT (tupD k l) ρ) := by
  show B.evalP rw32 (Env.pushT (body.evalP rw32 (Env.nil.pushT (args.evalP rw32 ρ))) ρ) = _
  rw [H]

private theorem lv {Γ : List Ty} {nm : String} {t r : Ty} {v : t.denote} (e : Exp Γ t) (B : Exp (t :: Γ) r) (ρ : Env Γ) (h : e.evalP rw32 ρ = v) :
    (Exp.let_ nm e B).evalP rw32 ρ = B.evalP rw32 (.cons v ρ) := by rw [let_ev, h]

private theorem sc_ev {Γ : List Ty} (a k : Binary64) (ρ : Env Γ) :
    (scE (Γ := Γ)).evalP rw32 (.cons a (.cons k ρ)) = sc2V (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) + 128000#64) >>> 6) &&& 0xfff#64) a := rfl

private theorem ix_ev (e : Binary64) : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kwV e))).setWidth 32 &&& 63#32).toNat = (kbV e).toNat % 64 := by
  unfold kbV
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem ln_ev {Γ : List Ty} (b : Bool) (W : Log2.L64Words) (h l : Binary64) (ρ : Env Γ) :
    (Exp.let_ "" (v# 1) (lnPairIR b W) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])).evalP rw32 (.cons l (.cons h ρ)) = tP (lnPair b W h) :=
  (let_ev _ _ _).trans (lnPairIR_eval b W rw32 _ _)

private theorem expB_ev (b y : Bool) (W : Log2.L64Words) (n x : Binary64) (hk : cellN (geoV b n (x1V x)).g (geoV b n (x1V x)).u < 6) :
    (expB b y W).evalP rw32 (.cons x (.cons n .nil)) = expoV b y W n x := by
  obtain ⟨G, hG⟩ : ∃ G, G = geoV b n (x1V x) := ⟨_, rfl⟩
  have g1 := expo_geo_ev b n x
  dsimp only at g1
  rw [← hG] at g1 hk
  obtain ⟨c, hc⟩ : ∃ c, c = ecV y (etV b n G.r G.X (lnPair b W G.X.1)) := ⟨_, rfl⟩
  have e1 := expo_eta_ev b y n G.r.1 G.r.2 G.u G.X.1 G.X.2 (lnPair b W G.X.1).1 (lnPair b W G.X.1).2
  dsimp only at e1
  rw [Prod.mk.eta, Prod.mk.eta, Prod.mk.eta, ← hc] at e1
  have E : expoV b y W n x = sc2V (((kbV c.1 + 128000#64) >>> 6) &&& 0xfff#64) ((suV b y G c).1 + (suV b y G c).2) := by rw [hc, hG]; rfl
  rw [E]
  have e2 : ∀ ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64], (Exp.let_ "" (v# 1) (lnPairIR b W) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])).evalP rw32
      (.cons (t := .f64) G.X.2 (.cons (t := .f64) G.X.1 ρ)) = tP (lnPair b W G.X.1) := ln_ev b W _ _
  unfold expB
  refine (note_ev _ _).trans ((ucall (k := 7) g1).trans ((note_ev _ _).trans ?_))
  refine (unp_ev (p := lnPair b W G.X.1) _ _ _ _ (e2 _)).trans ?_
  refine (ucall (k := 3) e1).trans ((note_ev _ _).trans ?_)
  refine (lv (t := .u32) (v := BitVec.ofNat 32 (cellN G.g G.u)) _ _ _ ((call_ev _ _ _ _ _ _).trans (expo_cell_ev G.g G.u))).trans ?_
  refine (lv (v := serV b y (cellN G.g G.u) G.g G.w) _ _ _ ?_).trans ?_
  · have s := expo_ser_ev b y hk G.g G.w
    cases y
    · rw [ite_eq_right Bool.false_ne_true] at s ⊢; exact (call_ev _ _ _ _ _ _).trans s
    · rw [ite_eq_left rfl] at s ⊢; exact (call_ev _ _ _ _ _ _).trans s
  refine (lv (v := (suV b y G c).1 + (suV b y G c).2) _ _ _ ?_).trans ?_
  · have h := ix_ev c.1
    have s := expo_sum_ev b (i := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kwV c.1))).setWidth 32 &&& 63#32) (by rw [h]; exact Nat.mod_lt _ (by norm_num)) (dlV b c.1 c.2) (amV y G.u)
      (serV b y (cellN G.g G.u) G.g G.w)
    rw [h] at s
    exact (call_ev _ _ _ _ _ _).trans s
  refine (lv (v := kwV c.1) _ _ _ rfl).trans ((lv (v := (suV b y G c).1 + (suV b y G c).2) _ _ _ rfl).trans ?_)
  exact sc_ev _ _ _

/-- **The value of `expoE`.** -/
theorem expo_eval (b y : Bool) (W : Log2.L64Words) {Γ : List Ty} {en ex : Exp Γ .f64} {ρ : Env Γ} {m x : Binary64} (hm : en.evalP rw32 ρ = m) (hx : ex.evalP rw32 ρ = x)
    (hk : cellN (geoV b m (x1V x)).g (geoV b m (x1V x)).u < 6) : (expoE b y W en ex).evalP rw32 ρ = expoV b y W m x := by
  subst hm hx
  unfold expoE
  exact (call_ev _ _ _ _ _ _).trans (expB_ev b y W _ _ hk)

end Mathri.Special.BesselN.F64
