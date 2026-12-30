/-
The value of `oscE`: `osc_eval`, the `oscV` of `Mathri.Special.BesselN.F64.OsVal`.
-/
module

public import Mathri.Special.BesselN.F64.OsVal
public import Mathri.Special.BesselN.F64.OscFn
import Mathri.Special.BesselN.F64.OsKer
import Mathri.Special.BesselN.F64.Red64Eq
import Mathri.Special.BesselN.F64.SmallEval
import Mathri.Special.BesselJ.F64.IRKit
import Mathri.F64.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ.F64 Mathri.Special.F64 Mathri.NoFma
open Mathri.IR.SL (word Ctx)
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

attribute [local irreducible] kerP kerE kerE1 phRIR nfPHR osK osF osP osQ osW osA osY oX oR oU oG oT oZ oQ oFx oNx

private theorem ucall {Γ ps : List Ty} {k : ℕ} {t : Ty} {n : String} {h : Inline} {body : Exp (ps.reverseAux []) (.tup (f64s k))} {args : Exp Γ (.tup ps)} {p nm : List String}
    {B : Exp ((f64s k).reverseAux Γ) t} {ρ : Env Γ} {l : List Binary64} (H : body.evalP rw32 (Env.nil.pushT (args.evalP rw32 ρ)) = tupD k l) :
    (Exp.unpack (ts := f64s k) (.call n h body args p) B nm).evalP rw32 ρ = B.evalP rw32 (Env.pushT (tupD k l) ρ) := by
  show B.evalP rw32 (Env.pushT (body.evalP rw32 (Env.nil.pushT (args.evalP rw32 ρ))) ρ) = _
  rw [H]

private theorem lv {Γ : List Ty} {nm : String} {t r : Ty} {v : t.denote} (e : Exp Γ t) (B : Exp (t :: Γ) r) (ρ : Env Γ) (h : e.evalP rw32 ρ = v) :
    (Exp.let_ nm e B).evalP rw32 ρ = B.evalP rw32 (.cons v ρ) := by rw [let_ev, h]

private theorem uph {Γ : List Ty} {t : Ty} {nm : List String} (a : Exp Γ (.tup [.u32, .f64, .f64])) (B : Exp (.f64 :: .f64 :: .u32 :: Γ) t) (ρ : Env Γ) {H : BitVec 32 × Binary64 × Binary64}
    (h : a.evalP rw32 ρ = (H.1, H.2.1, H.2.2, ())) :
    (Exp.unpack (ts := [.u32, .f64, .f64]) a B nm).evalP rw32 ρ = B.evalP rw32 (.cons H.2.2 (.cons H.2.1 (.cons (t := .u32) H.1 ρ))) := by
  show B.evalP rw32 (Env.pushT (a.evalP rw32 ρ) ρ) = _
  rw [h]; rfl

/-- The word of a positive double without its sign bit. -/
private theorem abs_bits {x : Binary64} (fx : Fin64 x) (h : 0 < val x) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 := by
  have k : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by have := word_pos fx h; omega
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem oscB_ev (b : Bool) (n x : Binary64) (off m : BitVec 32) (fX : Fin64 (oX b n x).1) (X0 : 1 / 2 ^ 26 ≤ val (oX b n x).1) :
    (oscB b).evalP rw32 (.cons (t := .u32) m (.cons (t := .u32) off (.cons x (.cons n .nil)))) =
      osY b (osA b (oR b n x) x) (osW b (osIx (oX b n x).2 (nfPHR (oX b n x).1) off m (OFar n x)) (osF b (oX b n x).2 (nfPHR (oX b n x).1).2.1 (nfPHR (oX b n x).1).2.2)
        (osP b (oU b n x) (oG b n x)) (osQ b (oU b n x) (oG b n x))) := by
  have g1 := osc_geo_ev b n x
  dsimp only at g1
  obtain ⟨T, hT⟩ : ∃ T, T = oT b n x := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = oZ b T := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = oQ b Z := ⟨_, rfl⟩
  have eX : oX b n x = if OFar n x then oFx b n x T Z Q else oNx b n T Z Q (oR b n x) := by rw [hQ, hZ, hT]; unfold oX; rfl
  rw [← hT, ← hZ, ← hQ] at g1
  generalize oX b n x = X at *
  generalize oR b n x = R at *
  generalize oU b n x = u at *
  generalize oG b n x = g at *
  obtain ⟨F, hF⟩ : ∃ F : BitVec 32, F = if OFar n x then 1#32 else 0#32 := ⟨_, rfl⟩
  have F1 : ∀ {α : Type} (p q : α), (if decide (F = 1#32) = true then p else q) = if OFar n x then p else q := fun p q => by
    rw [hF]; by_cases c : OFar n x
    · rw [ite_eq_left c, ite_eq_left c]; rfl
    · rw [ite_eq_right c, ite_eq_right c]; rfl
  unfold oscB
  refine (note_ev _ _).trans ((ucall (k := 10) g1).trans ?_)
  refine (lv (t := .u32) (v := F) _ _ _ ?_).trans ((note_ev _ _).trans ?_)
  · refine Eq.trans (b := if decide (word 0x4000000000000000 * n < x) = true then 1#32 else 0#32) rfl ?_
    rw [lt_ite, hF]; rfl
  refine (unp_ev (p := X) _ _ _ _ ?_).trans ((note_ev _ _).trans ?_)
  · refine Eq.trans (b := if decide (F = 1#32) = true then
      (kerP 8 2 (farX b)).evalP rw32 (.cons x (.cons n (.cons Q.2 (.cons Q.1 (.cons Z.2 (.cons Z.1 (.cons T.2 (.cons T.1 .nil))))))))
      else (kerP 9 2 (nearX b)).evalP rw32 (.cons R.2 (.cons R.1 (.cons n (.cons Q.2 (.cons Q.1 (.cons Z.2 (.cons Z.1 (.cons T.2 (.cons T.1 .nil)))))))))) rfl ?_
    rw [F1, osc_far_ev, osc_near_ev, eX]
    split_ifs <;> rfl
  refine (lv (t := .u64) (v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X.1) &&& 0x7fffffffffffffff#64) _ _ _ ?_).trans ?_
  · exact abs_bits fX (lt_of_lt_of_le (by positivity) X0)
  have hp := fun (Γ : List Ty) (ρ : Env Γ) => phRIR_eval (Γ := Γ) fX (X0.trans (le_abs_self _)) ρ
  generalize nfPHR X.1 = H at *
  refine (uph (H := H) _ _ _ (hp _ _)).trans ?_
  obtain ⟨i, ph, pl⟩ := H
  dsimp only
  refine (ucall (k := 3) (l := [(osF b X.2 ph pl).1, (osF b X.2 ph pl).2, osK X.2 ph]) ?_).trans ?_
  · exact osc_red_ev b X.2 ph pl
  refine (lv (t := .u32) (v := osIx X.2 (i, ph, pl) off m (OFar n x)) _ _ _ ?_).trans ((note_ev _ _).trans ?_)
  · refine Eq.trans (b := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (osK X.2 ph))).setWidth 32 + i + off + (if decide (F = 1#32) = true then (0#32 - m) <<< 6 else 0#32)) rfl ?_
    rw [F1]; rfl
  refine (ucall (k := 2) (l := [osP b u g, osQ b u g]) ?_).trans ?_
  · exact osc_ser_ev b u g
  refine (call_ev _ _ _ _ _ _).trans ?_
  exact osc_sum_ev b (osIx X.2 (i, ph, pl) off m (OFar n x)) (osF b X.2 ph pl) R (osP b u g) (osQ b u g) x

/-- **The value of `oscE`.** -/
theorem osc_eval (b y : Bool) {Γ : List Ty} {en ex : Exp Γ .f64} {em : Exp Γ .u32} {ρ : Env Γ} {n x : Binary64} {m : BitVec 32} (hn : en.evalP rw32 ρ = n) (hx : ex.evalP rw32 ρ = x)
    (hm : em.evalP rw32 ρ = m) (fX : Fin64 (oX b n x).1) (X0 : 1 / 2 ^ 26 ≤ val (oX b n x).1) : (oscE b y en ex em).evalP rw32 ρ = oscV b y n x m := by
  subst hn hx hm
  unfold oscE
  refine (call_ev _ _ _ _ _ _).trans ?_
  cases y <;> exact oscB_ev b _ _ _ _ fX X0

end Mathri.Special.BesselN.F64
