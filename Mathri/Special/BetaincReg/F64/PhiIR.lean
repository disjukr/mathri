/-
Parts of the program of the binary64 `betainc_reg` for two parameters of at least 8: `dfD` (`dfDC`), the exponent's two halves `eph` (`ephC`), `sdl`
(`sdlC`).
-/
module

public import Mathri.Special.BetaincReg.F64.Dif
public import Mathri.Special.BetaincReg.F64.PhiL
public import Mathri.Special.BetaincReg.F64.Sdl
public import Mathri.Special.BetaincReg.F64.KerIR
import Mathri.Special.BetaincReg.F64.IREv
import Mathri.Special.F64.NearU
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

theorem iteL {α : Type} (x y : Binary64) (u v : α) : (if x < y then u else v) = if decide (x < y) = true then u else v := iteD _ u v

/-- A choice between pairs, part by part. -/
theorem pIte (d : Bool) (u1 u2 : Binary64) (v : Pair) : ((if d = true then u1 else v.1), (if d = true then u2 else v.2)) = if d = true then (u1, u2) else v := by
  cases d <;> rfl
theorem pIte' (d : Bool) (u1 u2 : Binary64) (v : Pair) : ((if d = true then v.1 else u1), (if d = true then v.2 else u2)) = if d = true then v else (u1, u2) := by
  cases d <;> rfl

theorem hFW_eval {Γ : List Ty} (b : Bool) (s : Exp Γ .f64) (l : List (BitVec 64)) (ρ : Env Γ) :
    (hFIR b s (fun w : BitVec 64 => .f64 w.toNat) l).evalP rwPool ρ = hF b (s.evalP rwPool ρ) (fun w => d64 w.toNat) l := hFIR_eval _ _ _ _ _

/-! ## `(a + c)·x - A` -/

/-- `dfD`, on `[A, x, c, a]`. -/
def dfDB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(a + c)*x - A: the four parts of the product and -A are added from the largest down, so a deep cancellation leaves an exact difference.") <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (t2sC (v# 3) (v# 2)) <|
  .let_ "t0" (.mul64 (v# 1) (v# 3)) <|
  .let_ "t1" (mulEIR b (v# 2) (v# 4) (v# 0)) <|
  .let_ "u0" (.mul64 (v# 2) (v# 5)) <|
  .let_ "u1" (mulEIR b (v# 3) (v# 6) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (t2sC (v# 3) (.neg64 (v# 6))) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (t2sC (v# 1) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (t2sC (v# 1) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["kh", "kl"]) (t2sC (v# 2) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (t2sC (v# 3) (v# 1)) <|
  t2sC (v# 1) (.add64 (v# 0) (.add64 (v# 2) (.add64 (v# 4) (v# 8))))

@[inherit_doc dfDB]
def dfDC {Γ : List Ty} (b : Bool) (a c x A : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["a", "c", "x", "A"]) (nm b "betainc_distance") .dontCare (dfDB b) (.tcons a (.tcons c (.tcons x (.tcons A .tnil))))

theorem dfDB_eval (b : Bool) (a c x A : Binary64) : (dfDB b).evalP rwPool (.cons A (.cons x (.cons c (.cons a .nil)))) = tP (dfD b a c x A) := by
  unfold dfDB dfD
  ir_ev [t2sC_eval, mulEIR_eval]

theorem dfDC_eval {Γ : List Ty} (b : Bool) (a c x A : Exp Γ .f64) (ρ : Env Γ) : (dfDC b a c x A).evalP rwPool ρ =
    tP (dfD b (a.evalP rwPool ρ) (c.evalP rwPool ρ) (x.evalP rwPool ρ) (A.evalP rwPool ρ)) := (call_ev _ _ _ _ _ ρ).trans (dfDB_eval b _ _ _ _)

/-! ## `a (u - log (1 + u))` -/

/-- `phS`, on `[ul, uh, dl, dh]`. -/
def phSB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Small u: d*u*(1/2 - u/3 + u^2/4 - ...), the first four terms in pairs.") <|
  .let_ "mh" (.neg64 (v# 1)) <|
  .let_ "ml" (.neg64 (v# 1)) <|
  .let_ "t" (hFIR b (v# 1) (fun w : BitVec 64 => .f64 w.toNat) phW) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 2) (v# 1) (v# 0) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 1) (v# 0) (.f64 0x3fc999999999999a) (.f64 0xbc6999999999999a)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 6) (v# 5) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 1) (v# 0) (.f64 0x3fd0000000000000) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 10) (v# 9) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 1) (v# 0) (.f64 0x3fd5555555555555) (.f64 0x3c75555555555555)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 14) (v# 13) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 1) (v# 0) (.f64 0x3fe0000000000000) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 22) (v# 21) (v# 20) (v# 19)) <|
  pMulC b (v# 1) (v# 0) (v# 3) (v# 2)

@[inherit_doc phSB]
def phSC {Γ : List Ty} (b : Bool) (dh dl uh ul : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["dh", "dl", "uh", "ul"]) (nm b "betainc_phi_small") .hot (phSB b)
      (.tcons dh (.tcons dl (.tcons uh (.tcons ul .tnil))))

private theorem phW_eq (b : Bool) (s : Binary64) : hF b s phD (List.range 13) = hF b s (fun w : BitVec 64 => d64 w.toNat) phW :=
  (hF_map b s (fun w : BitVec 64 => d64 w.toNat) (fun k => phW.getD k 0) (List.range 13)).symm.trans rfl

theorem phSB_eval (b : Bool) (d u : Pair) : (phSB b).evalP rwPool (.cons u.2 (.cons u.1 (.cons d.2 (.cons d.1 .nil)))) = tP (phS b d u) := by
  unfold phSB phS pNeg
  ir_ev [pMulC_eval, pAd2C_eval, hFW_eval, phW_eq]

theorem phSC_eval {Γ : List Ty} (b : Bool) (dh dl uh ul : Exp Γ .f64) (ρ : Env Γ) : (phSC b dh dl uh ul).evalP rwPool ρ =
    tP (phS b (dh.evalP rwPool ρ, dl.evalP rwPool ρ) (uh.evalP rwPool ρ, ul.evalP rwPool ρ)) := (call_ev _ _ _ _ _ ρ).trans (phSB_eval b (_, _) (_, _))

/-- `phL`, on `[ol, oh, ul, uh, a]`. -/
def phLB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Other u, o = 1 + u. Where o is below 2^-400 or a above 2^40 the result is 0 anyway.") <|
  .let_ "low" (.lt64 (v# 1) (.f64 0x26f0000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lgC b (.ite (v# 0) (.f64 0x26f0000000000000) (v# 2)) (.ite (v# 0) (.f64 0) (v# 1))) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (pMulC b (v# 1) (v# 0) (.f64 0x3fe62e42fefa39ef) (.f64 0x3c7abc9e3b39803f)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 8) (v# 7) (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  pMulDC b (v# 1) (v# 0) (.ite (.lt64 (v# 11) (.f64 0x4270000000000000)) (v# 11) (.f64 0x4270000000000000))

@[inherit_doc phLB]
def phLC {Γ : List Ty} (b : Bool) (a uh ul oh ol : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["a", "uh", "ul", "oh", "ol"]) (nm b "betainc_phi_log") .hot (phLB b)
    (.tcons a (.tcons uh (.tcons ul (.tcons oh (.tcons ol .tnil)))))

theorem phLB_eval (b : Bool) (a : Binary64) (u o : Pair) : (phLB b).evalP rwPool (.cons o.2 (.cons o.1 (.cons u.2 (.cons u.1 (.cons a .nil))))) = tP (phL b a u o) := by
  unfold phLB phL pNeg ln2P
  simp only [iteL]
  ir_ev [pMulC_eval, pAd2C_eval, pMulDC_eval, lgC_eval, pIte]

theorem phLC_eval {Γ : List Ty} (b : Bool) (a uh ul oh ol : Exp Γ .f64) (ρ : Env Γ) : (phLC b a uh ul oh ol).evalP rwPool ρ =
    tP (phL b (a.evalP rwPool ρ) (uh.evalP rwPool ρ, ul.evalP rwPool ρ) (oh.evalP rwPool ρ, ol.evalP rwPool ρ)) := (call_ev _ _ _ _ _ ρ).trans (phLB_eval b _ (_, _)
        (_, _))

/-- `|x|`. -/
def abIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (.and (.bits64 x) (.word 0x7fffffffffffffff#64))

theorem abIR_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) : (abIR x).evalP rwPool ρ = ExecFloat.Binary.abs (x.evalP rwPool ρ : Binary64) := absW_eq _

/-- `eph`, on `[ol, oh, ul, uh, a, dl, dh]`. -/
def ephB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a*(u - log(1 + u)) for u = d/a and o = 1 + u: a series for |u| <= 1/16, else the logarithm.") <|
  .ite (.lt64 (.f64 0x3fb0000000000000) (abIR (v# 3))) (phLC b (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) (phSC b (v# 6) (v# 5) (v# 3) (v# 2))

@[inherit_doc ephB]
def ephC {Γ : List Ty} (b : Bool) (dh dl a uh ul oh ol : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["dh", "dl", "a", "uh", "ul", "oh", "ol"]) (nm b "betainc_phi") .dontCare (ephB b)
    (.tcons dh (.tcons dl (.tcons a (.tcons uh (.tcons ul (.tcons oh (.tcons ol .tnil)))))))

theorem ephB_eval (b : Bool) (d : Pair) (a : Binary64) (u o : Pair) :
    (ephB b).evalP rwPool (.cons o.2 (.cons o.1 (.cons u.2 (.cons u.1 (.cons a (.cons d.2 (.cons d.1 .nil))))))) = tP (eph b d a u o) := by
  unfold ephB eph
  rw [iteL]
  simp only [ev_note, ev_ite, ev_lt64, ev_f64, ev_var, get_zero, get_succ, abIR_eval, phLC_eval, phSC_eval, Prod.mk.eta]
  split <;> rfl

theorem ephC_eval {Γ : List Ty} (b : Bool) (dh dl a uh ul oh ol : Exp Γ .f64) (ρ : Env Γ) : (ephC b dh dl a uh ul oh ol).evalP rwPool ρ =
    tP (eph b (dh.evalP rwPool ρ, dl.evalP rwPool ρ) (a.evalP rwPool ρ) (uh.evalP rwPool ρ, ul.evalP rwPool ρ) (oh.evalP rwPool ρ, ol.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (ephB_eval b (_, _) _ (_, _) (_, _))

/-! ## The rest of Stirling's formula -/

/-- `sdl`, on `[i]`. -/
def sdlB (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "log(Gamma(z)) - (z - 1/2)*log(z) + z - log(2 pi)/2 for z >= 8, i = 1/z.") <|
  .let_ "s" (pFmIR b (.f64 0x4060000000000000) (.mul64 (v# 0) (v# 0)) (.f64 0xbff0000000000000)) <|
  .mul64 (hFIR b (v# 0) (fun w : BitVec 64 => .f64 w.toNat) sdW) (v# 1)

@[inherit_doc sdlB]
def sdlC {Γ : List Ty} (b : Bool) (i : Exp Γ .f64) : Exp Γ .f64 := .call (ps := [.f64]) (params := ["i"]) (nm b "betainc_stirling") .dontCare (sdlB b) (.tcons i .tnil)

theorem sdlC_eval {Γ : List Ty} (b : Bool) (i : Exp Γ .f64) (ρ : Env Γ) : (sdlC b i).evalP rwPool ρ = sdl b (i.evalP rwPool ρ) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  unfold sdlB sdl
  ir_ev [Env.pushT, pFmIR_eval, hFW_eval]

end Mathri.Special.BetaincReg.F64
