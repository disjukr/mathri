/-
The program of the S row of the binary64 `betainc_reg` (both parameters at least 32, `x` near the mean): `spF` (`spFC`), `exG` (`exGC`) and `sLow` from its arguments
(`sLC`).
-/
module

public import Mathri.Special.BetaincReg.F64.Exp2IR
public import Mathri.Special.BetaincReg.F64.PhiIR
public import Mathri.Special.BetaincReg.F64.LowR
public import Mathri.Special.BetaincReg.F64.KerIR
import Mathri.Special.BetaincReg.F64.IREv

import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-- A pair and a word as the value of a tuple. -/
abbrev tR (r : Pair × BitVec 64) : (Ty.tup [.f64, .f64, .u64]).denote := (r.1.1, r.1.2, r.2, ())

/-! ## The polynomial -/

/-- The coefficients of a power of `m`. -/
abbrev spWs (p : Bool × ℕ × ℕ) : List (BitVec 64) := ((Tab.S.sA ++ Tab.S.sB).drop p.2.1).take p.2.2

/-- Their polynomial. The words are constants of the program: no index depends on an argument, and a table would be read lane by lane. -/
def scIR {Γ : List Ty} (b : Bool) (W Q : Exp Γ .f64) (p : Bool × ℕ × ℕ) : Exp Γ .f64 :=
  if p.1 then .mul64 (hFIR b Q (fun w : BitVec 64 => .f64 w.toNat) (spWs p)) W else hFIR b Q (fun w : BitVec 64 => .f64 w.toNat) (spWs p)

private theorem scIR_eval {Γ : List Ty} (b : Bool) (W Q : Exp Γ .f64) (ρ : Env Γ) (hQ : Q.evalP rwPool ρ = (W.evalP rwPool ρ * W.evalP rwPool ρ : Binary64))
    (p : Bool × ℕ × ℕ) : (scIR b W Q p).evalP rwPool ρ = scF b (W.evalP rwPool ρ) (p.1, spWs p) := by
  have e : (hFIR b Q (fun w : BitVec 64 => .f64 w.toNat) (spWs p)).evalP rwPool ρ =
      hF b (W.evalP rwPool ρ * W.evalP rwPool ρ : Binary64) (fun w => d64 w.toNat) (spWs p) := by
    rw [hFIR_eval, hQ]; rfl
  unfold scIR scF
  split_ifs
  · rw [ev_mul, e]
  · exact e

/-- The row of a power of `C`. -/
def spRIR {Γ : List Ty} (b : Bool) (m W Q : Exp Γ .f64) (k : ℕ) : Exp Γ .f64 := hFIR b m (scIR b W Q) (Tab.S.sSh.getD k [])

private theorem spRIR_eval {Γ : List Ty} (b : Bool) (m W Q : Exp Γ .f64) (ρ : Env Γ) (hQ : Q.evalP rwPool ρ = (W.evalP rwPool ρ * W.evalP rwPool ρ : Binary64)) (k : ℕ) :
    (spRIR b m W Q k).evalP rwPool ρ = hF b (m.evalP rwPool ρ) (scF b (W.evalP rwPool ρ)) (spT.getD k []) := by
  have e : spT.getD k [] = (Tab.S.sSh.getD k []).map fun p => (p.1, spWs p) := by
    unfold spT
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Tab.S.sSh[k]? <;> rfl
  rw [e, hF_map]
  exact (hFIR_eval _ _ _ _ _).trans (hF_cong b _ fun p _ => scIR_eval b W Q ρ hQ p)

/-- `spF`, on `[W, m, C]`. -/
def spFB (b : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "The sum S(c, m, w) of the uniform expansion, C = 32c - 1 and W = 13w/2: a row for each power of C, by powers of m and of W.") <|
  .let_ "Q" (.mul64 (v# 0) (v# 0)) <|
  .let_ "r0" (spRIR b (v# 2) (v# 1) (v# 0) 0) <|
  .let_ "r1" (spRIR b (v# 3) (v# 2) (v# 1) 1) <|
  .let_ "r2" (spRIR b (v# 4) (v# 3) (v# 2) 2) <|
  .let_ "r3" (spRIR b (v# 5) (v# 4) (v# 3) 3) <|
  .let_ "r4" (spRIR b (v# 6) (v# 5) (v# 4) 4) <|
  .let_ "r5" (spRIR b (v# 7) (v# 6) (v# 5) 5) <|
  .let_ "r6" (spRIR b (v# 8) (v# 7) (v# 6) 6) <|
  .let_ "r7" (spRIR b (v# 9) (v# 8) (v# 7) 7) <|
  hFIR b (v# 11) id [(v# 7), (v# 6), (v# 5), (v# 4), (v# 3), (v# 2), (v# 1), (v# 0)]

@[inherit_doc spFB]
def spFC {Γ : List Ty} (b : Bool) (C m W : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["C", "m", "W"]) (nm b "betainc_uniform_sum") .dontCare (spFB b) (.tcons C (.tcons m (.tcons W .tnil)))

theorem spFB_eval (b : Bool) (C m W : Binary64) : (spFB b).evalP rwPool (.cons W (.cons m (.cons C .nil))) = spF b C m W := by
  have e : spF b C m W = hF b C id ([0, 1, 2, 3, 4, 5, 6, 7].map fun k => hF b m (scF b W) (spT.getD k [])) := by
    rw [hF_map]
    exact hF_map b C (hF b m (scF b W)) (fun k => spT.getD k []) [0, 1, 2, 3, 4, 5, 6, 7]
  rw [e]
  have h : ∀ {Γ : List Ty} (s : Exp Γ .f64) (l : List (Exp Γ .f64)) (ρ : Env Γ), (hFIR b s id l).evalP rwPool ρ = hF b (s.evalP rwPool ρ) id (l.map fun a =>
      a.evalP rwPool ρ) :=
    fun s l ρ => by rw [hFIR_eval, hF_map]; rfl
  unfold spFB
  simp only [ev_note, ev_let]
  rw [h]
  simp only [List.map_cons, List.map_nil, ev_var, get_zero, get_succ]
  rw [spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _, spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _,
    spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _, spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _,
    spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _, spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _,
    spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _, spRIR_eval b _ _ _ _ (by simp only [ev_var, get_zero, get_succ, ev_mul]) _]
  simp only [ev_var, get_zero, get_succ]

theorem spFC_eval {Γ : List Ty} (b : Bool) (C m W : Exp Γ .f64) (ρ : Env Γ) : (spFC b C m W).evalP rwPool ρ =
    spF b (C.evalP rwPool ρ) (m.evalP rwPool ρ) (W.evalP rwPool ρ) := (call_ev _ _ _ _ _ ρ).trans (spFB_eval b _ _ _)

/-! ## `erfcx(s)/2` -/

/-- `exG`, on `[sl, sh]`. -/
def exGB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "exp(s^2)*erfc(s)/2: v = 1/(3/2 + s) times a polynomial in z, linear in v; the first two coefficients are pairs.") <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (t2sC (.f64 0x3ff8000000000000) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pF2C (v# 1) (.add64 (v# 0) (v# 2))) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pDivNC b (.f64 0x3ff0000000000000) (.f64 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pMulDC b (v# 1) (v# 0) (.f64 (Tab.EX.exZ.getD 0 0).toNat)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (t2sC (.f64 (Tab.EX.exZ.getD 1 0).toNat) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pF2C (v# 1) (.add64 (v# 0) (v# 2))) <|
  .let_ "e" (hFIR b (v# 1) (fun w : BitVec 64 => .f64 w.toNat) Tab.EX.exP) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulDC b (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 1) (v# 0) (.f64 (Tab.EX.exA.getD 2 0).toNat) (.f64 (Tab.EX.exA.getD 3 0).toNat)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 1) (v# 0) (v# 6) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 1) (v# 0) (.f64 (Tab.EX.exA.getD 0 0).toNat) (.f64 (Tab.EX.exA.getD 1 0).toNat)) <|
  pMulC b (v# 1) (v# 0) (v# 16) (v# 15)

@[inherit_doc exGB]
def exGC {Γ : List Ty} (b : Bool) (sh sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["sh", "sl"]) (nm b "betainc_erfcx") .hot (exGB b) (.tcons sh (.tcons sl .tnil))

theorem exGB_eval (b : Bool) (s : Pair) : (exGB b).evalP rwPool (.cons s.2 (.cons s.1 .nil)) = tP (exG b s) := by
  unfold exGB exG pAd1
  ir_ev [t2sC_eval, pF2C_eval, pDivNC_eval, pMulDC_eval, pMulC_eval, pAd2C_eval, hFW_eval]

theorem exGC_eval {Γ : List Ty} (b : Bool) (sh sl : Exp Γ .f64) (ρ : Env Γ) : (exGC b sh sl).evalP rwPool ρ = tP (exG b (sh.evalP rwPool ρ, sl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (exGB_eval b (_, _))

/-! ## The row -/

/-- `sLow`, on `[c, w, m, El, Eh]`. -/
def sLB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .u64]) :=
  .note (.rem "The uniform form exp(-E)*(erfcx(sqrt(E))/2 + sqrt(c/(2 pi))*S), c = 1/a + 1/b.") <|
  .let_ "pos" (.lt64 (.f64 0x26f0000000000000) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pSqrtNC b (.ite (v# 0) (v# 5) (.f64 0x26f0000000000000)) (.ite (v# 0) (v# 4) (.f64 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (exGC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (.neg64 (v# 9)) (.neg64 (v# 8)) (.f64 0x3ff71547652b82fe) (.f64 0x3c7777d0ffda0d24)) <|
  .unpack (ts := [.f64, .f64, .u64]) (names := ["Dh", "Dl", "k"]) (x2C b (v# 1) (v# 0)) <|
  .let_ "S" (spFC b (pFmIR b (.f64 0x4040000000000000) (v# 10) (.f64 0xbff0000000000000)) (v# 12) (.mul64 (.f64 0x401a000000000000) (v# 11))) <|
  .unpack (ts := [.f64, .f64]) (names := ["fh", "fl"]) (t2sC (v# 7) (.mul64 (v# 0) (.mul64 (.sqrt64 (v# 11)) (.f64 0x3fd9884533d43651)))) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pMulC b (v# 5) (v# 4) (v# 1) (.add64 (v# 0) (v# 8))) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 5) .tnil))

@[inherit_doc sLB]
def sLC {Γ : List Ty} (b : Bool) (Eh El m w c : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["Eh", "El", "m", "w", "c"]) (nm b "betainc_uniform_form") .hot (sLB b)
    (.tcons Eh (.tcons El (.tcons m (.tcons w (.tcons c .tnil)))))

private theorem ev_sqrt {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) : (Exp.sqrt64 a).evalP rwPool ρ = ExecFloat.Binary.sqrt (a.evalP rwPool ρ : Binary64) := id rfl

theorem sLB_eval (b : Bool) (E : Pair) (m w c : Binary64) : (sLB b).evalP rwPool (.cons c (.cons w (.cons m (.cons E.2 (.cons E.1 .nil))))) =
    tR (sLow b E (ltC b c) m (ltW w) (ltG c)) := by
  unfold sLB sLow ltC ltW ltG pNeg iln2P
  simp only [iteL]
  ir_ev [t2sC_eval, x2C_eval, pSqrtNC_eval, exGC_eval, pMulC_eval, spFC_eval, pFmIR_eval, ev_sqrt, pIte']

theorem sLC_eval {Γ : List Ty} (b : Bool) (Eh El m w c : Exp Γ .f64) (ρ : Env Γ) : (sLC b Eh El m w c).evalP rwPool ρ =
    tR (sLow b (Eh.evalP rwPool ρ, El.evalP rwPool ρ) (ltC b (c.evalP rwPool ρ)) (m.evalP rwPool ρ) (ltW (w.evalP rwPool ρ)) (ltG (c.evalP rwPool ρ))) :=
  (call_ev _ _ _ _ _ ρ).trans (sLB_eval b (_, _) _ _ _)

end Mathri.Special.BetaincReg.F64
