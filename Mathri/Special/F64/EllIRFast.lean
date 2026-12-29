/-
The program of the incomplete elliptic integrals in binary64, part 2: the last two steps, the angle and the ends of the two
functions, each a body `…B` with its value `…B_eval` and a call `…C` (`Mathri.Special.F64.EllIR`).
-/
module

public import Mathri.Special.F64.EllIR
public import Mathri.Special.F64.EllTFast
public import Mathri.Special.F64.EllThFast
public import Mathri.Special.F64.EllE1
public import Mathri.Special.F64.EllFast

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.Ci.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- The values of the end as those of a tuple. -/
abbrev tN (w : EndV) : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote := (w.a.1, w.a.2, w.f, w.U.1, w.U.2, w.C.1, w.C.2, ())

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-! ## The polynomials -/

/-- `atF`. -/
def atC {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (nm b "ell_poly_atan") .hot (atIR b) (.tcons m .tnil)

theorem atC_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : (atC b m).evalP rwPool ρ = atF b (m.evalP rwPool ρ) :=
  atIR_eval b rwPool _ .nil

/-- `p0F`. -/
def p0C {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (nm b "ell_poly_f") .hot (p0IR b) (.tcons m .tnil)

theorem p0C_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : (p0C b m).evalP rwPool ρ = p0F b (m.evalP rwPool ρ) :=
  p0IR_eval b rwPool _ .nil

/-- `wtF`. -/
def wtC {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (nm b "ell_poly_w") .hot (wtIR b) (.tcons m .tnil)

theorem wtC_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : (wtC b m).evalP rwPool ρ = wtF b (m.evalP rwPool ρ) :=
  wtIR_eval b rwPool _ .nil

/-- `xfF`. -/
def xfC {Γ : List Ty} (b : Bool) (m q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["q", "m"]) (nm b "ell_poly_xf") .hot (xfIR b) (.tcons q (.tcons m .tnil))

theorem xfC_eval {Γ : List Ty} (b : Bool) (m q : Exp Γ .f64) (ρ : Env Γ) :
    (xfC b m q).evalP rwPool ρ = xfF b (m.evalP rwPool ρ) (q.evalP rwPool ρ) :=
  xfIR_eval b rwPool _ _ .nil

/-- `xeF`. -/
def xeC {Γ : List Ty} (b : Bool) (m q : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["q", "m"]) (nm b "ell_poly_xe") .hot (xeIR b) (.tcons q (.tcons m .tnil))

theorem xeC_eval {Γ : List Ty} (b : Bool) (m q : Exp Γ .f64) (ρ : Env Γ) :
    (xeC b m q).evalP rwPool ρ = xeF b (m.evalP rwPool ρ) (q.evalP rwPool ρ) :=
  xeIR_eval b rwPool _ _ .nil

/-! ## The steps, the angle and the ends -/

/-- `fastTT` from the values `A`, `D`, `M` of the step (`a`, `C2`, `U`). -/
def fastTA (b : Bool) (k : Binary64) (s c : Pair) (g : GVars) (A D M U : Pair) : Pair × Pair :=
  let W := pMul b A A
  (W, pAd2 (tTerm b s c (pSqD b k) g.U (pAd2 g.U g.V)) (tTerm b s (pSqrt b D) (dSq W g.b) M U))

theorem fastTA_eq (b : Bool) (k : Binary64) (s z c : Pair) (g : GVars) (U : Pair) :
    fastTA b k s c g (gStep b s z g).a (gStep b s z g).C2 (gStep b s z g).U U = fastTT b k s z c g U := rfl

/-- `endF`. -/
def endFB : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .mul64 (.f64 0x3fe0000000000000) (.add64 (.sub64 (v# 3) (v# 1)) (.sub64 (v# 2) (v# 0)))

@[inherit_doc endFB]
def endFC {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) "ell_half_diff" .hot endFB (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem endFB_eval (ph pl qh ql : Binary64) :
    (endFB).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = (endF (ph, pl) (qh, ql)) := by
  ir_eval [endFB]

theorem endFC_eval {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪endFC ph pl qh ql⟫ = (endF (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (endFB_eval _ _ _ _)

/-- `tTerm`. -/
def tTermB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulC b (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 1) (v# 0) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pMulC b (v# 7) (v# 6) (v# 5) (v# 4)) <|
  pDivC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc tTermB]
def tTermC {Γ : List Ty} (b : Bool) (sh sl Ch Cl Dh Dl Uh Ul Yh Yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "Ch", "Cl", "Dh", "Dl", "Uh", "Ul", "Yh", "Yl"]) (nm b "ell_term") .hot (tTermB b) (.tcons sh (.tcons sl (.tcons Ch (.tcons Cl (.tcons Dh (.tcons Dl (.tcons Uh (.tcons Ul (.tcons Yh (.tcons Yl .tnil))))))))))

theorem tTermB_eval (b : Bool) (sh sl Ch Cl Dh Dl Uh Ul Yh Yl : Binary64) :
    (tTermB b).evalP rwPool (.cons Yl (.cons Yh (.cons Ul (.cons Uh (.cons Dl (.cons Dh (.cons Cl (.cons Ch (.cons sl (.cons sh .nil)))))))))) = tP (tTerm b (sh, sl) (Ch, Cl) (Dh, Dl) (Uh, Ul) (Yh, Yl)) := by
  ir_eval [tTermB, pMulC_eval, pDivC_eval]

theorem tTermC_eval {Γ : List Ty} (b : Bool) (sh sl Ch Cl Dh Dl Uh Ul Yh Yl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tTermC b sh sl Ch Cl Dh Dl Uh Ul Yh Yl⟫ = tP (tTerm b (⟪sh⟫, ⟪sl⟫) (⟪Ch⟫, ⟪Cl⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪Uh⟫, ⟪Ul⟫) (⟪Yh⟫, ⟪Yl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tTermB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `endS` and what `fastTT` takes from its first step. -/
def fastPB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "Two steps of Gauss's transformation, the second to first order in f = (a - b)/2.") <|
  .unpack (ts := [.f64, .f64]) (names := ["Ah", "Al"]) (gAC b (v# 13) (v# 12) (v# 5) (v# 4) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Bh", "Bl"]) (gAC b (v# 15) (v# 14) (v# 5) (v# 4) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Dh", "Dl"]) (gC2C b (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["A1h", "A1l"]) (pMeanC (v# 15) (v# 14) (v# 13) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["b1h", "b1l"]) (pSqrtC b (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["U1h", "U1l"]) (pMeanC (v# 15) (v# 14) (v# 13) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pAd2C (v# 21) (v# 20) (.neg64 (v# 19)) (.neg64 (v# 18))) <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (pHalfC (v# 1) (v# 0)) <|
  .let_ "V1" (.sqrt64 (pFmIR b (v# 23) (v# 27) (v# 11))) <|
  .let_ "e" (.div64 (.mul64 (.f64 0x3fe0000000000000) (.mul64 (.mul64 (v# 2) (v# 2)) (v# 28))) (.add64 (v# 6) (v# 0))) <|
  .let_ "f" (endFC (v# 11) (v# 10) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["A2h", "A2l"]) (pMeanC (v# 12) (v# 11) (v# 10) (v# 9)) <|
  .unpack (ts := [.f64, .f64]) (names := ["U2h", "U2l"]) (pF2C (v# 10) (.sub64 (v# 9) (v# 3))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Mh", "Ml"]) (pMeanC (v# 22) (v# 21) (v# 20) (v# 19)) <|
  .let_ "w" (pFmIR b (v# 6) (v# 38) (v# 7)) <|
  .let_ "q" (.div64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 2) (.sub64 (v# 2) (.add64 (v# 0) (v# 0))))) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pF2C (v# 22) (pFmIR b (v# 22) (v# 0) (v# 21))) <|
  .unpack (ts := [.f64, .f64]) (names := ["C2h", "C2l"]) (pSqrtC b (v# 1) (v# 0)) <|
  .tcons (v# 11) (.tcons (v# 10) (.tcons (v# 12) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 24) (.tcons (v# 23) (.tcons (v# 26) (.tcons (v# 25) (.tcons (v# 20) (.tcons (v# 19) .tnil))))))))))))

@[inherit_doc fastPB]
def fastPC {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "zh", "zl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (nm b "ell_last2") .hot (fastPB b) (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl .tnil))))))))))))))

set_option maxRecDepth 4000 in
theorem fastPB_eval (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Binary64) :
    (fastPB b).evalP rwPool (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons zl (.cons zh (.cons sl (.cons sh .nil)))))))))))))) = ((endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).a.1, (endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).a.2, (endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).f, (endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).U.1, (endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).U.2, (endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).C.1, (endS b (sh, sl) (zh, zl) (bh, bl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).C.2, (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).a.1, (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).a.2, (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).C2.1, (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).C2.2, (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).U.1, (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).U.2, ()) := by
  ir_eval [fastPB, pF2C_eval, pAd2C_eval, pHalfC_eval, pSqrtC_eval, pMeanC_eval, gAC_eval, gC2C_eval, endFC_eval]

theorem fastPC_eval {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fastPC b sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl⟫ = ((endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).a.1, (endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).a.2, (endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).f, (endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).U.1, (endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).U.2, (endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).C.1, (endS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪bh⟫, ⟪bl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).C.2, (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).a.1, (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).a.2, (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).C2.1, (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).C2.2, (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).U.1, (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).U.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (fastPB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `fastT`. -/
def fastTB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulC b (v# 5) (v# 4) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pAd2C (v# 1) (v# 0) (.neg64 (v# 3)) (.neg64 (v# 2))) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 15) (v# 14) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 13) (v# 12) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulC b (v# 13) (v# 12) (v# 17) (v# 16)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 15) (v# 14) (v# 1) (v# 0)) <|
  pDivC b (v# 9) (v# 8) (v# 1) (v# 0)

@[inherit_doc fastTB]
def fastTC {Γ : List Ty} (b : Bool) (sh sl zh zl ch cl ah al Uh Ul Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "zh", "zl", "ch", "cl", "ah", "al", "Uh", "Ul", "Ch", "Cl"]) (nm b "ell_tan") .hot (fastTB b) (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ch (.tcons cl (.tcons ah (.tcons al (.tcons Uh (.tcons Ul (.tcons Ch (.tcons Cl .tnil))))))))))))

theorem fastTB_eval (b : Bool) (sh sl zh zl ch cl ah al Uh Ul Ch Cl : Binary64) :
    (fastTB b).evalP rwPool (.cons Cl (.cons Ch (.cons Ul (.cons Uh (.cons al (.cons ah (.cons cl (.cons ch (.cons zl (.cons zh (.cons sl (.cons sh .nil)))))))))))) = tP (fastT b (sh, sl) (zh, zl) (ch, cl) (ah, al) (Uh, Ul) (Ch, Cl)) := by
  ir_eval [fastTB, pMulC_eval, pAd2C_eval, pDivC_eval]

theorem fastTC_eval {Γ : List Ty} (b : Bool) (sh sl zh zl ch cl ah al Uh Ul Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fastTC b sh sl zh zl ch cl ah al Uh Ul Ch Cl⟫ = tP (fastT b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) (⟪ch⟫, ⟪cl⟫) (⟪ah⟫, ⟪al⟫) (⟪Uh⟫, ⟪Ul⟫) (⟪Ch⟫, ⟪Cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (fastTB_eval b _ _ _ _ _ _ _ _ _ _ _ _)

/-- `atPair`. -/
def atPairB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "z" (.mul64 (v# 1) (v# 1)) <|
  .let_ "l" (.add64 (v# 1) (v# 1)) <|
  pF2C (.add64 (v# 3) (v# 3)) (pFmIR b (.mul64 (v# 3) (v# 1)) (atC b (v# 1)) (pFmIR b (.neg64 (v# 1)) (v# 0) (v# 0)))

@[inherit_doc atPairB]
def atPairC {Γ : List Ty} (b : Bool) (th tl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["th", "tl"]) (nm b "ell_2atan") .hot (atPairB b) (.tcons th (.tcons tl .tnil))

theorem atPairB_eval (b : Bool) (th tl : Binary64) :
    (atPairB b).evalP rwPool (.cons tl (.cons th .nil)) = tP (atPair b (th, tl)) := by
  ir_eval [atPairB, pF2C_eval, atC_eval]

theorem atPairC_eval {Γ : List Ty} (b : Bool) (th tl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪atPairC b th tl⟫ = tP (atPair b (⟪th⟫, ⟪tl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (atPairB_eval b _ _)

/-- `sumV`. -/
def sumVB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .let_ "v" (.mul64 (v# 5) (v# 6)) <|
  .let_ "m" (.mul64 (v# 0) (v# 0)) <|
  .let_ "i" (.div64 (.f64 0x3ff0000000000000) (v# 5)) <|
  .let_ "S" (.mul64 (.mul64 (v# 7) (v# 5)) (v# 0)) <|
  .tcons (v# 2) (.tcons (.mul64 (v# 2) (p0C b (v# 2))) (.tcons (v# 0) (.tcons (.mul64 (.mul64 (v# 0) (.mul64 (v# 5) (v# 1))) (.mul64 (v# 4) (v# 2))) .tnil)))

@[inherit_doc sumVB]
def sumVC {Γ : List Ty} (b : Bool) (r f a U s C t : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["r", "f", "a", "U", "s", "C", "t"]) (nm b "ell_small") .hot (sumVB b) (.tcons r (.tcons f (.tcons a (.tcons U (.tcons s (.tcons C (.tcons t .tnil)))))))

theorem sumVB_eval (b : Bool) (r f a U s C t : Binary64) :
    (sumVB b).evalP rwPool (.cons t (.cons C (.cons s (.cons U (.cons a (.cons f (.cons r .nil))))))) = ((sumV b r f a U s C t).mu, (sumV b r f a U s C t).p0, (sumV b r f a U s C t).S, (sumV b r f a U s C t).G, ()) := by
  ir_eval [sumVB, p0C_eval]

theorem sumVC_eval {Γ : List Ty} (b : Bool) (r f a U s C t : Exp Γ .f64) (ρ : Env Γ) :
    ⟪sumVC b r f a U s C t⟫ = ((sumV b ⟪r⟫ ⟪f⟫ ⟪a⟫ ⟪U⟫ ⟪s⟫ ⟪C⟫ ⟪t⟫).mu, (sumV b ⟪r⟫ ⟪f⟫ ⟪a⟫ ⟪U⟫ ⟪s⟫ ⟪C⟫ ⟪t⟫).p0, (sumV b ⟪r⟫ ⟪f⟫ ⟪a⟫ ⟪U⟫ ⟪s⟫ ⟪C⟫ ⟪t⟫).S, (sumV b ⟪r⟫ ⟪f⟫ ⟪a⟫ ⟪U⟫ ⟪s⟫ ⟪C⟫ ⟪t⟫).G, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (sumVB_eval b _ _ _ _ _ _ _)

/-- `sumF`. -/
def sumFB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (v# 7) (v# 5)) <|
  .let_ "l" (pFmIR b (v# 6) (v# 3) (v# 5)) <|
  .tcons (v# 1) (.tcons (.sub64 (.add64 (mulEIR b (v# 9) (v# 7) (v# 1)) (pFmIR b (v# 9) (v# 0) (.mul64 (v# 8) (.add64 (v# 7) (v# 0))))) (.mul64 (v# 2) (.mul64 (v# 7) (xfC b (v# 5) (.mul64 (v# 3) (v# 3)))))) .tnil)

@[inherit_doc sumFB]
def sumFC {Γ : List Ty} (b : Bool) (th tl rh rl m p S G : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["th", "tl", "rh", "rl", "m", "p", "S", "G"]) (nm b "ell_sum_f") .hot (sumFB b) (.tcons th (.tcons tl (.tcons rh (.tcons rl (.tcons m (.tcons p (.tcons S (.tcons G .tnil))))))))

theorem sumFB_eval (b : Bool) (th tl rh rl m p S G : Binary64) :
    (sumFB b).evalP rwPool (.cons G (.cons S (.cons p (.cons m (.cons rl (.cons rh (.cons tl (.cons th .nil)))))))) = tP (sumF b (th, tl) (rh, rl) ⟨m, p, S, G⟩) := by
  ir_eval [sumFB, xfC_eval]

theorem sumFC_eval {Γ : List Ty} (b : Bool) (th tl rh rl m p S G : Exp Γ .f64) (ρ : Env Γ) :
    ⟪sumFC b th tl rh rl m p S G⟫ = tP (sumF b (⟪th⟫, ⟪tl⟫) (⟪rh⟫, ⟪rl⟫) ⟨⟪m⟫, ⟪p⟫, ⟪S⟫, ⟪G⟫⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (sumFB_eval b _ _ _ _ _ _ _ _)

/-- `fEnd`. -/
def fEndB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "The angle t over a, and the terms in m = (f/a)^2.") <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pDivC b (.f64 0x3ff0000000000000) (.f64 0x0) (v# 10) (v# 9)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["m", "p", "S", "G"]) (sumVC b (v# 1) (v# 10) (v# 12) (v# 9) (v# 14) (v# 7) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (sumFC b (v# 9) (v# 8) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .mul64 (.add64 (v# 1) (v# 0)) (v# 8)

@[inherit_doc fEndB]
def fEndC {Γ : List Ty} (b : Bool) (sh sl ah al f Uh Ul Ch Cl th tl j i : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "ah", "al", "f", "Uh", "Ul", "Ch", "Cl", "th", "tl", "j", "i"]) (nm b "ell_end_f") .hot (fEndB b) (.tcons sh (.tcons sl (.tcons ah (.tcons al (.tcons f (.tcons Uh (.tcons Ul (.tcons Ch (.tcons Cl (.tcons th (.tcons tl (.tcons j (.tcons i .tnil)))))))))))))

theorem fEndB_eval (b : Bool) (sh sl ah al f Uh Ul Ch Cl th tl j i : Binary64) :
    (fEndB b).evalP rwPool (.cons i (.cons j (.cons tl (.cons th (.cons Cl (.cons Ch (.cons Ul (.cons Uh (.cons f (.cons al (.cons ah (.cons sl (.cons sh .nil))))))))))))) = (fEnd b (sh, sl) ⟨(ah, al), f, (Uh, Ul), (Ch, Cl)⟩ (th, tl) j i) := by
  ir_eval [fEndB, pDivC_eval, sumVC_eval, sumFC_eval]

theorem fEndC_eval {Γ : List Ty} (b : Bool) (sh sl ah al f Uh Ul Ch Cl th tl j i : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fEndC b sh sl ah al f Uh Ul Ch Cl th tl j i⟫ = (fEnd b (⟪sh⟫, ⟪sl⟫) ⟨(⟪ah⟫, ⟪al⟫), ⟪f⟫, (⟪Uh⟫, ⟪Ul⟫), (⟪Ch⟫, ⟪Cl⟫)⟩ (⟪th⟫, ⟪tl⟫) ⟪j⟫ ⟪i⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (fEndB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `fTh`. -/
def fThB : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (t2sC (v# 3) (.mul64 (v# 2) (v# 1))) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (.mul64 (v# 4) (v# 2))) .tnil)

@[inherit_doc fThB]
def fThC {Γ : List Ty} (x j dh dl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["x", "j", "dh", "dl"]) "ell_angle" .hot fThB (.tcons x (.tcons j (.tcons dh (.tcons dl .tnil))))

theorem fThB_eval (x j dh dl : Binary64) :
    (fThB).evalP rwPool (.cons dl (.cons dh (.cons j (.cons x .nil)))) = tP (fTh x j (dh, dl)) := by
  ir_eval [fThB, t2sC_eval]

theorem fThC_eval {Γ : List Ty} (x j dh dl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fThC x j dh dl⟫ = tP (fTh ⟪x⟫ ⟪j⟫ (⟪dh⟫, ⟪dl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (fThB_eval _ _ _ _)

/-- `gE`. -/
def gEB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "g" (.mul64 (v# 6) (v# 4)) <|
  .let_ "t" (.mul64 (v# 3) (.mul64 (v# 2) (pFmIR b (v# 2) (wtC b (v# 2)) (.f64 0x3fe0000000000000)))) <|
  .tcons (v# 1) (.tcons (.add64 (.add64 (mulEIR b (v# 8) (v# 6) (v# 1)) (pFmIR b (v# 8) (v# 5) (.mul64 (v# 7) (v# 6)))) (pFmIR b (.sub64 (v# 1) (v# 0)) (v# 2) (.neg64 (v# 0)))) .tnil)

@[inherit_doc gEB]
def gEC {Γ : List Ty} (b : Bool) (Wh Wl rh rl A m p : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Wh", "Wl", "rh", "rl", "A", "m", "p"]) (nm b "ell_gamma") .hot (gEB b) (.tcons Wh (.tcons Wl (.tcons rh (.tcons rl (.tcons A (.tcons m (.tcons p .tnil)))))))

theorem gEB_eval (b : Bool) (Wh Wl rh rl A m p : Binary64) :
    (gEB b).evalP rwPool (.cons p (.cons m (.cons A (.cons rl (.cons rh (.cons Wl (.cons Wh .nil))))))) = tP (gE b (Wh, Wl) (rh, rl) A m p) := by
  ir_eval [gEB, wtC_eval]

theorem gEC_eval {Γ : List Ty} (b : Bool) (Wh Wl rh rl A m p : Exp Γ .f64) (ρ : Env Γ) :
    ⟪gEC b Wh Wl rh rl A m p⟫ = tP (gE b (⟪Wh⟫, ⟪Wl⟫) (⟪rh⟫, ⟪rl⟫) ⟪A⟫ ⟪m⟫ ⟪p⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (gEB_eval b _ _ _ _ _ _ _)

/-- `sumE`. -/
def sumEB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (gEC b (v# 9) (v# 8) (v# 11) (v# 10) (v# 5) (v# 3) (v# 2)) <|
  .let_ "P" (.mul64 (v# 15) (v# 1)) <|
  .let_ "l" (.add64 (mulEIR b (v# 16) (v# 2) (v# 0)) (pFmIR b (v# 16) (v# 1) (.mul64 (v# 15) (.add64 (v# 2) (v# 1))))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Qh", "Ql"]) (t2sC (v# 1) (.mul64 (v# 8) (v# 11))) <|
  .let_ "q" (.mul64 (v# 7) (v# 7)) <|
  .let_ "z" (pFmIR b (v# 12) (xeC b (v# 10) (v# 0)) (.mul64 (.sub64 (v# 6) (v# 12)) (xfC b (v# 10) (v# 0)))) <|
  .tcons (v# 3) (.tcons (.add64 (v# 2) (.add64 (v# 4) (.sub64 (.mul64 (v# 12) (v# 14)) (.mul64 (v# 8) (v# 0))))) .tnil)

@[inherit_doc sumEB]
def sumEC {Γ : List Ty} (b : Bool) (th tl rh rl Wh Wl Th Tl A j m p S G : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["th", "tl", "rh", "rl", "Wh", "Wl", "Th", "Tl", "A", "j", "m", "p", "S", "G"]) (nm b "ell_sum_e") .hot (sumEB b) (.tcons th (.tcons tl (.tcons rh (.tcons rl (.tcons Wh (.tcons Wl (.tcons Th (.tcons Tl (.tcons A (.tcons j (.tcons m (.tcons p (.tcons S (.tcons G .tnil))))))))))))))

theorem sumEB_eval (b : Bool) (th tl rh rl Wh Wl Th Tl A j m p S G : Binary64) :
    (sumEB b).evalP rwPool (.cons G (.cons S (.cons p (.cons m (.cons j (.cons A (.cons Tl (.cons Th (.cons Wl (.cons Wh (.cons rl (.cons rh (.cons tl (.cons th .nil)))))))))))))) = tP (sumE b (th, tl) (rh, rl) (Wh, Wl) (Th, Tl) A j ⟨m, p, S, G⟩) := by
  ir_eval [sumEB, t2sC_eval, xfC_eval, xeC_eval, gEC_eval]

theorem sumEC_eval {Γ : List Ty} (b : Bool) (th tl rh rl Wh Wl Th Tl A j m p S G : Exp Γ .f64) (ρ : Env Γ) :
    ⟪sumEC b th tl rh rl Wh Wl Th Tl A j m p S G⟫ = tP (sumE b (⟪th⟫, ⟪tl⟫) (⟪rh⟫, ⟪rl⟫) (⟪Wh⟫, ⟪Wl⟫) (⟪Th⟫, ⟪Tl⟫) ⟪A⟫ ⟪j⟫ ⟨⟪m⟫, ⟪p⟫, ⟪S⟫, ⟪G⟫⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (sumEB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `eEnd`. -/
def eEndB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "The angle t times W/a, the sum T of the sine terms, and the terms in m = (f/a)^2.") <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pDivC b (.f64 0x3ff0000000000000) (.f64 0x0) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["m", "p", "S", "G"]) (sumVC b (v# 1) (v# 15) (v# 17) (v# 14) (v# 19) (v# 12) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (sumEC b (v# 10) (v# 9) (v# 5) (v# 4) (v# 14) (v# 13) (v# 12) (v# 11) (.mul64 (v# 8) (v# 21)) (v# 7) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .mul64 (.add64 (v# 1) (v# 0)) (v# 8)

@[inherit_doc eEndB]
def eEndC {Γ : List Ty} (b : Bool) (sh sl ah al f Uh Ul Ch Cl Wh Wl Th Tl th tl u j i : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "ah", "al", "f", "Uh", "Ul", "Ch", "Cl", "Wh", "Wl", "Th", "Tl", "th", "tl", "u", "j", "i"]) (nm b "ell_end_e") .hot (eEndB b) (.tcons sh (.tcons sl (.tcons ah (.tcons al (.tcons f (.tcons Uh (.tcons Ul (.tcons Ch (.tcons Cl (.tcons Wh (.tcons Wl (.tcons Th (.tcons Tl (.tcons th (.tcons tl (.tcons u (.tcons j (.tcons i .tnil))))))))))))))))))

theorem eEndB_eval (b : Bool) (sh sl ah al f Uh Ul Ch Cl Wh Wl Th Tl th tl u j i : Binary64) :
    (eEndB b).evalP rwPool (.cons i (.cons j (.cons u (.cons tl (.cons th (.cons Tl (.cons Th (.cons Wl (.cons Wh (.cons Cl (.cons Ch (.cons Ul (.cons Uh (.cons f (.cons al (.cons ah (.cons sl (.cons sh .nil)))))))))))))))))) = (eEnd b (sh, sl) ⟨(ah, al), f, (Uh, Ul), (Ch, Cl)⟩ (Wh, Wl) (Th, Tl) (th, tl) u j i) := by
  ir_eval [eEndB, pDivC_eval, sumVC_eval, sumEC_eval]

theorem eEndC_eval {Γ : List Ty} (b : Bool) (sh sl ah al f Uh Ul Ch Cl Wh Wl Th Tl th tl u j i : Exp Γ .f64) (ρ : Env Γ) :
    ⟪eEndC b sh sl ah al f Uh Ul Ch Cl Wh Wl Th Tl th tl u j i⟫ = (eEnd b (⟪sh⟫, ⟪sl⟫) ⟨(⟪ah⟫, ⟪al⟫), ⟪f⟫, (⟪Uh⟫, ⟪Ul⟫), (⟪Ch⟫, ⟪Cl⟫)⟩ (⟪Wh⟫, ⟪Wl⟫) (⟪Th⟫, ⟪Tl⟫) (⟪th⟫, ⟪tl⟫) ⟪u⟫ ⟪j⟫ ⟪i⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (eEndB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `fastTA`. -/
def fastTTB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["Wh", "Wl"]) (pMulC b (v# 7) (v# 6) (v# 7) (v# 6)) <|
  .let_ "Q" (.mul64 (v# 24) (v# 24)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 16) (v# 15) (v# 14) (v# 13)) <|
  .unpack (ts := [.f64, .f64]) (names := ["xh", "xl"]) (tTermC b (v# 26) (v# 25) (v# 24) (v# 23) (v# 2) (mulEIR b (v# 27) (v# 27) (v# 2)) (v# 18) (v# 17) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Rh", "Rl"]) (pSqrtC b (v# 12) (v# 11)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 8) (v# 7) (.neg64 (v# 24)) (.neg64 (v# 23))) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (tTermC b (v# 32) (v# 31) (v# 3) (v# 2) (v# 1) (v# 0) (v# 14) (v# 13) (v# 12) (v# 11)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pAd2C (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .tcons (v# 14) (.tcons (v# 13) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc fastTTB]
def fastTTC {Γ : List Ty} (b : Bool) (k sh sl ch cl ah al bh bl Uh Ul Vh Vl Ch Cl Ah Al Dh Dl Mh Ml Yh Yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "sh", "sl", "ch", "cl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl", "Ah", "Al", "Dh", "Dl", "Mh", "Ml", "Yh", "Yl"]) (nm b "ell_terms") .hot (fastTTB b) (.tcons k (.tcons sh (.tcons sl (.tcons ch (.tcons cl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl (.tcons Ah (.tcons Al (.tcons Dh (.tcons Dl (.tcons Mh (.tcons Ml (.tcons Yh (.tcons Yl .tnil)))))))))))))))))))))))

theorem fastTTB_eval (b : Bool) (k sh sl ch cl ah al bh bl Uh Ul Vh Vl Ch Cl Ah Al Dh Dl Mh Ml Yh Yl : Binary64) :
    (fastTTB b).evalP rwPool (.cons Yl (.cons Yh (.cons Ml (.cons Mh (.cons Dl (.cons Dh (.cons Al (.cons Ah (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons cl (.cons ch (.cons sl (.cons sh (.cons k .nil))))))))))))))))))))))) = ((fastTA b k (sh, sl) (ch, cl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩ (Ah, Al) (Dh, Dl) (Mh, Ml) (Yh, Yl)).1.1, (fastTA b k (sh, sl) (ch, cl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩ (Ah, Al) (Dh, Dl) (Mh, Ml) (Yh, Yl)).1.2, (fastTA b k (sh, sl) (ch, cl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩ (Ah, Al) (Dh, Dl) (Mh, Ml) (Yh, Yl)).2.1, (fastTA b k (sh, sl) (ch, cl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩ (Ah, Al) (Dh, Dl) (Mh, Ml) (Yh, Yl)).2.2, ()) := by
  ir_eval [fastTTB, pMulC_eval, pAd2C_eval, pSqrtC_eval, tTermC_eval]

theorem fastTTC_eval {Γ : List Ty} (b : Bool) (k sh sl ch cl ah al bh bl Uh Ul Vh Vl Ch Cl Ah Al Dh Dl Mh Ml Yh Yl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fastTTC b k sh sl ch cl ah al bh bl Uh Ul Vh Vl Ch Cl Ah Al Dh Dl Mh Ml Yh Yl⟫ = ((fastTA b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩ (⟪Ah⟫, ⟪Al⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪Mh⟫, ⟪Ml⟫) (⟪Yh⟫, ⟪Yl⟫)).1.1, (fastTA b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩ (⟪Ah⟫, ⟪Al⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪Mh⟫, ⟪Ml⟫) (⟪Yh⟫, ⟪Yl⟫)).1.2, (fastTA b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩ (⟪Ah⟫, ⟪Al⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪Mh⟫, ⟪Ml⟫) (⟪Yh⟫, ⟪Yl⟫)).2.1, (fastTA b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩ (⟪Ah⟫, ⟪Al⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪Mh⟫, ⟪Ml⟫) (⟪Yh⟫, ⟪Yl⟫)).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (fastTTB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.F64
