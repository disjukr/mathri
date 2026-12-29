/-
The program of the binary64 `comp_ellint_3`, part 1: the steps and the end of the arithmetic-geometric mean
(`Mathri.Special.CompEllint3.F64.Step`), each a body `…B` with its value `…B_eval` and a call `…C`.
-/
module

public import Mathri.Special.CompEllint3.F64.Step
public import Mathri.Special.F64.EllIRFast

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm bw ofW wSgn)

/-- The values of a state as those of a tuple. -/
abbrev tC (s : CVars) : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote :=
  (s.a.1, s.a.2, s.b.1, s.b.2, s.P.1, s.P.2, s.A.1, s.A.2, s.W.1, s.W.2, ())

/-- The value of a body: the values of its calls, then both sides are the same. -/
macro "cel_eval" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ts,*, tP, tC, mulEIR_eval, pFmIR_eval, Exp.evalP, Env.pushT, List.reverseAux, Env.get]; rfl))

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `cjStep`. -/
def cjStepB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "A step: a, b -> (a + b)/2, sqrt(a b); with g = a b/P: P -> (P + g)/2, A -> (A + W/P)/2, W -> (A g + W)/2, all in pairs.") <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pDivC b (v# 1) (v# 0) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pDivC b (v# 5) (v# 4) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 9) (v# 8) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["xh", "xl"]) (pMeanC (v# 17) (v# 16) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (pSqrtC b (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pMeanC (v# 17) (v# 16) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMeanC (v# 17) (v# 16) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMeanC (v# 9) (v# 8) (v# 17) (v# 16)) <|
  .tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

@[inherit_doc cjStepB]
def cjStepC {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl", "Ph", "Pl", "Ah", "Al", "Wh", "Wl"]) (nm b "cel_step") .hot (cjStepB b) (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Ph (.tcons Pl (.tcons Ah (.tcons Al (.tcons Wh (.tcons Wl .tnil))))))))))

theorem cjStepB_eval (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Binary64) :
    (cjStepB b).evalP rwPool (.cons Wl (.cons Wh (.cons Al (.cons Ah (.cons Pl (.cons Ph (.cons bl (.cons bh (.cons al (.cons ah .nil)))))))))) = tC (cjStep b ⟨(ah, al), (bh, bl), (Ph, Pl), (Ah, Al), (Wh, Wl)⟩) := by
  cel_eval [cjStepB, pMeanC_eval, pMulC_eval, pDivC_eval, pSqrtC_eval]

theorem cjStepC_eval {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cjStepC b ah al bh bl Ph Pl Ah Al Wh Wl⟫ = tC (cjStep b ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Ph⟫, ⟪Pl⟫), (⟪Ah⟫, ⟪Al⟫), (⟪Wh⟫, ⟪Wl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (cjStepB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `cjD`. -/
def cjDB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "What the next steps add to A, in doubles: with E = W - P A, E/(2P) + E'/(2P') + E''/(a'' + P'').") <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulC b (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .let_ "E" (.add64 (.sub64 (v# 3) (v# 1)) (.sub64 (v# 2) (v# 0))) <|
  .let_ "i" (.div64 (.f64 0x3ff0000000000000) (v# 8)) <|
  .let_ "g" (.mul64 (.mul64 (v# 13) (v# 11)) (v# 0)) <|
  .let_ "F" (.mul64 (.mul64 (v# 2) (.f64 0x3fd0000000000000)) (pFmIR b (.neg64 (v# 0)) (v# 1) (.f64 0x3ff0000000000000))) <|
  .let_ "R" (.mul64 (.f64 0x3fe0000000000000) (.add64 (v# 11) (v# 1))) <|
  .let_ "x" (.mul64 (.f64 0x3fe0000000000000) (.add64 (v# 16) (v# 14))) <|
  .let_ "y" (.mul64 (.f64 0x3fe0000000000000) (.sub64 (v# 17) (v# 15))) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "j" (.div64 (.f64 0x3ff0000000000000) (v# 3)) <|
  .let_ "h" (.mul64 (pFmIR b (v# 3) (v# 3) (.neg64 (.mul64 (.f64 0x3fe0000000000000) (v# 1)))) (v# 0)) <|
  .let_ "e" (.mul64 (.mul64 (v# 6) (.f64 0x3fd0000000000000)) (pFmIR b (.neg64 (v# 0)) (v# 1) (.f64 0x3ff0000000000000))) <|
  .let_ "S" (.mul64 (.f64 0x3fe0000000000000) (.add64 (v# 6) (v# 1))) <|
  pFmIR b (.mul64 (.f64 0x3fe0000000000000) (v# 11)) (v# 10) (pFmIR b (.mul64 (.f64 0x3fe0000000000000) (v# 8)) (v# 3) (.div64 (v# 1) (.add64 (pFmIR b (v# 4) (.mul64 (v# 10) (.f64 0xbfd0000000000000)) (v# 6)) (v# 0))))

@[inherit_doc cjDB]
def cjDC {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl", "Ph", "Pl", "Ah", "Al", "Wh", "Wl"]) (nm b "cel_rest") .hot (cjDB b) (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Ph (.tcons Pl (.tcons Ah (.tcons Al (.tcons Wh (.tcons Wl .tnil))))))))))

theorem cjDB_eval (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Binary64) :
    (cjDB b).evalP rwPool (.cons Wl (.cons Wh (.cons Al (.cons Ah (.cons Pl (.cons Ph (.cons bl (.cons bh (.cons al (.cons ah .nil)))))))))) = (cjD b ⟨(ah, al), (bh, bl), (Ph, Pl), (Ah, Al), (Wh, Wl)⟩) := by
  cel_eval [cjDB, pMulC_eval]

theorem cjDC_eval {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cjDC b ah al bh bl Ph Pl Ah Al Wh Wl⟫ = (cjD b ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Ph⟫, ⟪Pl⟫), (⟪Ah⟫, ⟪Al⟫), (⟪Wh⟫, ⟪Wl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (cjDB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `cjK`. -/
def cjKB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(pi/2)/agm(a, b), with x = (a + b)/2, by the series in m = (1 - b'^2/x^2) for the next b'.") <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pDivC b (.f64 0x3ff921fb54442d18) (.f64 0x3c91a62633145c07) (v# 1) (v# 0)) <|
  .let_ "v" (.mul64 (endFC (v# 7) (v# 6) (v# 5) (v# 4)) (v# 1)) <|
  .let_ "m" (.mul64 (v# 0) (.mul64 (v# 0) (.f64 0x3fd9f02f6222c720))) <|
  pF2C (v# 3) (pFmIR b (v# 3) (.mul64 (v# 0) (p0C b (v# 0))) (v# 2))

@[inherit_doc cjKB]
def cjKC {Γ : List Ty} (b : Bool) (ah al bh bl xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl", "xh", "xl"]) (nm b "cel_k") .hot (cjKB b) (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons xh (.tcons xl .tnil))))))

theorem cjKB_eval (b : Bool) (ah al bh bl xh xl : Binary64) :
    (cjKB b).evalP rwPool (.cons xl (.cons xh (.cons bl (.cons bh (.cons al (.cons ah .nil)))))) = tP (cjK b (ah, al) (bh, bl) (xh, xl)) := by
  cel_eval [cjKB, pF2C_eval, endFC_eval, pDivC_eval, p0C_eval]

theorem cjKC_eval {Γ : List Ty} (b : Bool) (ah al bh bl xh xl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cjKC b ah al bh bl xh xl⟫ = tP (cjK b (⟪ah⟫, ⟪al⟫) (⟪bh⟫, ⟪bl⟫) (⟪xh⟫, ⟪xl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (cjKB_eval b _ _ _ _ _ _)

/-- `cjTail`. -/
def cjTailB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["xh", "xl", "yh", "yl", "zh", "zl", "uh", "ul", "vh", "vl"]) (cjStepC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pF2C (v# 3) (.add64 (v# 2) (cjDC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)))) <|
  .unpack (ts := [.f64, .f64]) (names := ["kh", "kl"]) (cjKC b (v# 21) (v# 20) (v# 19) (v# 18) (v# 11) (v# 10)) <|
  pMulC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc cjTailB]
def cjTailC {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl", "Ph", "Pl", "Ah", "Al", "Wh", "Wl"]) (nm b "cel_tail") .hot (cjTailB b) (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Ph (.tcons Pl (.tcons Ah (.tcons Al (.tcons Wh (.tcons Wl .tnil))))))))))

theorem cjTailB_eval (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Binary64) :
    (cjTailB b).evalP rwPool (.cons Wl (.cons Wh (.cons Al (.cons Ah (.cons Pl (.cons Ph (.cons bl (.cons bh (.cons al (.cons ah .nil)))))))))) = tP (cjTail b ⟨(ah, al), (bh, bl), (Ph, Pl), (Ah, Al), (Wh, Wl)⟩) := by
  cel_eval [cjTailB, pF2C_eval, pMulC_eval, cjStepC_eval, cjDC_eval, cjKC_eval]

theorem cjTailC_eval {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cjTailC b ah al bh bl Ph Pl Ah Al Wh Wl⟫ = tP (cjTail b ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Ph⟫, ⟪Pl⟫), (⟪Ah⟫, ⟪Al⟫), (⟪Wh⟫, ⟪Wl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (cjTailB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `cjStep`, out of line. -/
def cjOutB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  cjStepC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc cjOutB]
def cjOutC {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl", "Ph", "Pl", "Ah", "Al", "Wh", "Wl"]) (nm b "cel_step_out") .cold (cjOutB b) (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Ph (.tcons Pl (.tcons Ah (.tcons Al (.tcons Wh (.tcons Wl .tnil))))))))))

theorem cjOutB_eval (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Binary64) :
    (cjOutB b).evalP rwPool (.cons Wl (.cons Wh (.cons Al (.cons Ah (.cons Pl (.cons Ph (.cons bl (.cons bh (.cons al (.cons ah .nil)))))))))) = tC (cjStep b ⟨(ah, al), (bh, bl), (Ph, Pl), (Ah, Al), (Wh, Wl)⟩) := by
  simp only [cjOutB, cjStepC_eval, Exp.evalP, Env.get]

theorem cjOutC_eval {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cjOutC b ah al bh bl Ph Pl Ah Al Wh Wl⟫ = tC (cjStep b ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Ph⟫, ⟪Pl⟫), (⟪Ah⟫, ⟪Al⟫), (⟪Wh⟫, ⟪Wl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (cjOutB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `cjSix`. -/
def cjSixB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a1h", "a1l", "b1h", "b1l", "P1h", "P1l", "A1h", "A1l", "W1h", "W1l"]) (cjOutC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a2h", "a2l", "b2h", "b2l", "P2h", "P2l", "A2h", "A2l", "W2h", "W2l"]) (cjOutC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a3h", "a3l", "b3h", "b3l", "P3h", "P3l", "A3h", "A3l", "W3h", "W3l"]) (cjOutC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a4h", "a4l", "b4h", "b4l", "P4h", "P4l", "A4h", "A4l", "W4h", "W4l"]) (cjOutC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  cjTailC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc cjSixB]
def cjSixC {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl", "Ph", "Pl", "Ah", "Al", "Wh", "Wl"]) (nm b "cel_tail6") .cold (cjSixB b) (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Ph (.tcons Pl (.tcons Ah (.tcons Al (.tcons Wh (.tcons Wl .tnil))))))))))

theorem cjSixB_eval (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Binary64) :
    (cjSixB b).evalP rwPool (.cons Wl (.cons Wh (.cons Al (.cons Ah (.cons Pl (.cons Ph (.cons bl (.cons bh (.cons al (.cons ah .nil)))))))))) = tP (cjSix b ⟨(ah, al), (bh, bl), (Ph, Pl), (Ah, Al), (Wh, Wl)⟩) := by
  cel_eval [cjSixB, cjTailC_eval, cjOutC_eval]

theorem cjSixC_eval {Γ : List Ty} (b : Bool) (ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cjSixC b ah al bh bl Ph Pl Ah Al Wh Wl⟫ = tP (cjSix b ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Ph⟫, ⟪Pl⟫), (⟪Ah⟫, ⟪Al⟫), (⟪Wh⟫, ⟪Wl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (cjSixB_eval b _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.CompEllint3.F64
