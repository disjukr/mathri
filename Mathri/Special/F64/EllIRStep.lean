/-
The program of the incomplete elliptic integrals in binary64, part 4: the steps of the slow path, each a body `…B`
with its value `…B_eval` and a call `…C` (`Mathri.Special.F64.EllIR`).
-/
module

public import Mathri.Special.F64.EllIRArg

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.Ci.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/- The functions of the bindings stay closed from here on. -/
attribute [local irreducible] pMul pAd2 pDiv pSqrt gMeanA pOneSub pNorm gStart gStep endS tAccA eStep slowL slowS slowW argF redZ scP tHalf at8 thP
  sTh fEnd eEnd fastT atPair fTh fastTT fastTA lnPair

/-- `eStep`, out of line without FMA. -/
def eStepB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "A step of Gauss's transformation with what E takes from it: D = a^2 - b^2, T the sum of the sine terms, W that of the D.") <|
  .unpack (ts := [.f64, .f64]) (names := ["Rh", "Rl"]) (tAccC b (v# 20) (v# 19) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "Bh", "Bl", "Mh", "Ml", "Nh", "Nl", "Oh", "Ol"]) (gStepC b (v# 22) (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulC b (v# 9) (v# 8) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 30) (v# 29) (v# 28) (v# 27)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Eh", "El"]) (pAd2C (v# 3) (v# 2) (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Xh", "Xl"]) (pAd2C (v# 20) (v# 19) (.neg64 (.mul64 (v# 18) (v# 1))) (.neg64 (.mul64 (v# 18) (v# 0)))) <|
  .tcons (v# 17) (.tcons (v# 16) (.tcons (v# 15) (.tcons (v# 14) (.tcons (v# 13) (.tcons (v# 12) (.tcons (v# 11) (.tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 19) (.tcons (v# 18) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.add64 (v# 20) (v# 20)) .tnil))))))))))))))))

@[inherit_doc eStepB]
def eStepC {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl Wh Wl u : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "zh", "zl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl", "Dh", "Dl", "Th", "Tl", "Wh", "Wl", "u"]) (nm b "ell_step_e") (if b then .hot else .cold) (eStepB b) (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl (.tcons Dh (.tcons Dl (.tcons Th (.tcons Tl (.tcons Wh (.tcons Wl (.tcons u .tnil)))))))))))))))))))))

theorem eStepB_eval (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl Wh Wl u : Binary64) :
    (eStepB b).evalP rwPool (.cons u (.cons Wl (.cons Wh (.cons Tl (.cons Th (.cons Dl (.cons Dh (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons zl (.cons zh (.cons sl (.cons sh .nil))))))))))))))))))))) = tV (eStep b (sh, sl) (zh, zl) ⟨⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩, (Dh, Dl), (Th, Tl), (Wh, Wl), u⟩) := by
  simp only [eStep, tAcc_eq, pScl, dSq, pNeg]
  unfold eStepB
  refine (note_ev _ _).trans ?_
  refine unpack2_ev (show _ = tP (tAccA b (sh, sl) (Uh, Ul) (Vh, Vl) (Ch, Cl) (Dh, Dl) (Th, Tl) u) from tAccC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize tAccA b (sh, sl) (Uh, Ul) (Vh, Vl) (Ch, Cl) (Dh, Dl) (Th, Tl) u = q1
  refine unpack10_ev (show _ = tG (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩) from gStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩ = q2
  refine unpack2_ev (show _ = tP (pMul b q2.a q2.a) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b q2.a q2.a = q3
  refine unpack2_ev (show _ = tP (pMul b (ah, al) (bh, bl)) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (ah, al) (bh, bl) = q4
  refine unpack2_ev (show _ = tP (pAd2 q3 ((-q4.1), (-q4.2))) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 q3 ((-q4.1), (-q4.2)) = q5
  refine unpack2_ev (show _ = tP (pAd2 (Wh, Wl) ((-(u * q5.1)), (-(u * q5.2)))) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 (Wh, Wl) ((-(u * q5.1)), (-(u * q5.2))) = q6
  rfl

theorem eStepC_eval {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl Wh Wl u : Exp Γ .f64) (ρ : Env Γ) :
    ⟪eStepC b sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl Wh Wl u⟫ = tV (eStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩, (⟪Dh⟫, ⟪Dl⟫), (⟪Th⟫, ⟪Tl⟫), (⟪Wh⟫, ⟪Wl⟫), ⟪u⟫⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (eStepB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `slowS`. -/
def slowSB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "Six steps in pairs.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a1h", "a1l", "b1h", "b1l", "U1h", "U1l", "V1h", "V1l", "C1h", "C1l"]) (gStepC b (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a2h", "a2l", "b2h", "b2l", "U2h", "U2l", "V2h", "V2l", "C2h", "C2l"]) (gStepC b (v# 23) (v# 22) (v# 21) (v# 20) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a3h", "a3l", "b3h", "b3l", "U3h", "U3l", "V3h", "V3l", "C3h", "C3l"]) (gStepC b (v# 33) (v# 32) (v# 31) (v# 30) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a4h", "a4l", "b4h", "b4l", "U4h", "U4l", "V4h", "V4l", "C4h", "C4l"]) (gStepC b (v# 43) (v# 42) (v# 41) (v# 40) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a5h", "a5l", "b5h", "b5l", "U5h", "U5l", "V5h", "V5l", "C5h", "C5l"]) (gStepC b (v# 53) (v# 52) (v# 51) (v# 50) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "f", "Mh", "Ml", "Eh", "El"]) (slowLC b (v# 63) (v# 62) (v# 61) (v# 60) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))

@[inherit_doc slowSB]
def slowSC {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "zh", "zl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (nm b "ell_six") .hot (slowSB b) (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl .tnil))))))))))))))

set_option maxRecDepth 8000 in
theorem slowSB_eval (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Binary64) :
    (slowSB b).evalP rwPool (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons zl (.cons zh (.cons sl (.cons sh .nil)))))))))))))) = tN (slowS b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩) := by
  simp only [slowS]
  unfold slowSB
  refine (note_ev _ _).trans ?_
  refine unpack10_ev (show _ = tG (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩) from gStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩ = q1
  refine unpack10_ev (show _ = tG (gStep b (sh, sl) (zh, zl) q1) from gStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize gStep b (sh, sl) (zh, zl) q1 = q2
  refine unpack10_ev (show _ = tG (gStep b (sh, sl) (zh, zl) q2) from gStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize gStep b (sh, sl) (zh, zl) q2 = q3
  refine unpack10_ev (show _ = tG (gStep b (sh, sl) (zh, zl) q3) from gStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize gStep b (sh, sl) (zh, zl) q3 = q4
  refine unpack10_ev (show _ = tG (gStep b (sh, sl) (zh, zl) q4) from gStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize gStep b (sh, sl) (zh, zl) q4 = q5
  refine unpack7_ev (show _ = tN (slowL b (sh, sl) (zh, zl) q5) from slowLC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize slowL b (sh, sl) (zh, zl) q5 = q6
  rfl

theorem slowSC_eval {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪slowSC b sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl⟫ = tN (slowS b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (slowSB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.F64
