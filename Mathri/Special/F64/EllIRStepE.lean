/-
The program of the incomplete elliptic integrals in binary64, part 5: the steps of the slow path of `E`, each a body `…B`
with its value `…B_eval` and a call `…C` (`Mathri.Special.F64.EllIR`).
-/
module

public import Mathri.Special.F64.EllIRStepW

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

/-- `slowW`. -/
def slowWB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "Six steps in pairs, with the sums that E takes from them.") <|
  .let_ "Q" (.mul64 (v# 14) (v# 14)) <|
  .let_ "q0" (mulEIR b (v# 15) (v# 15) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pOneSubC b (v# 16)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Wh", "Wl"]) (pHalfC (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a1h", "a1l", "b1h", "b1l", "U1h", "U1l", "V1h", "V1l", "C1h", "C1l", "D1h", "D1l", "T1h", "T1l", "W1h", "W1l", "u1"]) (eStepC b (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (.f64 0x0) (.f64 0x0) (v# 1) (v# 0) (.f64 0x3ff0000000000000)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a2h", "a2l", "b2h", "b2l", "U2h", "U2l", "V2h", "V2l", "C2h", "C2l", "D2h", "D2l", "T2h", "T2l", "W2h", "W2l", "u2"]) (eStepC b (v# 38) (v# 37) (v# 36) (v# 35) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a3h", "a3l", "b3h", "b3l", "U3h", "U3l", "V3h", "V3l", "C3h", "C3l", "D3h", "D3l", "T3h", "T3l", "W3h", "W3l", "u3"]) (eStepC b (v# 55) (v# 54) (v# 53) (v# 52) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  slowWT b

@[inherit_doc slowWB]
def slowWC {Γ : List Ty} (b : Bool) (k sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "sh", "sl", "zh", "zl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (nm b "ell_six_e") .hot (slowWB b) (.tcons k (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl .tnil)))))))))))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem slowWB_eval (b : Bool) (k sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Binary64) :
    (slowWB b).evalP rwPool (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons zl (.cons zh (.cons sl (.cons sh (.cons k .nil))))))))))))))) = ((slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.a.1, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.a.2, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.f, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.U.1, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.U.2, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.C.1, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).1.C.2, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).2.1.1, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).2.1.2, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).2.2.1, (slowW b k (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩).2.2.2, ()) := by
  simp only [slowW, eStart, pSqD, tAcc_eq]
  unfold slowWB
  refine (note_ev _ _).trans ?_
  refine (let_ev _ _ _ (v := (k * k)) (by exact rfl)).trans ?_
  generalize (k * k) = v1
  refine (let_ev _ _ _ (v := (mulE b k k v1)) (mulEIR_eval ..)).trans ?_
  generalize (mulE b k k v1) = v2
  refine unpack2_ev (show _ = tP (pOneSub b k) from pOneSubC_eval b _ _) ?_
  generalize pOneSub b k = q3
  refine unpack2_ev (show _ = tP (pAd2 (d64 0x3ff0000000000000, d64 0x0) q3) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 (d64 0x3ff0000000000000, d64 0x0) q3 = q4
  refine unpack2_ev (show _ = tP (pHalf q4) from pHalfC_eval _ _ _) ?_
  generalize pHalf q4 = q5
  refine unpack17_ev (show _ = tV (eStep b (sh, sl) (zh, zl) ⟨⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩, (v1, v2), (d64 0x0, d64 0x0), q5, d64 0x3ff0000000000000⟩) from eStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize eStep b (sh, sl) (zh, zl) ⟨⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩, (v1, v2), (d64 0x0, d64 0x0), q5, d64 0x3ff0000000000000⟩ = q6
  refine unpack17_ev (show _ = tV (eStep b (sh, sl) (zh, zl) q6) from eStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize eStep b (sh, sl) (zh, zl) q6 = q7
  refine unpack17_ev (show _ = tV (eStep b (sh, sl) (zh, zl) q7) from eStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize eStep b (sh, sl) (zh, zl) q7 = q8
  exact slowWT_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem slowWC_eval {Γ : List Ty} (b : Bool) (k sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪slowWC b k sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl⟫ = ((slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.a.1, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.a.2, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.f, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.U.1, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.U.2, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.C.1, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).1.C.2, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).2.1.1, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).2.1.2, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).2.2.1, (slowW b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩).2.2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (slowWB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.F64
