/-
The program of the incomplete elliptic integrals in binary64, part 7: `E` on its paths, each a body `…B`
with its value `…B_eval` and a call `…C` (`Mathri.Special.F64.EllIR`).
-/
module

public import Mathri.Special.F64.EllIRStepE
public import Mathri.Special.F64.EllE1Fast
public import Mathri.Special.F64.EllE1Slow
public import Mathri.Special.F64.EllOneE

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

/-- `slowE`. -/
def slowEB (b : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "The steps, then the angle from its tangent with n*pi and the end of ell_end_e.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "j", "yh", "yl"]) (argZC b (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["zh", "zl", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (gStartC b (v# 8) (v# 6) (v# 5) (v# 4) (v# 3)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "f", "Mh", "Ml", "Eh", "El", "Xh", "Xl", "Rh", "Rl"]) (slowWC b (v# 18) (v# 16) (v# 15) (v# 9) (v# 8) (.f64 0x3ff0000000000000) (.f64 0x0) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (thPC b (v# 27) (v# 26) (v# 10) (v# 9) (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (scPC (v# 30)) <|
  .let_ "i" (.mul64 (v# 27) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (sThC (.mul64 (v# 33) (v# 2)) (v# 2) (v# 0) (v# 27) (v# 26) (v# 4) (v# 3)) <|
  eEndC b (v# 34) (v# 33) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 1) (v# 0) (.f64 0x4050000000000000) (v# 2) (v# 3)

@[inherit_doc slowEB]
def slowEC {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ell_slow_e") .hot (slowEB b) (.tcons k (.tcons x .tnil))

set_option maxRecDepth 8000 in
theorem slowEB_eval (b : Bool) (k x : Binary64) :
    (slowEB b).evalP rwPool (.cons x (.cons k .nil)) = (slowE b k x) := by
  simp only [slowE]
  unfold slowEB
  refine (note_ev _ _).trans ?_
  refine unpack7_ev (show _ = ((argF b x).1.1, (argF b x).1.2, (argF b x).2.1.1, (argF b x).2.1.2, (argF b x).2.2, (redZ b x).1, (redZ b x).2, ()) from argZC_eval b _ _) ?_
  generalize argF b x = q1
  generalize redZ b x = q1x
  refine unpack10_ev (show _ = ((gStart b k q1.1 q1.2.1).1.1, (gStart b k q1.1 q1.2.1).1.2, (gStart b k q1.1 q1.2.1).2.b.1, (gStart b k q1.1 q1.2.1).2.b.2, (gStart b k q1.1 q1.2.1).2.U.1, (gStart b k q1.1 q1.2.1).2.U.2, (gStart b k q1.1 q1.2.1).2.V.1, (gStart b k q1.1 q1.2.1).2.V.2, (gStart b k q1.1 q1.2.1).2.C2.1, (gStart b k q1.1 q1.2.1).2.C2.2, ()) from gStartC_eval b _ _ _ _ _ _) ?_
  have hq2 : (gStart b k q1.1 q1.2.1).2.a = (d64 0x3ff0000000000000, d64 0x0) := by with_unfolding_all rfl
  generalize gStart b k q1.1 q1.2.1 = q2 at *
  obtain ⟨q2z, ⟨q2a, q2b, q2U, q2V, q2C⟩⟩ := q2
  dsimp only at hq2 ⊢
  subst hq2
  refine unpack11_ev (show _ = ((slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.a.1, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.a.2, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.f, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.U.1, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.U.2, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.C.1, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).1.C.2, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).2.1.1, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).2.1.2, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).2.2.1, (slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).2.2.2, ()) from slowWC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize slowW b k q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ = q3
  refine unpack2_ev (show _ = tP (thP b q1.1 q3.1.a q3.1.U q3.1.C) from thPC_eval b _ _ _ _ _ _ _ _ _) ?_
  generalize thP b q1.1 q3.1.a q3.1.U q3.1.C = q4
  refine unpack2_ev (show _ = tP (scP x) from scPC_eval _ _) ?_
  generalize scP x = q5
  refine (let_ev _ _ _ (v := (q1.2.2 * q5.1)) (by exact rfl)).trans ?_
  generalize (q1.2.2 * q5.1) = v6
  refine unpack2_ev (show _ = tP (sTh (x * q5.1) q5.1 v6 q1x q4) from sThC_eval _ _ _ _ _ _ _ _) ?_
  generalize sTh (x * q5.1) q5.1 v6 q1x q4 = q7
  exact eEndC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem slowEC_eval {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪slowEC b k x⟫ = (slowE b ⟪k⟫ ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (slowEB_eval b _ _)

/-- `eOne`. -/
def eOneB (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "k = 1: E = 2/pi*(n*pi + j*t) with t = pi/2*s.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "j", "yh", "yl"]) (argZC b (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (scPC (v# 7)) <|
  .let_ "i" (.mul64 (v# 4) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (.f64 0x3ff921fb54442d18) (.f64 0x3c91a62633145c07) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (sThC (.mul64 (v# 12) (v# 4)) (v# 4) (v# 2) (v# 6) (v# 5) (v# 1) (v# 0)) <|
  .let_ "P" (.mul64 (v# 1) (.f64 0x3fe45f306dc9c883)) <|
  .let_ "e" (mulEIR b (v# 2) (.f64 0x3fe45f306dc9c883) (v# 0)) <|
  .let_ "u" (pFmIR b (v# 3) (.f64 0xbc86b01ec5417056) (.mul64 (v# 2) (.add64 (.f64 0x3fe45f306dc9c883) (.f64 0xbc86b01ec5417056)))) <|
  .mul64 (.add64 (v# 2) (.add64 (v# 1) (v# 0))) (v# 8)

@[inherit_doc eOneB]
def eOneC {Γ : List Ty} (b : Bool) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "ell_one_e") .hot (eOneB b) (.tcons x .tnil)

theorem eOneB_eval (b : Bool) (x : Binary64) :
    (eOneB b).evalP rwPool (.cons x .nil) = (eOne b x) := by
  simp only [eOne, pPio2, pTopi]
  unfold eOneB
  refine (note_ev _ _).trans ?_
  refine unpack7_ev (show _ = ((argF b x).1.1, (argF b x).1.2, (argF b x).2.1.1, (argF b x).2.1.2, (argF b x).2.2, (redZ b x).1, (redZ b x).2, ()) from argZC_eval b _ _) ?_
  generalize argF b x = q1
  generalize redZ b x = q1x
  refine unpack2_ev (show _ = tP (scP x) from scPC_eval _ _) ?_
  generalize scP x = q2
  refine (let_ev _ _ _ (v := (q1.2.2 * q2.1)) (by exact rfl)).trans ?_
  generalize (q1.2.2 * q2.1) = v3
  refine unpack2_ev (show _ = tP (pMul b (d64 0x3ff921fb54442d18, d64 0x3c91a62633145c07) q1.1) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (d64 0x3ff921fb54442d18, d64 0x3c91a62633145c07) q1.1 = q4
  refine unpack2_ev (show _ = tP (sTh (x * q2.1) q2.1 v3 q1x q4) from sThC_eval _ _ _ _ _ _ _ _) ?_
  generalize sTh (x * q2.1) q2.1 v3 q1x q4 = q5
  refine (let_ev _ _ _ (v := (q5.1 * d64 0x3fe45f306dc9c883)) (by exact rfl)).trans ?_
  generalize (q5.1 * d64 0x3fe45f306dc9c883) = v6
  refine (let_ev _ _ _ (v := (mulE b q5.1 (d64 0x3fe45f306dc9c883) v6)) (mulEIR_eval ..)).trans ?_
  generalize (mulE b q5.1 (d64 0x3fe45f306dc9c883) v6) = v7
  refine (let_ev _ _ _ (v := (pFm b q5.1 (d64 0xbc86b01ec5417056) (q5.2 * (d64 0x3fe45f306dc9c883 + d64 0xbc86b01ec5417056)))) (pFmIR_eval ..)).trans ?_
  generalize (pFm b q5.1 (d64 0xbc86b01ec5417056) (q5.2 * (d64 0x3fe45f306dc9c883 + d64 0xbc86b01ec5417056))) = v8
  rfl

theorem eOneC_eval {Γ : List Ty} (b : Bool) (x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪eOneC b x⟫ = (eOne b ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (eOneB_eval b _)

/-- `fastE`. -/
def fastEB (b : Bool) : Exp [.f64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "j"]) (argFC b (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["zh", "zl", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (gStartC b (v# 6) (v# 4) (v# 3) (v# 2) (v# 1)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "f", "Mh", "Ml", "Eh", "El", "Nh", "Nl", "Dh", "Dl", "Oh", "Ol"]) (fastPC b (v# 14) (v# 13) (v# 9) (v# 8) (.f64 0x3ff0000000000000) (.f64 0x0) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["Wh", "Wl", "Th", "Tl"]) (fastTTC b (v# 29) (v# 27) (v# 26) (v# 25) (v# 24) (.f64 0x3ff0000000000000) (.f64 0x0) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (fastTC b (v# 31) (v# 30) (v# 26) (v# 25) (v# 29) (v# 28) (v# 16) (v# 15) (v# 13) (v# 12) (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (atPairC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (scPC (v# 36)) <|
  .let_ "i" (.mul64 (v# 33) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (fThC (.mul64 (v# 39) (v# 2)) (v# 0) (v# 4) (v# 3)) <|
  eEndC b (v# 40) (v# 39) (v# 25) (v# 24) (v# 23) (v# 22) (v# 21) (v# 20) (v# 19) (v# 12) (v# 11) (v# 10) (v# 9) (v# 1) (v# 0) (.f64 0x4010000000000000) (v# 2) (v# 3)

@[inherit_doc fastEB]
def fastEC {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ell_fast_e") .hot (fastEB b) (.tcons k (.tcons x .tnil))

set_option maxRecDepth 8000 in
theorem fastEB_eval (b : Bool) (k x : Binary64) :
    (fastEB b).evalP rwPool (.cons x (.cons k .nil)) = (fastE b k x) := by
  simp only [fastE, ← fastTA_eq]
  unfold fastEB
  refine unpack5_ev (show _ = ((argF b x).1.1, (argF b x).1.2, (argF b x).2.1.1, (argF b x).2.1.2, (argF b x).2.2, ()) from argFC_eval b _ _) ?_
  generalize argF b x = q1
  refine unpack10_ev (show _ = ((gStart b k q1.1 q1.2.1).1.1, (gStart b k q1.1 q1.2.1).1.2, (gStart b k q1.1 q1.2.1).2.b.1, (gStart b k q1.1 q1.2.1).2.b.2, (gStart b k q1.1 q1.2.1).2.U.1, (gStart b k q1.1 q1.2.1).2.U.2, (gStart b k q1.1 q1.2.1).2.V.1, (gStart b k q1.1 q1.2.1).2.V.2, (gStart b k q1.1 q1.2.1).2.C2.1, (gStart b k q1.1 q1.2.1).2.C2.2, ()) from gStartC_eval b _ _ _ _ _ _) ?_
  have hq2 : (gStart b k q1.1 q1.2.1).2.a = (d64 0x3ff0000000000000, d64 0x0) := by with_unfolding_all rfl
  generalize gStart b k q1.1 q1.2.1 = q2 at *
  obtain ⟨q2z, ⟨q2a, q2b, q2U, q2V, q2C⟩⟩ := q2
  dsimp only at hq2 ⊢
  subst hq2
  refine unpack13_ev (show _ = ((endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).a.1, (endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).a.2, (endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).f, (endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).U.1, (endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).U.2, (endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).C.1, (endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).C.2, (gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).a.1, (gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).a.2, (gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).C2.1, (gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).C2.2, (gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).U.1, (gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩).U.2, ()) from fastPC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize endS b q1.1 q2z q2b ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ = q3
  generalize gStep b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ = q3x
  refine unpack4_ev (show _ = ((fastTA b k q1.1 q1.2.1 ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ q3x.a q3x.C2 q3x.U q3.U).1.1, (fastTA b k q1.1 q1.2.1 ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ q3x.a q3x.C2 q3x.U q3.U).1.2, (fastTA b k q1.1 q1.2.1 ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ q3x.a q3x.C2 q3x.U q3.U).2.1, (fastTA b k q1.1 q1.2.1 ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ q3x.a q3x.C2 q3x.U q3.U).2.2, ()) from fastTTC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize fastTA b k q1.1 q1.2.1 ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ q3x.a q3x.C2 q3x.U q3.U = q4
  refine unpack2_ev (show _ = tP (fastT b q1.1 q2z q1.2.1 q3.a q3.U q3.C) from fastTC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize fastT b q1.1 q2z q1.2.1 q3.a q3.U q3.C = q5
  refine unpack2_ev (show _ = tP (atPair b q5) from atPairC_eval b _ _ _) ?_
  generalize atPair b q5 = q6
  refine unpack2_ev (show _ = tP (scP x) from scPC_eval _ _) ?_
  generalize scP x = q7
  refine (let_ev _ _ _ (v := (q1.2.2 * q7.1)) (by exact rfl)).trans ?_
  generalize (q1.2.2 * q7.1) = v8
  refine unpack2_ev (show _ = tP (fTh (x * q7.1) v8 q6) from fThC_eval _ _ _ _ _) ?_
  generalize fTh (x * q7.1) v8 q6 = q9
  exact eEndC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem fastEC_eval {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fastEC b k x⟫ = (fastE b ⟪k⟫ ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (fastEB_eval b _ _)

end Mathri.Special.F64
