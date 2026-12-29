/-
The program of the incomplete elliptic integrals in binary64, part 6: `F` on its paths, each a body `…B`
with its value `…B_eval` and a call `…C` (`Mathri.Special.F64.EllIR`).
-/
module

public import Mathri.Special.F64.EllIRStep
public import Mathri.Special.F64.EllF1Fast
public import Mathri.Special.F64.EllF1Slow
public import Mathri.Special.F64.EllOne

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

/-- `slowF`. -/
def slowFB (b : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "The steps, then the angle from its tangent with n*pi and the end of ell_end_f.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "j", "yh", "yl"]) (argZC b (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["zh", "zl", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (gStartC b (v# 8) (v# 6) (v# 5) (v# 4) (v# 3)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "f", "Mh", "Ml", "Eh", "El"]) (slowSC b (v# 16) (v# 15) (v# 9) (v# 8) (.f64 0x3ff0000000000000) (.f64 0x0) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (thPC b (v# 23) (v# 22) (v# 6) (v# 5) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (scPC (v# 26)) <|
  .let_ "i" (.mul64 (v# 23) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (sThC (.mul64 (v# 29) (v# 2)) (v# 2) (v# 0) (v# 23) (v# 22) (v# 4) (v# 3)) <|
  fEndC b (v# 30) (v# 29) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 1) (v# 0) (v# 2) (v# 3)

@[inherit_doc slowFB]
def slowFC {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ell_slow_f") .hot (slowFB b) (.tcons k (.tcons x .tnil))

set_option maxRecDepth 8000 in
theorem slowFB_eval (b : Bool) (k x : Binary64) :
    (slowFB b).evalP rwPool (.cons x (.cons k .nil)) = (slowF b k x) := by
  simp only [slowF]
  unfold slowFB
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
  refine unpack7_ev (show _ = tN (slowS b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩) from slowSC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize slowS b q1.1 q2z ⟨(d64 0x3ff0000000000000, d64 0x0), q2b, q2U, q2V, q2C⟩ = q3
  refine unpack2_ev (show _ = tP (thP b q1.1 q3.a q3.U q3.C) from thPC_eval b _ _ _ _ _ _ _ _ _) ?_
  generalize thP b q1.1 q3.a q3.U q3.C = q4
  refine unpack2_ev (show _ = tP (scP x) from scPC_eval _ _) ?_
  generalize scP x = q5
  refine (let_ev _ _ _ (v := (q1.2.2 * q5.1)) (by exact rfl)).trans ?_
  generalize (q1.2.2 * q5.1) = v6
  refine unpack2_ev (show _ = tP (sTh (x * q5.1) q5.1 v6 q1x q4) from sThC_eval _ _ _ _ _ _ _ _) ?_
  generalize sTh (x * q5.1) q5.1 v6 q1x q4 = q7
  exact fEndC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem slowFC_eval {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪slowFC b k x⟫ = (slowF b ⟪k⟫ ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (slowFB_eval b _ _)

/-- `fOne`. -/
def fOneB (b : Bool) (W : L64Words) : Exp [.f64] .f64 :=
  .note (.rem "k = 1: F = log((sqrt(s^2 + c^2) + s)/c).") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "j"]) (argFC b (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 4) (v# 3) (v# 4) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulC b (v# 4) (v# 3) (v# 4) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Uh", "Ul"]) (pNormC (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 1) (v# 0) (v# 10) (v# 9)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Dh", "Dl"]) (pDivC b (v# 10) (v# 9) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lnC b W (v# 1)) <|
  .add64 (.neg64 (v# 1)) (.neg64 (.add64 (v# 0) (.div64 (v# 2) (v# 3))))

@[inherit_doc fOneB]
def fOneC {Γ : List Ty} (b : Bool) (W : L64Words) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "ell_one_f") .hot (fOneB b W) (.tcons x .tnil)

theorem fOneB_eval (b : Bool) (W : L64Words) (x : Binary64) :
    (fOneB b W).evalP rwPool (.cons x .nil) = (fOne b W x) := by
  simp only [fOne]
  unfold fOneB
  refine (note_ev _ _).trans ?_
  refine unpack5_ev (show _ = ((argF b x).1.1, (argF b x).1.2, (argF b x).2.1.1, (argF b x).2.1.2, (argF b x).2.2, ()) from argFC_eval b _ _) ?_
  generalize argF b x = q1
  refine unpack2_ev (show _ = tP (pMul b q1.1 q1.1) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b q1.1 q1.1 = q2
  refine unpack2_ev (show _ = tP (pMul b q1.2.1 q1.2.1) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b q1.2.1 q1.2.1 = q3
  refine unpack2_ev (show _ = tP (pNorm q2 q3) from pNormC_eval _ _ _ _ _) ?_
  generalize pNorm q2 q3 = q4
  refine unpack2_ev (show _ = tP (pAd2 q4 q1.1) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 q4 q1.1 = q5
  refine unpack2_ev (show _ = tP (pDiv b q1.2.1 q5) from pDivC_eval b _ _ _ _ _) ?_
  generalize pDiv b q1.2.1 q5 = q6
  refine unpack2_ev (show _ = tP (lnPair b W q6.1) from lnC_eval b W _ _) ?_
  generalize lnPair b W q6.1 = q7
  rfl

theorem fOneC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fOneC b W x⟫ = (fOne b W ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (fOneB_eval b W _)

/-- `fastF`. -/
def fastFB (b : Bool) : Exp [.f64, .f64] .f64 :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64]) (names := ["sh", "sl", "ch", "cl", "j"]) (argFC b (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["zh", "zl", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (gStartC b (v# 6) (v# 4) (v# 3) (v# 2) (v# 1)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "f", "Mh", "Ml", "Eh", "El", "Nh", "Nl", "Dh", "Dl", "Oh", "Ol"]) (fastPC b (v# 14) (v# 13) (v# 9) (v# 8) (.f64 0x3ff0000000000000) (.f64 0x0) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (fastTC b (v# 27) (v# 26) (v# 22) (v# 21) (v# 25) (v# 24) (v# 12) (v# 11) (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (atPairC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (scPC (v# 32)) <|
  .let_ "i" (.mul64 (v# 29) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (fThC (.mul64 (v# 35) (v# 2)) (v# 0) (v# 4) (v# 3)) <|
  fEndC b (v# 36) (v# 35) (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 1) (v# 0) (v# 2) (v# 3)

@[inherit_doc fastFB]
def fastFC {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ell_fast_f") .hot (fastFB b) (.tcons k (.tcons x .tnil))

set_option maxRecDepth 8000 in
theorem fastFB_eval (b : Bool) (k x : Binary64) :
    (fastFB b).evalP rwPool (.cons x (.cons k .nil)) = (fastF b k x) := by
  simp only [fastF]
  unfold fastFB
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
  refine unpack2_ev (show _ = tP (fastT b q1.1 q2z q1.2.1 q3.a q3.U q3.C) from fastTC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize fastT b q1.1 q2z q1.2.1 q3.a q3.U q3.C = q4
  refine unpack2_ev (show _ = tP (atPair b q4) from atPairC_eval b _ _ _) ?_
  generalize atPair b q4 = q5
  refine unpack2_ev (show _ = tP (scP x) from scPC_eval _ _) ?_
  generalize scP x = q6
  refine (let_ev _ _ _ (v := (q1.2.2 * q6.1)) (by exact rfl)).trans ?_
  generalize (q1.2.2 * q6.1) = v7
  refine unpack2_ev (show _ = tP (fTh (x * q6.1) v7 q5) from fThC_eval _ _ _ _ _) ?_
  generalize fTh (x * q6.1) v7 q5 = q8
  exact fEndC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem fastFC_eval {Γ : List Ty} (b : Bool) (k x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fastFC b k x⟫ = (fastF b ⟪k⟫ ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (fastFB_eval b _ _)

end Mathri.Special.F64
