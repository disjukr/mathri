/-
The pole's term of the first quadrant (`telA` of `Mathri.Special.Ellint3.F64.Tel`, `telL` of `Mathri.Special.Ellint3.F64.PoleW`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.Tel
public import Mathri.Special.Ellint3.F64.PoleW
public import Mathri.Special.Ellint3.F64.AtIR
public import Mathri.Special.Ellint3.F64.LgIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `telA`. -/
def telAB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The pole's term for n < 1: atan(g tan(phi)/sqrt(1 - k^2 sin(phi)^2))/g with g = sqrt((1 - n)(1 - k^2/n)).") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pMulC b (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (pMulC b (v# 1) (v# 0) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pSqrtC b (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["xh", "xl"]) (pMulC b (v# 1) (v# 0) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (atPC b (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (v# 1) (v# 0) (v# 9) (v# 8)) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc telAB]
def telAC {Γ : List Ty} (b : Bool) (nh nl Ph Pl Vh Vl sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["nh", "nl", "Ph", "Pl", "Vh", "Vl", "sh", "sl", "ch", "cl"]) (n3 b "pole_atan") .hot (telAB b) (.tcons nh (.tcons nl (.tcons Ph (.tcons Pl (.tcons Vh (.tcons Vl (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil))))))))))

theorem telAB_eval (b : Bool) (nh nl Ph Pl Vh Vl sh sl ch cl : Binary64) :
    (telAB b).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh (.cons Vl (.cons Vh (.cons Pl (.cons Ph (.cons nl (.cons nh .nil)))))))))) = tP (telA b (nh, nl) (Ph, Pl) (Vh, Vl) (sh, sl) (ch, cl)) := by
  cel_eval [telAB, pF2C_eval, pMulC_eval, pDivC_eval, pSqrtC_eval, atPC_eval]

theorem telAC_eval {Γ : List Ty} (b : Bool) (nh nl Ph Pl Vh Vl sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪telAC b nh nl Ph Pl Vh Vl sh sl ch cl⟫ = tP (telA b (⟪nh⟫, ⟪nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪Vh⟫, ⟪Vl⟫) (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (telAB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `wP`. -/
def wPB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|1 - n sin(phi)^2|, at least 2^-60 cos(phi)^2.") <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (rAddC (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .let_ "f" (.mul64 (v# 5) (.f64 0x3c30000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (t2sC (v# 2) (v# 1)) <|
  .let_ "c" (.lt64 (v# 1) (.f64 0x0)) <|
  .let_ "mh" (.neg64 (v# 2)) <|
  .let_ "ml" (.neg64 (v# 2)) <|
  .let_ "ah" (.ite (v# 2) (v# 1) (v# 4)) <|
  .let_ "al" (.ite (v# 3) (v# 1) (v# 4)) <|
  .let_ "e" (.lt64 (v# 1) (v# 7)) <|
  .tcons (.ite (v# 0) (v# 8) (v# 2)) (.tcons (.ite (v# 0) (.f64 0x0) (v# 1)) .tnil)

@[inherit_doc wPB]
def wPC {Γ : List Ty} (b : Bool) (nh nl sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["nh", "nl", "sh", "sl", "ch", "cl"]) (n3 b "pole_w") .hot (wPB b) (.tcons nh (.tcons nl (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil))))))

theorem wPB_eval (b : Bool) (nh nl sh sl ch cl : Binary64) :
    (wPB b).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh (.cons nl (.cons nh .nil)))))) = tP (wP b (nh, nl) (sh, sl) (ch, cl)) := by
  cel_eval [wPB, pMulC_eval, rAddC_eval, t2sC_eval]

theorem wPC_eval {Γ : List Ty} (b : Bool) (nh nl sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪wPC b nh nl sh sl ch cl⟫ = tP (wP b (⟪nh⟫, ⟪nl⟫) (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (wPB_eval b _ _ _ _ _ _)

/-- `telL`. -/
def telLB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The pole's term for 1 < n: the logarithm in the place of the arctangent.") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pMulC b (.neg64 (v# 13)) (.neg64 (v# 12)) (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (wPC b (v# 17) (v# 16) (v# 13) (v# 12) (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 17) (v# 16) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pAd2C (v# 15) (v# 14) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulC b (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pSqrtC b (v# 17) (v# 16)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pMulC b (v# 1) (v# 0) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (pMulC b (v# 13) (v# 12) (v# 19) (v# 18)) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lgPC b W (v# 3) (v# 2) (v# 1) (v# 0) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (v# 1) (v# 0) (v# 17) (v# 16)) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc telLB]
def telLC {Γ : List Ty} (b : Bool) (W : L64Words) (nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["nh", "nl", "Ph", "Pl", "Sh", "Sl", "Ch", "Cl", "Vh", "Vl", "sh", "sl", "ch", "cl"]) (n3 b "term_log") .cold (telLB b W) (.tcons nh (.tcons nl (.tcons Ph (.tcons Pl (.tcons Sh (.tcons Sl (.tcons Ch (.tcons Cl (.tcons Vh (.tcons Vl (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil))))))))))))))

theorem telLB_eval (b : Bool) (W : L64Words) (nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl : Binary64) :
    (telLB b W).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh (.cons Vl (.cons Vh (.cons Cl (.cons Ch (.cons Sl (.cons Sh (.cons Pl (.cons Ph (.cons nl (.cons nh .nil)))))))))))))) =
      tP (telL b W (nh, nl) (Ph, Pl) (Sh, Sl) (Ch, Cl) (Vh, Vl) (sh, sl) (ch, cl)) := by
  cel_eval [telLB, pF2C_eval, pAd2C_eval, pMulC_eval, pDivC_eval, pSqrtC_eval, wPC_eval, lgPC_eval]

theorem telLC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪telLC b W nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl⟫ = tP (telL b W (⟪nh⟫, ⟪nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪Sh⟫, ⟪Sl⟫) (⟪Ch⟫, ⟪Cl⟫) (⟪Vh⟫, ⟪Vl⟫) (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (telLB_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.Ellint3.F64
