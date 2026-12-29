/-
The program of the incomplete elliptic integrals in binary64, part 1: the pair operations as calls and a step of Gauss's
transformation (`gStepB`), each a body `…B` with its value `…B_eval` and a call `…C`.
-/
module

public import Mathri.Special.F64.EllStart
public import Mathri.Special.Ci.F64.FarIR

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.Ci.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- A pair as the value of a tuple. -/
abbrev tP (p : Pair) : (Ty.tup [.f64, .f64]).denote := (p.1, p.2, ())
/-- The values of a step as those of a tuple. -/
abbrev tG (g : GVars) : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote :=
  (g.a.1, g.a.2, g.b.1, g.b.2, g.U.1, g.U.2, g.V.1, g.V.2, g.C2.1, g.C2.2, ())

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `pFm`. -/
def pFmIR {Γ : List Ty} (b : Bool) (x y z : Exp Γ .f64) : Exp Γ .f64 := if b then .fma64 x y z else .add64 (.mul64 x y) z

theorem pFmIR_eval {Γ : List Ty} (b : Bool) (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (pFmIR b x y z).evalP rwPool ρ = pFm b (x.evalP rwPool ρ) (y.evalP rwPool ρ) (z.evalP rwPool ρ) := by
  cases b <;> simp only [pFmIR, pFm, Bool.false_eq_true, ite_false, ite_true, Exp.evalP]

/-- The value of a body: the values of its calls, then both sides are the same. -/
macro "ir_eval" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$ts,*, tP, tG, mulEIR_eval, pFmIR_eval, Exp.evalP, Env.pushT, List.reverseAux, Env.get]; rfl))

/-- The value of a call is that of its body. (The kernel is slow to find this where the body is long.) -/
theorem call_ev {Γ : List Ty} {ps : List Ty} {t : Ty} (n : String) (h : Inline) (e : Exp (ps.reverseAux []) t) (a : Exp Γ (.tup ps)) (p : List String) (ρ : Env Γ) :
    (Exp.call n h e a p).evalP rwPool ρ = e.evalP rwPool (Env.nil.pushT (a.evalP rwPool ρ)) := rfl

/-- `pRes`, on `[z, y, x]`. -/
def pResB (b : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  if b then .fma64 (.neg64 (v# 2)) (v# 1) (v# 0)
  else .let_ "P" (.mul64 (v# 2) (v# 1)) <| .sub64 (.sub64 (v# 1) (v# 0)) (mulEIR b (v# 3) (v# 2) (v# 0))

@[inherit_doc pResB]
def pResC {Γ : List Ty} (b : Bool) (x y z : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["x", "y", "z"]) (nm b "ell_residual") .hot (pResB b) (.tcons x (.tcons y (.tcons z .tnil)))

theorem pResC_eval {Γ : List Ty} (b : Bool) (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (pResC b x y z).evalP rwPool ρ = pRes b (x.evalP rwPool ρ) (y.evalP rwPool ρ) (z.evalP rwPool ρ) := by
  cases b
  · simp only [pResC, pResB, pRes, Bool.false_eq_true, ite_false, mulEIR_eval, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  · simp only [pResC, pResB, pRes, ite_true, Exp.evalP, Env.pushT, List.reverseAux, Env.get]

/-- `t2s`. -/
def t2sB : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .let_ "v" (.sub64 (v# 0) (v# 2)) <|
  .tcons (v# 1) (.tcons (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0))) .tnil)

@[inherit_doc t2sB]
def t2sC {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) "ell_2sum" .hot t2sB (.tcons x (.tcons y .tnil))

theorem t2sB_eval (x y : Binary64) :
    (t2sB).evalP rwPool (.cons y (.cons x .nil)) = tP (t2s x y) := by
  ir_eval [t2sB]

theorem t2sC_eval {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    ⟪t2sC x y⟫ = tP (t2s ⟪x⟫ ⟪y⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (t2sB_eval _ _)

/-- `pF2`. -/
def pF2B : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .tcons (v# 0) (.tcons (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) .tnil)

@[inherit_doc pF2B]
def pF2C {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) "ell_fast2sum" .hot pF2B (.tcons x (.tcons y .tnil))

theorem pF2B_eval (x y : Binary64) :
    (pF2B).evalP rwPool (.cons y (.cons x .nil)) = tP (pF2 x y) := by
  ir_eval [pF2B]

theorem pF2C_eval {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pF2C x y⟫ = tP (pF2 ⟪x⟫ ⟪y⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (pF2B_eval _ _)

/-- `pMul`. -/
def pMulB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (v# 3) (v# 1)) <|
  pF2C (v# 0) (.add64 (mulEIR b (v# 4) (v# 2) (v# 0)) (pFmIR b (v# 4) (v# 1) (.mul64 (v# 3) (v# 2))))

@[inherit_doc pMulB]
def pMulC {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) (nm b "ell_mul") .hot (pMulB b) (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem pMulB_eval (b : Bool) (ph pl qh ql : Binary64) :
    (pMulB b).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (pMul b (ph, pl) (qh, ql)) := by
  ir_eval [pMulB, pF2C_eval]

theorem pMulC_eval {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pMulC b ph pl qh ql⟫ = tP (pMul b (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pMulB_eval b _ _ _ _)

/-- `pAd2`. -/
def pAd2B : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (t2sC (v# 3) (v# 1)) <|
  pF2C (v# 1) (.add64 (v# 0) (.add64 (v# 4) (v# 2)))

@[inherit_doc pAd2B]
def pAd2C {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) "ell_add" .hot pAd2B (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem pAd2B_eval (ph pl qh ql : Binary64) :
    (pAd2B).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (pAd2 (ph, pl) (qh, ql)) := by
  ir_eval [pAd2B, t2sC_eval, pF2C_eval]

theorem pAd2C_eval {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pAd2C ph pl qh ql⟫ = tP (pAd2 (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pAd2B_eval _ _ _ _)

/-- `pHalf`. -/
def pHalfB : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .tcons (.mul64 (v# 1) (.f64 0x3fe0000000000000)) (.tcons (.mul64 (v# 0) (.f64 0x3fe0000000000000)) .tnil)

@[inherit_doc pHalfB]
def pHalfC {Γ : List Ty} (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) "ell_half" .hot pHalfB (.tcons ph (.tcons pl .tnil))

theorem pHalfB_eval (ph pl : Binary64) :
    (pHalfB).evalP rwPool (.cons pl (.cons ph .nil)) = tP (pHalf (ph, pl)) := by
  ir_eval [pHalfB]

theorem pHalfC_eval {Γ : List Ty} (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pHalfC ph pl⟫ = tP (pHalf (⟪ph⟫, ⟪pl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pHalfB_eval _ _)

/-- `pDiv`. -/
def pDivB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "i" (.div64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .let_ "Q" (.mul64 (v# 4) (v# 0)) <|
  .tcons (v# 0) (.tcons (.mul64 (.add64 (pResC b (v# 0) (v# 3) (v# 5)) (pFmIR b (.neg64 (v# 0)) (v# 2) (v# 4))) (v# 1)) .tnil)

@[inherit_doc pDivB]
def pDivC {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) (nm b "ell_div") .hot (pDivB b) (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem pDivB_eval (b : Bool) (ph pl qh ql : Binary64) :
    (pDivB b).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (pDiv b (ph, pl) (qh, ql)) := by
  ir_eval [pDivB, pResC_eval]

theorem pDivC_eval {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pDivC b ph pl qh ql⟫ = tP (pDiv b (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pDivB_eval b _ _ _ _)

/-- `pSqrt`. -/
def pSqrtB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "r" (.sqrt64 (v# 1)) <|
  .tcons (v# 0) (.tcons (.mul64 (.add64 (pResC b (v# 0) (v# 0) (v# 2)) (v# 1)) (.div64 (.f64 0x3fe0000000000000) (v# 0))) .tnil)

@[inherit_doc pSqrtB]
def pSqrtC {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) (nm b "ell_sqrt") .hot (pSqrtB b) (.tcons ph (.tcons pl .tnil))

theorem pSqrtB_eval (b : Bool) (ph pl : Binary64) :
    (pSqrtB b).evalP rwPool (.cons pl (.cons ph .nil)) = tP (pSqrt b (ph, pl)) := by
  ir_eval [pSqrtB, pResC_eval]

theorem pSqrtC_eval {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pSqrtC b ph pl⟫ = tP (pSqrt b (⟪ph⟫, ⟪pl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pSqrtB_eval b _ _)

/-- `gMeanA`. -/
def pMeanB : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  pHalfC (v# 1) (v# 0)

@[inherit_doc pMeanB]
def pMeanC {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) "ell_mean" .hot pMeanB (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem pMeanB_eval (ph pl qh ql : Binary64) :
    (pMeanB).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (gMeanA (ph, pl) (qh, ql)) := by
  ir_eval [pMeanB, pAd2C_eval, pHalfC_eval]

theorem pMeanC_eval {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pMeanC ph pl qh ql⟫ = tP (gMeanA (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pMeanB_eval _ _ _ _)

/-- `pOneSub`. -/
def pOneSubB (b : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (v# 0) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pF2C (.f64 0x3ff0000000000000) (.neg64 (v# 0))) <|
  pF2C (v# 1) (.sub64 (v# 0) (mulEIR b (v# 3) (v# 3) (v# 2)))

@[inherit_doc pOneSubB]
def pOneSubC {Γ : List Ty} (b : Bool) (k : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["k"]) (nm b "ell_1mk2") .hot (pOneSubB b) (.tcons k .tnil)

theorem pOneSubB_eval (b : Bool) (k : Binary64) :
    (pOneSubB b).evalP rwPool (.cons k .nil) = tP (pOneSub b k) := by
  ir_eval [pOneSubB, pF2C_eval]

theorem pOneSubC_eval {Γ : List Ty} (b : Bool) (k : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pOneSubC b k⟫ = tP (pOneSub b ⟪k⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (pOneSubB_eval b _)

/-- `pNorm`. -/
def pNormB : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .tcons (.f64 0x3ff0000000000000) (.tcons (.mul64 (.add64 (.sub64 (v# 1) (.f64 0x3ff0000000000000)) (v# 0)) (.f64 0x3fe0000000000000)) .tnil)

@[inherit_doc pNormB]
def pNormC {Γ : List Ty} (sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["sh", "sl", "ch", "cl"]) "ell_norm" .hot pNormB (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil))))

theorem pNormB_eval (sh sl ch cl : Binary64) :
    (pNormB).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh .nil)))) = tP (pNorm (sh, sl) (ch, cl)) := by
  ir_eval [pNormB, pAd2C_eval]

theorem pNormC_eval {Γ : List Ty} (sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪pNormC sh sl ch cl⟫ = tP (pNorm (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (pNormB_eval _ _ _ _)

/-- `gStart`, but for its `a = 1`. -/
def gStartB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pMulC b (v# 3) (v# 2) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ch", "Cl"]) (pMulC b (v# 3) (v# 2) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pOneSubC b (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["bh", "bl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Uh", "Ul"]) (pNormC (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 5) (v# 4) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pAd2C (v# 9) (v# 8) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Vh", "Vl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .tcons (v# 15) (.tcons (v# 14) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 13) (.tcons (v# 12) .tnil)))))))))

@[inherit_doc gStartB]
def gStartC {Γ : List Ty} (b : Bool) (k sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["k", "sh", "sl", "ch", "cl"]) (nm b "ell_start") .hot (gStartB b) (.tcons k (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil)))))

theorem gStartB_eval (b : Bool) (k sh sl ch cl : Binary64) :
    (gStartB b).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh (.cons k .nil))))) = ((gStart b k (sh, sl) (ch, cl)).1.1, (gStart b k (sh, sl) (ch, cl)).1.2, (gStart b k (sh, sl) (ch, cl)).2.b.1, (gStart b k (sh, sl) (ch, cl)).2.b.2, (gStart b k (sh, sl) (ch, cl)).2.U.1, (gStart b k (sh, sl) (ch, cl)).2.U.2, (gStart b k (sh, sl) (ch, cl)).2.V.1, (gStart b k (sh, sl) (ch, cl)).2.V.2, (gStart b k (sh, sl) (ch, cl)).2.C2.1, (gStart b k (sh, sl) (ch, cl)).2.C2.2, ()) := by
  ir_eval [gStartB, pMulC_eval, pAd2C_eval, pSqrtC_eval, pOneSubC_eval, pNormC_eval]

theorem gStartC_eval {Γ : List Ty} (b : Bool) (k sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪gStartC b k sh sl ch cl⟫ = ((gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).1.1, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).1.2, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.b.1, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.b.2, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.U.1, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.U.2, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.V.1, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.V.2, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.C2.1, (gStart b ⟪k⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)).2.C2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (gStartB_eval b _ _ _ _ _)

/-- `gA`. -/
def gAB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 1) (v# 0) (v# 5) (v# 4)) <|
  pAd2C (v# 5) (v# 4) (v# 1) (v# 0)

@[inherit_doc gAB]
def gAC {Γ : List Ty} (b : Bool) (sh sl Uh Ul ah al : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "Uh", "Ul", "ah", "al"]) (nm b "ell_affine") .hot (gAB b) (.tcons sh (.tcons sl (.tcons Uh (.tcons Ul (.tcons ah (.tcons al .tnil))))))

theorem gAB_eval (b : Bool) (sh sl Uh Ul ah al : Binary64) :
    (gAB b).evalP rwPool (.cons al (.cons ah (.cons Ul (.cons Uh (.cons sl (.cons sh .nil)))))) = tP (gA b (sh, sl) (Uh, Ul) (ah, al)) := by
  ir_eval [gAB, pMulC_eval, pAd2C_eval]

theorem gAC_eval {Γ : List Ty} (b : Bool) (sh sl Uh Ul ah al : Exp Γ .f64) (ρ : Env Γ) :
    ⟪gAC b sh sl Uh Ul ah al⟫ = tP (gA b (⟪sh⟫, ⟪sl⟫) (⟪Uh⟫, ⟪Ul⟫) (⟪ah⟫, ⟪al⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (gAB_eval b _ _ _ _ _ _)

/-- `gC2`. -/
def gC2B (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["Mh", "Ml"]) (pMeanC (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 9) (v# 8) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pMulC b (v# 9) (v# 8) (v# 7) (v# 6)) <|
  pDivC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc gC2B]
def gC2C {Γ : List Ty} (b : Bool) (Ch Cl Ah Al Bh Bl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Ch", "Cl", "Ah", "Al", "Bh", "Bl"]) (nm b "ell_c2") .hot (gC2B b) (.tcons Ch (.tcons Cl (.tcons Ah (.tcons Al (.tcons Bh (.tcons Bl .tnil))))))

theorem gC2B_eval (b : Bool) (Ch Cl Ah Al Bh Bl : Binary64) :
    (gC2B b).evalP rwPool (.cons Bl (.cons Bh (.cons Al (.cons Ah (.cons Cl (.cons Ch .nil)))))) = tP (gC2 b (Ch, Cl) (Ah, Al) (Bh, Bl)) := by
  ir_eval [gC2B, pMulC_eval, pDivC_eval, pMeanC_eval]

theorem gC2C_eval {Γ : List Ty} (b : Bool) (Ch Cl Ah Al Bh Bl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪gC2C b Ch Cl Ah Al Bh Bl⟫ = tP (gC2 b (⟪Ch⟫, ⟪Cl⟫) (⟪Ah⟫, ⟪Al⟫) (⟪Bh⟫, ⟪Bl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (gC2B_eval b _ _ _ _ _ _)

/-- `gStep`, out of line without FMA. -/
def gStepB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "A step of Gauss's transformation: a, b, U = sqrt(s^2 + c^2), V = sqrt(c^2 + b^2 s^2) and C = c^2, all in pairs.") <|
  .unpack (ts := [.f64, .f64]) (names := ["Ah", "Al"]) (gAC b (v# 13) (v# 12) (v# 5) (v# 4) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Bh", "Bl"]) (gAC b (v# 15) (v# 14) (v# 5) (v# 4) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Dh", "Dl"]) (gC2C b (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 15) (v# 14) (v# 13) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["A1h", "A1l"]) (pMeanC (v# 17) (v# 16) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["b1h", "b1l"]) (pSqrtC b (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["U1h", "U1l"]) (pMeanC (v# 17) (v# 16) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 7) (v# 6) (v# 25) (v# 24)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pAd2C (v# 11) (v# 10) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["V1h", "V1l"]) (pSqrtC b (v# 1) (v# 0)) <|
  .tcons (v# 11) (.tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 15) (.tcons (v# 14) .tnil)))))))))

@[inherit_doc gStepB]
def gStepC {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "zh", "zl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (nm b "ell_step") (if b then .hot else .cold) (gStepB b) (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl .tnil))))))))))))))

theorem gStepB_eval (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Binary64) :
    (gStepB b).evalP rwPool (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons zl (.cons zh (.cons sl (.cons sh .nil)))))))))))))) = tG (gStep b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩) := by
  ir_eval [gStepB, pMulC_eval, pAd2C_eval, pSqrtC_eval, pMeanC_eval, gAC_eval, gC2C_eval]

theorem gStepC_eval {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪gStepC b sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl⟫ = tG (gStep b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (gStepB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.F64
