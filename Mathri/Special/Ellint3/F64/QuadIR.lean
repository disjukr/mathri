/-
The first quadrant (`quadP` of `Mathri.Special.Ellint3.F64.Quad`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.Quad
public import Mathri.Special.Ellint3.F64.TelIR
public import Mathri.Special.Ellint3.F64.ParmIR
public import Mathri.Special.Ellint3.F64.CoreIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

theorem unpack_ev {Γ ts : List Ty} {t : Ty} {ρ : Env Γ} {e : Exp Γ (.tup ts)} {body : Exp (ts.reverseAux Γ) t} {names : List String} {v : (Ty.tup ts).denote} {r : t.denote}
    (h : e.evalP rwPool ρ = v) (h2 : body.evalP rwPool (ρ.pushT v) = r) : (Exp.unpack e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT v)) h

theorem armS_ev {c : Bool} {x y : (Ty.tup [.f64, .f64]).denote} {p q : Pair} (hx : x = tP p) (hy : y = tP q) : (if c = true then x else y) = tP (cSel c p q) := by
  subst hx hy; cases c <;> rfl

/-- The values of `parmC` and of `core3C`. -/
def tPrm (p : Prm) : (Ty.tup [.bool, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote :=
  (p.far, p.pole, p.n1.1, p.n1.2, p.P2.1, p.P2.2, p.N.1, p.N.2, p.D.1, p.D.2, p.q.1, p.q.2, p.m.1, p.m.2, ())
def tP2 (x : Pair × Pair) : (Ty.tup [.f64, .f64, .f64, .f64]).denote := (x.1.1, x.1.2, x.2.1, x.2.2, ())

/-- The pole's term. -/
def telB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool] (.tup [.f64, .f64]) :=
  .ite (v# 14) (telLC b W (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))
    (telAC b (v# 13) (v# 12) (v# 11) (v# 10) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))

@[inherit_doc telB]
def telC {Γ : List Ty} (b : Bool) (W : L64Words) (o : Exp Γ .bool) (nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["o", "nh", "nl", "Ph", "Pl", "Sh", "Sl", "Ch", "Cl", "Vh", "Vl", "sh", "sl", "ch", "cl"]) (n3 b "pole_term") .hot (telB b W)
    (.tcons o (.tcons nh (.tcons nl (.tcons Ph (.tcons Pl (.tcons Sh (.tcons Sl (.tcons Ch (.tcons Cl (.tcons Vh (.tcons Vl (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil)))))))))))))))

theorem telB_eval (b : Bool) (W : L64Words) (o : Bool) (nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl : Binary64) :
    (telB b W).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh (.cons Vl (.cons Vh (.cons Cl (.cons Ch (.cons Sl (.cons Sh (.cons Pl (.cons Ph (.cons nl (.cons nh (.cons (t := .bool) o .nil))))))))))))))) =
      tP (cSel o (telL b W (nh, nl) (Ph, Pl) (Sh, Sl) (Ch, Cl) (Vh, Vl) (sh, sl) (ch, cl)) (telA b (nh, nl) (Ph, Pl) (Vh, Vl) (sh, sl) (ch, cl))) :=
  armS_ev (telLC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (telAC_eval b _ _ _ _ _ _ _ _ _ _ _)

theorem telC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (o : Exp Γ .bool) (nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪telC b W o nh nl Ph Pl Sh Sl Ch Cl Vh Vl sh sl ch cl⟫ = tP (cSel ⟪o⟫ (telL b W (⟪nh⟫, ⟪nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪Sh⟫, ⟪Sl⟫) (⟪Ch⟫, ⟪Cl⟫) (⟪Vh⟫, ⟪Vl⟫) (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫))
      (telA b (⟪nh⟫, ⟪nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪Vh⟫, ⟪Vl⟫) (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫))) :=
  (call_ev _ _ _ _ _ ρ).trans (telB_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

attribute [local irreducible] pMul pAd2 parm telL telA core3 rAdd

/-- `quadP`. -/
def quadB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The integral for 0 < phi <= pi/2 from sin and cos: F and X(n), or the pole's term and -X(k^2/n).") <|
  .unpack (ts := [.bool, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["far", "o", "nh", "nl", "Ph", "Pl", "Nh", "Nl", "Dh", "Dl", "ah", "al", "mh", "ml"]) (parmC b (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Sh", "Sl"]) (pMulC b (v# 17) (v# 16) (v# 17) (v# 16)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ch", "Cl"]) (pMulC b (v# 17) (v# 16) (v# 17) (v# 16)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 7) (v# 6) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Vh", "Vl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (telC b W (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 7) (v# 6) (v# 5) (v# 4) (v# 1) (v# 0) (v# 25) (v# 24) (v# 23) (v# 22)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["Xh", "Xl", "Fh", "Fl"]) (core3C b W (v# 27) (v# 26) (v# 25) (v# 24) (v# 17) (v# 16) (v# 19) (v# 18) (v# 13) (v# 12) (v# 11) (v# 10) (v# 15) (v# 14)) <|
  .let_ "Yh" (.neg64 (v# 3)) <|
  .let_ "Yl" (.neg64 (v# 3)) <|
  .let_ "gh" (.ite (v# 29) (v# 7) (v# 3)) <|
  .let_ "gl" (.ite (v# 30) (v# 7) (v# 3)) <|
  .let_ "zh" (.ite (v# 31) (v# 3) (v# 7)) <|
  .let_ "zl" (.ite (v# 32) (v# 3) (v# 7)) <|
  rAddC (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc quadB]
def quadC {Γ : List Ty} (b : Bool) (W : L64Words) (k n sh sl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "n", "sh", "sl", "ch", "cl"]) (n3 b "quadrant") .hot (quadB b W) (.tcons k (.tcons n (.tcons sh (.tcons sl (.tcons ch (.tcons cl .tnil))))))

theorem quadB_eval (b : Bool) (W : L64Words) (k n sh sl ch cl : Binary64) :
    (quadB b W).evalP rwPool (.cons cl (.cons ch (.cons sl (.cons sh (.cons n (.cons k .nil)))))) = tP (quadP b W k n (sh, sl) (ch, cl)) := by
  unfold quadB quadP
  dsimp only
  refine (note_ev _ _).trans ?_
  refine unpack_ev (show _ = tPrm (parm b k n) from parmC_eval b _ _ _) ?_
  generalize parm b k n = p
  refine unpack2_ev (show _ = tP (pMul b (sh, sl) (sh, sl)) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (sh, sl) (sh, sl) = v1
  refine unpack2_ev (show _ = tP (pMul b (ch, cl) (ch, cl)) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (ch, cl) (ch, cl) = v2
  refine unpack2_ev (show _ = tP (pMul b p.q v1) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b p.q v1 = v3
  refine unpack2_ev (show _ = tP (pAd2 v2 v3) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 v2 v3 = v4
  refine unpack2_ev (show _ = tP (cSel p.pole (telL b W p.n1 p.P2 v1 v2 v4 (sh, sl) (ch, cl)) (telA b p.n1 p.P2 v4 (sh, sl) (ch, cl))) from
    telC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize cSel p.pole (telL b W p.n1 p.P2 v1 v2 v4 (sh, sl) (ch, cl)) (telA b p.n1 p.P2 v4 (sh, sl) (ch, cl)) = v5
  refine unpack_ev (show _ = tP2 (core3 b W (sh, sl) (ch, cl) p.N p.P2 p.q p.m p.D) from core3C_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize core3 b W (sh, sl) (ch, cl) p.N p.P2 p.q p.m p.D = x
  exact rAddC_eval _ _ _ _ _

theorem quadC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (k n sh sl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪quadC b W k n sh sl ch cl⟫ = tP (quadP b W ⟪k⟫ ⟪n⟫ (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (quadB_eval b W _ _ _ _ _ _)

end Mathri.Special.Ellint3.F64
