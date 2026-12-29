/-
The integrals of the first quadrant (`core3` of `Mathri.Special.Ellint3.F64.Core`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.Core
public import Mathri.Special.Ellint3.F64.EndIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `core3` by the parts of the program. -/
def core3I (b : Bool) (W : L64Words) (sn cn Np P2 qp mp D : Pair) : Pair × Pair :=
  let s2 := pMul b sn sn
  let c2 := pMul b cn cn
  let V2 := pAd2 c2 (pMul b qp s2)
  let a := armF b W (kPr b Np P2 D s2) s2 V2 ⟨c2, V2, pAd2 s2 c2, pAd2 c2 (pMul b P2 s2)⟩
  coreE b sn s2 mp Np a.1 a.2

theorem core3_eq (b : Bool) (W : L64Words) (sn cn Np P2 qp mp D : Pair) : core3 b W sn cn Np P2 qp mp D = core3I b W sn cn Np P2 qp mp D := rfl

theorem unpack11_ev {Γ : List Ty} {t : Ty} {ρ : Env Γ} {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])}
    {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Binary64} {r : t.denote} (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, ()))
    (h2 : body.evalP rwPool (.cons v10 (.cons v9 (.cons v8 (.cons v7 (.cons v6 (.cons v5 (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ))))))))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) v)) h

/-- `kPr`. -/
def kPrB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "N (1 - N)(N - k^2) s^3") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pMulC b (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pMulC b (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 5) (v# 4) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 1) (v# 0) (v# 7) (v# 6)) <|
  pMulC b (v# 5) (v# 4) (v# 1) (v# 0)

@[inherit_doc kPrB]
def kPrC {Γ : List Ty} (b : Bool) (Nh Nl Ph Pl Dh Dl sh sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Nh", "Nl", "Ph", "Pl", "Dh", "Dl", "sh", "sl"]) (n3 b "coefficient") .hot (kPrB b) (.tcons Nh (.tcons Nl (.tcons Ph (.tcons Pl (.tcons Dh (.tcons Dl (.tcons sh (.tcons sl .tnil))))))))

theorem kPrB_eval (b : Bool) (Nh Nl Ph Pl Dh Dl sh sl : Binary64) :
    (kPrB b).evalP rwPool (.cons sl (.cons sh (.cons Dl (.cons Dh (.cons Pl (.cons Ph (.cons Nl (.cons Nh .nil)))))))) = tP (kPr b (Nh, Nl) (Ph, Pl) (Dh, Dl) (sh, sl)) := by
  cel_eval [kPrB, pMulC_eval]

theorem kPrC_eval {Γ : List Ty} (b : Bool) (Nh Nl Ph Pl Dh Dl sh sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪kPrC b Nh Nl Ph Pl Dh Dl sh sl⟫ = tP (kPr b (⟪Nh⟫, ⟪Nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪sh⟫, ⟪sl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (kPrB_eval b _ _ _ _ _ _ _ _)

/-- `armF`. -/
def armFB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .ite (.expect (.lt64 (v# 9) (.f64 0x3fa999999999999a)) false) (halfXC b W (v# 13) (v# 12) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) (halfNC b W (v# 13) (v# 12) (v# 11) (v# 10) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))

@[inherit_doc armFB]
def armFC {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl sh sl Vh Vl xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "sh", "sl", "Vh", "Vl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) (n3 b "halvings") .hot (armFB b W) (.tcons Kh (.tcons Kl (.tcons sh (.tcons sl (.tcons Vh (.tcons Vl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))))))))

theorem armFB_eval (b : Bool) (W : L64Words) (Kh Kl sh sl Vh Vl xh xl yh yl zh zl ph pl : Binary64) :
    (armFB b W).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Vl (.cons Vh (.cons sl (.cons sh (.cons Kl (.cons Kh .nil)))))))))))))) = ((armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.x.1, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.x.2, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.y.1, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.y.2, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.z.1, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.z.2, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.p.1, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.p.2, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.S.1, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.S.2, (armF b W (Kh, Kl) (sh, sl) (Vh, Vl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).2, ()) := by
  simp only [armFB, halfXC_eval, halfNC_eval, Exp.evalP, Env.get]
  exact arm11_ev rfl rfl

theorem armFC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl sh sl Vh Vl xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪armFC b W Kh Kl sh sl Vh Vl xh xl yh yl zh zl ph pl⟫ = ((armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.x.1, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.x.2, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.y.1, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.y.2, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.z.1, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.z.2, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.p.1, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.p.2, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.S.1, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.S.2, (armF b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) (⟪Vh⟫, ⟪Vl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (armFB_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _)

attribute [local irreducible] pMul pAd2 kPr armF coreE

/-- `core3`. -/
def core3B (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The integrals of the first quadrant from sin and cos: N times that of sin^2/(1 - N sin^2), and F.") <|
  .unpack (ts := [.f64, .f64]) (names := ["Sh", "Sl"]) (pMulC b (v# 13) (v# 12) (v# 13) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ch", "Cl"]) (pMulC b (v# 13) (v# 12) (v# 13) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 9) (v# 8) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Vh", "Vl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Kh", "Kl"]) (kPrC b (v# 17) (v# 16) (v# 15) (v# 14) (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pAd2C (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 19) (v# 18) (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pAd2C (v# 11) (v# 10) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l", "S1h", "S1l", "w"]) (armFC b W (v# 7) (v# 6) (v# 15) (v# 14) (v# 9) (v# 8) (v# 13) (v# 12) (v# 9) (v# 8) (v# 5) (v# 4) (v# 1) (v# 0)) <|
  coreEC b (v# 40) (v# 39) (v# 26) (v# 25) (v# 30) (v# 29) (v# 36) (v# 35) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc core3B]
def core3C {Γ : List Ty} (b : Bool) (W : L64Words) (sh sl ch cl Nh Nl Ph Pl qh ql mh ml Dh Dl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "ch", "cl", "Nh", "Nl", "Ph", "Pl", "qh", "ql", "mh", "ml", "Dh", "Dl"]) (n3 b "core") .hot (core3B b W) (.tcons sh (.tcons sl (.tcons ch (.tcons cl (.tcons Nh (.tcons Nl (.tcons Ph (.tcons Pl (.tcons qh (.tcons ql (.tcons mh (.tcons ml (.tcons Dh (.tcons Dl .tnil))))))))))))))

theorem core3B_eval (b : Bool) (W : L64Words) (sh sl ch cl Nh Nl Ph Pl qh ql mh ml Dh Dl : Binary64) :
    (core3B b W).evalP rwPool (.cons Dl (.cons Dh (.cons ml (.cons mh (.cons ql (.cons qh (.cons Pl (.cons Ph (.cons Nl (.cons Nh (.cons cl (.cons ch (.cons sl (.cons sh .nil)))))))))))))) = ((core3 b W (sh, sl) (ch, cl) (Nh, Nl) (Ph, Pl) (qh, ql) (mh, ml) (Dh, Dl)).1.1, (core3 b W (sh, sl) (ch, cl) (Nh, Nl) (Ph, Pl) (qh, ql) (mh, ml) (Dh, Dl)).1.2, (core3 b W (sh, sl) (ch, cl) (Nh, Nl) (Ph, Pl) (qh, ql) (mh, ml) (Dh, Dl)).2.1, (core3 b W (sh, sl) (ch, cl) (Nh, Nl) (Ph, Pl) (qh, ql) (mh, ml) (Dh, Dl)).2.2, ()) := by
  rw [core3_eq]
  unfold core3B core3I
  dsimp only
  refine (note_ev _ _).trans ?_
  refine unpack2_ev (show _ = tP (pMul b (sh, sl) (sh, sl)) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (sh, sl) (sh, sl) = v1
  refine unpack2_ev (show _ = tP (pMul b (ch, cl) (ch, cl)) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (ch, cl) (ch, cl) = v2
  refine unpack2_ev (show _ = tP (pMul b (qh, ql) v1) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (qh, ql) v1 = v3
  refine unpack2_ev (show _ = tP (pAd2 v2 v3) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 v2 v3 = v4
  refine unpack2_ev (show _ = tP (kPr b (Nh, Nl) (Ph, Pl) (Dh, Dl) v1) from kPrC_eval b _ _ _ _ _ _ _ _ _) ?_
  generalize kPr b (Nh, Nl) (Ph, Pl) (Dh, Dl) v1 = v5
  refine unpack2_ev (show _ = tP (pAd2 v1 v2) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 v1 v2 = v6
  refine unpack2_ev (show _ = tP (pMul b (Ph, Pl) v1) from pMulC_eval b _ _ _ _ _) ?_
  generalize pMul b (Ph, Pl) v1 = v7
  refine unpack2_ev (show _ = tP (pAd2 v2 v7) from pAd2C_eval _ _ _ _ _) ?_
  generalize pAd2 v2 v7 = v8
  refine unpack11_ev (show _ = tS11 (armF b W v5 v1 v4 ⟨v2, v4, v6, v8⟩) from armFC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize armF b W v5 v1 v4 ⟨v2, v4, v6, v8⟩ = a
  exact coreEC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem core3C_eval {Γ : List Ty} (b : Bool) (W : L64Words) (sh sl ch cl Nh Nl Ph Pl qh ql mh ml Dh Dl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪core3C b W sh sl ch cl Nh Nl Ph Pl qh ql mh ml Dh Dl⟫ = ((core3 b W (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Dh⟫, ⟪Dl⟫)).1.1, (core3 b W (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Dh⟫, ⟪Dl⟫)).1.2, (core3 b W (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Dh⟫, ⟪Dl⟫)).2.1, (core3 b W (⟪sh⟫, ⟪sl⟫) (⟪ch⟫, ⟪cl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪Ph⟫, ⟪Pl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Dh⟫, ⟪Dl⟫)).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (core3B_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.Ellint3.F64
