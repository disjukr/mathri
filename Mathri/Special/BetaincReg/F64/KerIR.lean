/-
The program of the kernel of the binary64 `betainc_reg` for a parameter below 8: `kFC` (`I_x(A, B)` over its front factor), `kRC` (the paths
put together) and `ker1C`. The start of the recurrence is a parameter, `StE`.
-/
module

public import Mathri.Special.BetaincReg.F64.SerIR
public import Mathri.Special.BetaincReg.F64.SmallIR
public import Mathri.Special.BetaincReg.F64.Ker1
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-! ## Small parts -/

def lgC {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) (nm b "betainc_log2") .dontCare (lg2C b (v# 1) (v# 0)) (.tcons ph (.tcons pl .tnil))

theorem lgC_eval {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    (lgC b ph pl).evalP rwPool ρ = tP (lg2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (lg2C_eval b _ _ _)

/-- `lamP`, on `[B, al, ah]`. -/
def lamPB : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "A + (B - 1)/2.") <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (t2sC (.mul64 (v# 0) (.f64 0x3fe0000000000000)) (.f64 0xbfe0000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (t2sC (v# 4) (v# 1)) <|
  pF2C (v# 1) (.add64 (v# 0) (.add64 (v# 5) (v# 2)))

@[inherit_doc lamPB]
def lamPC {Γ : List Ty} (ah al B : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["ah", "al", "B"]) "betainc_centre" .hot lamPB (.tcons ah (.tcons al (.tcons B .tnil)))

theorem lamPC_eval {Γ : List Ty} (ah al B : Exp Γ .f64) (ρ : Env Γ) :
    (lamPC ah al B).evalP rwPool ρ = tP (lamP (ah.evalP rwPool ρ, al.evalP rwPool ρ) (B.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [lamPB, lamP, hbP, t2sC_eval, pF2C_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

/-- `smX` and `smB`, on `[B, yl, yh, Sl, Sh, n, Ll, Lh]`. -/
def smPB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The small form: log2 of T and B*H, 1 - I = 1 - T*(1 + B*H).") <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (lnFC b (v# 0) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (pAd2C (v# 9) (v# 8) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["xh", "xl"]) (pMulDC b (v# 1) (v# 0) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (smBC b (v# 10) (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc smPB]
def smPC {Γ : List Ty} (b : Bool) (Lh Ll n Sh Sl yh yl B : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Lh", "Ll", "n", "Sh", "Sl", "yh", "yl", "B"]) (nm b "betainc_small") .dontCare
    (smPB b) (.tcons Lh (.tcons Ll (.tcons n (.tcons Sh (.tcons Sl (.tcons yh (.tcons yl (.tcons B .tnil))))))))

theorem smPC_eval {Γ : List Ty} (b : Bool) (Lh Ll n Sh Sl yh yl B : Exp Γ .f64) (ρ : Env Γ) : (smPC b Lh Ll n Sh Sl yh yl B).evalP rwPool ρ =
    tQ (smX b (Lh.evalP rwPool ρ, Ll.evalP rwPool ρ) (lnF b (B.evalP rwPool ρ) (n.evalP rwPool ρ)) (B.evalP rwPool ρ),
      smB b (Sh.evalP rwPool ρ, Sl.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (B.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [smPB, smX, lnFC_eval, smBC_eval, pMulDC_eval, pAd2C_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get]

/-- `scD`. -/
def scDIR {Γ : List Ty} (k : Exp Γ .u64) (v : Exp Γ .f64) : Exp Γ .f64 :=
  .mul64 (.mul64 v (smP2IR (.iadd (.shr k 1) (.word 1024#64)))) (smP2IR (.iadd (.isub k (.shr k 1)) (.word 1024#64)))

theorem scDIR_eval {Γ : List Ty} (k : Exp Γ .u64) (v : Exp Γ .f64) (ρ : Env Γ) :
    (scDIR k v).evalP rwPool ρ = scD (k.evalP rwPool ρ) (v.evalP rwPool ρ) := rfl

/-! ## `I_x(A, B)` over its front factor -/

/-- The program of a start `StF`. -/
abbrev StE := ∀ {Γ : List Ty}, (β lh ll ah al yh yl wh wl xh xl R : Exp Γ .f64) → Exp Γ (.tup [.f64, .f64, .f64, .f64])

def StEv (I : StE) (St : StF) : Prop := ∀ {Γ : List Ty} (β lh ll ah al yh yl wh wl xh xl R : Exp Γ .f64) (ρ : Env Γ),
  (I β lh ll ah al yh yl wh wl xh xl R).evalP rwPool ρ = tQ (St (β.evalP rwPool ρ) (lh.evalP rwPool ρ, ll.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ)
    (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (wh.evalP rwPool ρ, wl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (R.evalP rwPool ρ))

/-- `kF`, on `[q, xl, xh, yl, yh, al, ah, B]`. -/
def kFB (b : Bool) (I : StE) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "I_x(A, B) over its front factor: from B less an integer, in (0, 1], up by the recurrence in B.") <|
  .let_ "r" (.sub64 (.add64 (v# 7) (.f64 0x4338000000000000)) (.f64 0x4338000000000000)) <|
  .let_ "m" (.ite (.lt64 (v# 0) (v# 8)) (v# 0) (.sub64 (v# 0) (.f64 0x3ff0000000000000))) <|
  .let_ "beta" (.sub64 (v# 9) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pMulC b (v# 7) (v# 6) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lamPC (v# 11) (v# 10) (v# 2)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
    (I (v# 4) (v# 1) (v# 0) (v# 13) (v# 12) (v# 11) (v# 10) (v# 3) (v# 2) (v# 9) (v# 8) (.mul64 (v# 1) (v# 7))) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
    (dnGo b 7 0 (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
        (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ .zero)))
          (.succ (.succ .zero)) (.succ .zero) .zero) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulDC b (v# 3) (v# 2) (v# 22)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pMulC b (v# 3) (v# 2) (v# 13) (v# 12)) <|
  pDivNC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc kFB]
def kFC {Γ : List Ty} (b : Bool) (I : StE) (B ah al yh yl xh xl q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["B", "ah", "al", "yh", "yl", "xh", "xl", "q"]) (nm b "betainc_ratio") .dontCare
    (kFB b I) (.tcons B (.tcons ah (.tcons al (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons q .tnil))))))))

theorem kFB_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (B q : Binary64) (a y x : Pair) :
    (kFB b I).evalP rwPool (.cons q (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 (.cons a.2 (.cons a.1 (.cons B .nil)))))))) = tP (kF b St B a y x q) := by
  have e : (if B + d64 0x4338000000000000 - d64 0x4338000000000000 < B then B + d64 0x4338000000000000 - d64 0x4338000000000000
      else B + d64 0x4338000000000000 - d64 0x4338000000000000 - d64 0x3ff0000000000000) = uR B := rfl
  simp only [d64] at e
  simp only [kFB, hI _ _ _ _ _ _ _ _ _ _ _ _ _, dnGo_eval, pMulC_eval, pMulDC_eval, pDivNC_eval, lamPC_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq, e]
  simp only [kF, dnF]

theorem kFC_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (B ah al yh yl xh xl q : Exp Γ .f64) (ρ : Env Γ) :
    (kFC b I B ah al yh yl xh xl q).evalP rwPool ρ = tP (kF b St (B.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (q.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kFB_eval b hI _ _ (_, _) (_, _) (_, _))

/-! ## The paths put together -/

/-- `KR` as the value of a tuple. -/
abbrev tK (r : KR) : (Ty.tup [.f64, .f64, .u64, .bool]).denote := (r.1, r.2.1, r.2.2.1, r.2.2.2, ())

/-- Both parameters below 8, the small form or the series: `T` the small form's `1 - I`, `f` the series. -/
def kLo (b sm : Bool) (T : Pair) (D : Binary64 × Binary64 × BitVec 64) (p f x8 : Pair) : KR :=
  let d := (D.1, D.2.1)
  let w := if sm then T else pAd2 (d64 0x3ff0000000000000, d64 0) (scP D.2.2 (pNeg (pMul b (pMul b d f) x8)))
  let r := pAd2 w (scP D.2.2 (pMul b d p))
  (r.1, r.2, 2048#64, false)

/-- `kLo`, on `[gl, gh, fl, fh, pl, ph, k, dl, dh, tl, th, sm]`. -/
def kLoB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .f64, .bool] (.tup [.f64, .f64, .u64, .bool]) :=
  .note (.rem "I_x(a, b) = D*p + I_x(a + 8, b), and the last is 1 - I_y(b, a + 8), of the small form (th + tl) or of the series (D*f*x^8).") <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (.ite (v# 11) (.tcons (v# 10) (.tcons (v# 9) .tnil))
    (.unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulC b (v# 8) (v# 7) (v# 3) (v# 2)) <|
      .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (pMulC b (v# 1) (v# 0) (v# 3) (v# 2)) <|
      pAd2C (.f64 0x3ff0000000000000) (.f64 0) (scDIR (v# 10) (.neg64 (v# 1))) (scDIR (v# 10) (.neg64 (v# 0))))) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 10) (v# 9) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pAd2C (v# 3) (v# 2) (scDIR (v# 10) (v# 1)) (scDIR (v# 10) (v# 0))) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (.word 2048#64) (.tcons (.bconst false) .tnil)))

@[inherit_doc kLoB]
def kLoC {Γ : List Ty} (b : Bool) (sm : Exp Γ .bool) (th tl dh dl : Exp Γ .f64) (k : Exp Γ .u64) (ph pl fh fl gh gl : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.bool, .f64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["small", "th", "tl", "dh", "dl", "k", "ph", "pl", "fh", "fl", "gh", "gl"]) (nm b "betainc_both_low") .hot
    (kLoB b) (.tcons sm (.tcons th (.tcons tl (.tcons dh (.tcons dl (.tcons k (.tcons ph (.tcons pl (.tcons fh (.tcons fl (.tcons gh (.tcons gl .tnil))))))))))))

theorem kLoB_eval (b sm : Bool) (T : Pair) (D : Binary64 × Binary64 × BitVec 64) (p f x8 : Pair) :
    (kLoB b).evalP rwPool (.cons x8.2 (.cons x8.1 (.cons f.2 (.cons f.1 (.cons p.2 (.cons p.1 (.cons D.2.2 (.cons D.2.1 (.cons D.1 (.cons T.2 (.cons T.1
      (.cons sm .nil)))))))))))) = tK (kLo b sm T D p f x8) := by
  unfold kLoB kLo
  cases sm <;>
    simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, tP, tK, Bool.false_eq_true, ite_true, ite_false, pMulC_eval, pAd2C_eval, scDIR_eval, scP, pNeg, d64]

theorem kLoC_eval {Γ : List Ty} (b : Bool) (sm : Exp Γ .bool) (th tl dh dl : Exp Γ .f64) (k : Exp Γ .u64) (ph pl fh fl gh gl : Exp Γ .f64) (ρ : Env Γ) :
    (kLoC b sm th tl dh dl k ph pl fh fl gh gl).evalP rwPool ρ =
      tK (kLo b (sm.evalP rwPool ρ) (th.evalP rwPool ρ, tl.evalP rwPool ρ) (dh.evalP rwPool ρ, dl.evalP rwPool ρ, k.evalP rwPool ρ)
        (ph.evalP rwPool ρ, pl.evalP rwPool ρ) (fh.evalP rwPool ρ, fl.evalP rwPool ρ) (gh.evalP rwPool ρ, gl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kLoB_eval b _ (_, _) (_, _, _) (_, _) (_, _) (_, _))

/-- Both parameters below 8, `I_x(a + 8, b)` found directly. -/
def kHi (b : Bool) (D : Binary64 × Binary64 × BitVec 64) (p f x8 : Pair) : KR :=
  let r := pMul b (D.1, D.2.1) (pAd2 p (pMul b f x8))
  (r.1, r.2, D.2.2, false)

/-- `kHi`, on `[gl, gh, fl, fh, pl, ph, k, dl, dh]`. -/
def kHiB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64, .f64] (.tup [.f64, .f64, .u64, .bool]) :=
  .note (.rem "I_x(a, b) = D*p + I_x(a + 8, b), and the last is D*f*x^8.") <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (pMulC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pMulC b (v# 12) (v# 11) (v# 1) (v# 0)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 12) (.tcons (.bconst false) .tnil)))

@[inherit_doc kHiB]
def kHiC {Γ : List Ty} (b : Bool) (dh dl : Exp Γ .f64) (k : Exp Γ .u64) (ph pl fh fl gh gl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.f64, .f64, .u64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["dh", "dl", "k", "ph", "pl", "fh", "fl", "gh", "gl"]) (nm b "betainc_both_high") .hot
    (kHiB b) (.tcons dh (.tcons dl (.tcons k (.tcons ph (.tcons pl (.tcons fh (.tcons fl (.tcons gh (.tcons gl .tnil)))))))))

theorem kHiB_eval (b : Bool) (D : Binary64 × Binary64 × BitVec 64) (p f x8 : Pair) :
    (kHiB b).evalP rwPool (.cons x8.2 (.cons x8.1 (.cons f.2 (.cons f.1 (.cons p.2 (.cons p.1 (.cons D.2.2 (.cons D.2.1 (.cons D.1 .nil))))))))) =
      tK (kHi b D p f x8) := by
  simp only [kHiB, kHi, Exp.evalP, Env.pushT, List.reverseAux, Env.get, tP, tK, pMulC_eval, pAd2C_eval]

theorem kHiC_eval {Γ : List Ty} (b : Bool) (dh dl : Exp Γ .f64) (k : Exp Γ .u64) (ph pl fh fl gh gl : Exp Γ .f64) (ρ : Env Γ) :
    (kHiC b dh dl k ph pl fh fl gh gl).evalP rwPool ρ = tK (kHi b (dh.evalP rwPool ρ, dl.evalP rwPool ρ, k.evalP rwPool ρ)
        (ph.evalP rwPool ρ, pl.evalP rwPool ρ) (fh.evalP rwPool ρ, fl.evalP rwPool ρ) (gh.evalP rwPool ρ, gl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kHiB_eval b (_, _, _) (_, _) (_, _) (_, _))

/-- `kR` from the value `f` of its path. -/
def kJ (b bo sm P : Bool) (T : Pair) (D : Binary64 × Binary64 × BitVec 64) (a B : Binary64) (x f : Pair) : KR :=
  if bo then
    if (sm || P) = true then kLo b sm T D (s8F b (t2s a B) a B x) f (x8P b x) else kHi b D (s8F b (t2s a B) a B x) f (x8P b x)
  else
    let r := pMul b (D.1, D.2.1) f
    (r.1, r.2, D.2.2, P)

theorem kR_eq (b bo : Bool) (St : StF) (a B : Binary64) (ap y x : Pair) (q : Binary64) (sm P : Bool) (T : Pair) (D : Binary64 × Binary64 × BitVec 64) :
    kR b bo St a B ap y x q sm P T D = kJ b bo sm P T D a B x (if P then seF b ap B y else kF b St B ap y x q) := by
  unfold kR kJ kLo kHi
  split_ifs <;> rfl

/-- `kJ`, on `[fl, fh, xl, xh, B, a, k, dl, dh, tl, th, P, sm, bo]`. -/
def kJB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .f64, .bool, .bool, .bool] (.tup [.f64, .f64, .u64, .bool]) :=
  .ite (v# 13)
    (.note (.rem "Both parameters below 8: the value for a + 8, and 8 terms.") <|
    .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (t2sC (v# 5) (v# 4)) <|
    .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (s8FC b (v# 1) (v# 0) (v# 7) (v# 6) (v# 5) (v# 4)) <|
    .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (x8PC b (v# 7) (v# 6)) <|
    .ite (.ite (v# 18) (.bconst true) (v# 17))
      (kLoC b (v# 18) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 3) (v# 2) (v# 7) (v# 6) (v# 1) (v# 0))
      (kHiC b (v# 14) (v# 13) (v# 12) (v# 3) (v# 2) (v# 7) (v# 6) (v# 1) (v# 0)))
    (.unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulC b (v# 8) (v# 7) (v# 1) (v# 0)) <|
    .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 8) (.tcons (v# 13) .tnil))))

@[inherit_doc kJB]
def kJC {Γ : List Ty} (b : Bool) (bo sm P : Exp Γ .bool) (th tl dh dl : Exp Γ .f64) (k : Exp Γ .u64) (a B xh xl fh fl : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.bool, .bool, .bool, .f64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["both", "small", "lower", "th", "tl", "dh", "dl", "k", "a", "B", "xh", "xl", "fh", "fl"]) (nm b "betainc_join") .hot
    (kJB b) (.tcons bo (.tcons sm (.tcons P (.tcons th (.tcons tl (.tcons dh (.tcons dl (.tcons k (.tcons a (.tcons B (.tcons xh (.tcons xl
      (.tcons fh (.tcons fl .tnil))))))))))))))

theorem kJB_eval (b bo sm P : Bool) (T : Pair) (D : Binary64 × Binary64 × BitVec 64) (a B : Binary64) (x f : Pair) :
    (kJB b).evalP rwPool (.cons f.2 (.cons f.1 (.cons x.2 (.cons x.1 (.cons B (.cons a (.cons D.2.2 (.cons D.2.1 (.cons D.1
      (.cons T.2 (.cons T.1 (.cons P (.cons sm (.cons bo .nil)))))))))))))) = tK (kJ b bo sm P T D a B x f) := by
  unfold kJB kJ
  simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, pMulC_eval, t2sC_eval, s8FC_eval, x8PC_eval, kLoC_eval, kHiC_eval]
  cases bo
  · rfl
  · cases sm <;> cases P <;> rfl

theorem kJC_eval {Γ : List Ty} (b : Bool) (bo sm P : Exp Γ .bool) (th tl dh dl : Exp Γ .f64) (k : Exp Γ .u64) (a B xh xl fh fl : Exp Γ .f64) (ρ : Env Γ) :
    (kJC b bo sm P th tl dh dl k a B xh xl fh fl).evalP rwPool ρ =
      tK (kJ b (bo.evalP rwPool ρ) (sm.evalP rwPool ρ) (P.evalP rwPool ρ) (th.evalP rwPool ρ, tl.evalP rwPool ρ) (dh.evalP rwPool ρ, dl.evalP rwPool ρ, k.evalP rwPool ρ)
        (a.evalP rwPool ρ) (B.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (fh.evalP rwPool ρ, fl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kJB_eval b _ _ _ (_, _) (_, _, _) _ _ (_, _) (_, _))

end Mathri.Special.BetaincReg.F64
