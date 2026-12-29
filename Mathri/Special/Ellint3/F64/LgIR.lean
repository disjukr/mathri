/-
The terms of the halvings (`tE`, `tTay`, `tSer`, `tLog`) and the logarithm of the pole's term (`lgP` of `Mathri.Special.Ellint3.F64.Lg`) in
MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.Lg
public import Mathri.Special.Ellint3.F64.OpsIR
public import Mathri.Special.F64.EllIRArg

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- The parts of `lgP`. -/
def lgQ (b : Bool) (d y : Pair) : Pair :=
  let c := decide (d.1 < y.1)
  pNrm (pDiv b (cSel c d y) (cSel c y d))

@[inherit_doc lgQ]
def lgS (b : Bool) (q : Pair) : Pair := tTay b q (pNeg (pMul b q q))

@[inherit_doc lgQ]
def lgL (b : Bool) (W : L64Words) (d y w : Pair) : Pair := pHalf (lnp b W (pNrm (pDiv b (pMul b (pAd2 d y) (pAd2 d y)) w)))

/-- `qpF`. -/
def qpC {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (n3 b "atanh") .hot (qpIR b) (.tcons m .tnil)

theorem qpC_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : ⟪qpC b m⟫ = qpF b ⟪m⟫ :=
  qpIR_eval b rwPool _ .nil

/-- `psF`. -/
def psC {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (n3 b "atanh_low") .hot (psIR b) (.tcons m .tnil)

theorem psC_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : ⟪psC b m⟫ = psF b ⟪m⟫ :=
  psIR_eval b rwPool _ .nil

/-- `tE`. -/
def tEB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (rMulC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  pMulC b (v# 1) (v# 0) (v# 3) (v# 2)

@[inherit_doc tEB]
def tEC {Γ : List Ty} (b : Bool) (Kh Kl dh dl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "dh", "dl"]) (n3 b "arg") .hot (tEB b) (.tcons Kh (.tcons Kl (.tcons dh (.tcons dl .tnil))))

theorem tEB_eval (b : Bool) (Kh Kl dh dl : Binary64) :
    (tEB b).evalP rwPool (.cons dl (.cons dh (.cons Kl (.cons Kh .nil)))) = tP (tE b (Kh, Kl) (dh, dl)) := by
  cel_eval [tEB, pMulC_eval, rMulC_eval]

theorem tEC_eval {Γ : List Ty} (b : Bool) (Kh Kl dh dl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tEC b Kh Kl dh dl⟫ = tP (tE b (⟪Kh⟫, ⟪Kl⟫) (⟪dh⟫, ⟪dl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tEB_eval b _ _ _ _)

/-- `tTay`. -/
def tTayB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "d*(1 - e/3 + e^2/5 - ...)") <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (rMulC b (v# 1) (v# 0) (.f64 0xbfd5555555555555) (.f64 0xbc75555555555555)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 1) (pFmIR b (.mul64 (v# 3) (v# 3)) (qpC b (v# 3)) (v# 0))) <|
  rMulC b (v# 7) (v# 6) (v# 1) (v# 0)

@[inherit_doc tTayB]
def tTayC {Γ : List Ty} (b : Bool) (dh dl eh el : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["dh", "dl", "eh", "el"]) (n3 b "taylor") .hot (tTayB b) (.tcons dh (.tcons dl (.tcons eh (.tcons el .tnil))))

theorem tTayB_eval (b : Bool) (dh dl eh el : Binary64) :
    (tTayB b).evalP rwPool (.cons el (.cons eh (.cons dl (.cons dh .nil)))) = tP (tTay b (dh, dl) (eh, el)) := by
  cel_eval [tTayB, pAd2C_eval, rMulC_eval, qpC_eval]

theorem tTayC_eval {Γ : List Ty} (b : Bool) (dh dl eh el : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tTayC b dh dl eh el⟫ = tP (tTay b (⟪dh⟫, ⟪dl⟫) (⟪eh⟫, ⟪el⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tTayB_eval b _ _ _ _)

/-- `tSer`. -/
def tSerB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "As ellint_3_taylor, for a small e = K*d^2.") <|
  .let_ "e" (.mul64 (v# 3) (.mul64 (v# 1) (v# 1))) <|
  pF2C (v# 2) (pFmIR b (.mul64 (v# 2) (v# 0)) (psC b (v# 0)) (v# 1))

@[inherit_doc tSerB]
def tSerC {Γ : List Ty} (b : Bool) (Kh Kl dh dl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "dh", "dl"]) (n3 b "taylor_low") .hot (tSerB b) (.tcons Kh (.tcons Kl (.tcons dh (.tcons dl .tnil))))

theorem tSerB_eval (b : Bool) (Kh Kl dh dl : Binary64) :
    (tSerB b).evalP rwPool (.cons dl (.cons dh (.cons Kl (.cons Kh .nil)))) = tP (tSer b (Kh, Kl) (dh, dl)) := by
  cel_eval [tSerB, pF2C_eval, psC_eval]

theorem tSerC_eval {Γ : List Ty} (b : Bool) (Kh Kl dh dl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tSerC b Kh Kl dh dl⟫ = tP (tSer b (⟪Kh⟫, ⟪Kl⟫) (⟪dh⟫, ⟪dl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tSerB_eval b _ _ _ _)

/-- `lnp`. -/
def lnpB (b : Bool) (W : L64Words) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lnC b W (v# 1)) <|
  pF2C (v# 1) (.add64 (v# 0) (.div64 (v# 2) (v# 3)))

@[inherit_doc lnpB]
def lnpC {Γ : List Ty} (b : Bool) (W : L64Words) (Yh Yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["Yh", "Yl"]) (n3 b "log") .hot (lnpB b W) (.tcons Yh (.tcons Yl .tnil))

theorem lnpB_eval (b : Bool) (W : L64Words) (Yh Yl : Binary64) :
    (lnpB b W).evalP rwPool (.cons Yl (.cons Yh .nil)) = tP (lnp b W (Yh, Yl)) := by
  cel_eval [lnpB, pF2C_eval, lnC_eval]

theorem lnpC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Yh Yl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪lnpC b W Yh Yl⟫ = tP (lnp b W (⟪Yh⟫, ⟪Yl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (lnpB_eval b W _ _)

/-- `tLog`. -/
def tLogB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "d*atanh(r)/r, r = sqrt(-e), by the logarithm of (1 + r)^2/(1 - r^2).") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pSqrtC b (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (rMulC b (.mul64 (v# 1) (.f64 0x4000000000000000)) (.mul64 (v# 0) (.f64 0x4000000000000000)) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (rMulC b (v# 1) (v# 0) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pSqrtC b (.neg64 (v# 7)) (.neg64 (v# 6))) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (pDivC b (v# 1) (v# 0) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Yh", "Yl"]) (pF2C (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Lh", "Ll"]) (lnpC b W (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pDivC b (v# 1) (v# 0) (.mul64 (v# 11) (.f64 0x4000000000000000)) (.mul64 (v# 10) (.f64 0x4000000000000000))) <|
  rMulC b (v# 23) (v# 22) (v# 1) (v# 0)

@[inherit_doc tLogB]
def tLogC {Γ : List Ty} (b : Bool) (W : L64Words) (ph pl qh ql dh dl eh el : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql", "dh", "dl", "eh", "el"]) (n3 b "far_term") .hot (tLogB b W) (.tcons ph (.tcons pl (.tcons qh (.tcons ql (.tcons dh (.tcons dl (.tcons eh (.tcons el .tnil))))))))

theorem tLogB_eval (b : Bool) (W : L64Words) (ph pl qh ql dh dl eh el : Binary64) :
    (tLogB b W).evalP rwPool (.cons el (.cons eh (.cons dl (.cons dh (.cons ql (.cons qh (.cons pl (.cons ph .nil)))))))) = tP (tLog b W (ph, pl) (qh, ql) (dh, dl) (eh, el)) := by
  cel_eval [tLogB, pF2C_eval, pAd2C_eval, pMulC_eval, pDivC_eval, pSqrtC_eval, rMulC_eval, lnpC_eval]

theorem tLogC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (ph pl qh ql dh dl eh el : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tLogC b W ph pl qh ql dh dl eh el⟫ = tP (tLog b W (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫) (⟪dh⟫, ⟪dl⟫) (⟪eh⟫, ⟪el⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tLogB_eval b W _ _ _ _ _ _ _ _)

/-- `lgQ`. -/
def lgQB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The smaller over the larger.") <|
  .let_ "c" (.lt64 (v# 3) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (.ite (v# 0) (v# 4) (v# 2)) (.ite (v# 0) (v# 3) (v# 1)) (.ite (v# 0) (v# 2) (v# 4)) (.ite (v# 0) (v# 1) (v# 3))) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc lgQB]
def lgQC {Γ : List Ty} (b : Bool) (dh dl yh yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["dh", "dl", "yh", "yl"]) (n3 b "pole_ratio") .hot (lgQB b) (.tcons dh (.tcons dl (.tcons yh (.tcons yl .tnil))))

theorem lgQB_eval (b : Bool) (dh dl yh yl : Binary64) :
    (lgQB b).evalP rwPool (.cons yl (.cons yh (.cons dl (.cons dh .nil)))) = tP (lgQ b (dh, dl) (yh, yl)) := by
  cel_eval [lgQB, pF2C_eval, pDivC_eval]

theorem lgQC_eval {Γ : List Ty} (b : Bool) (dh dl yh yl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪lgQC b dh dl yh yl⟫ = tP (lgQ b (⟪dh⟫, ⟪dl⟫) (⟪yh⟫, ⟪yl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (lgQB_eval b _ _ _ _)

/-- `lgS`. -/
def lgSB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  tTayC b (v# 3) (v# 2) (.neg64 (v# 1)) (.neg64 (v# 0))

@[inherit_doc lgSB]
def lgSC {Γ : List Ty} (b : Bool) (qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["qh", "ql"]) (n3 b "pole_low") .hot (lgSB b) (.tcons qh (.tcons ql .tnil))

theorem lgSB_eval (b : Bool) (qh ql : Binary64) :
    (lgSB b).evalP rwPool (.cons ql (.cons qh .nil)) = tP (lgS b (qh, ql)) := by
  cel_eval [lgSB, pMulC_eval, tTayC_eval]

theorem lgSC_eval {Γ : List Ty} (b : Bool) (qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪lgSC b qh ql⟫ = tP (lgS b (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (lgSB_eval b _ _)

/-- `lgL`. -/
def lgLB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (pDivC b (v# 1) (v# 0) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Yh", "Yl"]) (pF2C (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Lh", "Ll"]) (lnpC b W (v# 1) (v# 0)) <|
  pHalfC (v# 1) (v# 0)

@[inherit_doc lgLB]
def lgLC {Γ : List Ty} (b : Bool) (W : L64Words) (dh dl yh yl wh wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["dh", "dl", "yh", "yl", "wh", "wl"]) (n3 b "pole_log") .hot (lgLB b W) (.tcons dh (.tcons dl (.tcons yh (.tcons yl (.tcons wh (.tcons wl .tnil))))))

theorem lgLB_eval (b : Bool) (W : L64Words) (dh dl yh yl wh wl : Binary64) :
    (lgLB b W).evalP rwPool (.cons wl (.cons wh (.cons yl (.cons yh (.cons dl (.cons dh .nil)))))) = tP (lgL b W (dh, dl) (yh, yl) (wh, wl)) := by
  cel_eval [lgLB, pF2C_eval, pAd2C_eval, pHalfC_eval, pMulC_eval, pDivC_eval, lnpC_eval]

theorem lgLC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (dh dl yh yl wh wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪lgLC b W dh dl yh yl wh wl⟫ = tP (lgL b W (⟪dh⟫, ⟪dl⟫) (⟪yh⟫, ⟪yl⟫) (⟪wh⟫, ⟪wl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (lgLB_eval b W _ _ _ _ _ _)

/-- `lgP`. -/
def lgPB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "log((d + y)^2/w)/2 for d, y > 0 and w = |d^2 - y^2|: of a ratio below .4146 by the series of atanh.") <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (lgQC b (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .ite (.lt64 (v# 1) (.f64 0x3fda88ce703afb7f)) (lgSC b (v# 1) (v# 0)) (lgLC b W (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2))

@[inherit_doc lgPB]
def lgPC {Γ : List Ty} (b : Bool) (W : L64Words) (dh dl yh yl wh wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["dh", "dl", "yh", "yl", "wh", "wl"]) (n3 b "lg") .cold (lgPB b W) (.tcons dh (.tcons dl (.tcons yh (.tcons yl (.tcons wh (.tcons wl .tnil))))))

theorem lgPB_eval (b : Bool) (W : L64Words) (dh dl yh yl wh wl : Binary64) :
    (lgPB b W).evalP rwPool (.cons wl (.cons wh (.cons yl (.cons yh (.cons dl (.cons dh .nil)))))) = tP (lgP b W (dh, dl) (yh, yl) (wh, wl)) := by
  simp only [lgPB, lgQC_eval, lgSC_eval, lgLC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  exact arm_ev rfl rfl

theorem lgPC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (dh dl yh yl wh wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪lgPC b W dh dl yh yl wh wl⟫ = tP (lgP b W (⟪dh⟫, ⟪dl⟫) (⟪yh⟫, ⟪yl⟫) (⟪wh⟫, ⟪wl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (lgPB_eval b W _ _ _ _ _ _)

end Mathri.Special.Ellint3.F64
