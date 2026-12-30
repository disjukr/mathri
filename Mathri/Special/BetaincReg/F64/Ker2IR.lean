/-
The program of the kernel of the binary64 `betainc_reg` for two parameters of at least 8 (`K2`): the low side `lowK` (`lowKC`) and `K2IR`.
-/
module

public import Mathri.Special.BetaincReg.F64.Ker2
public import Mathri.Special.BetaincReg.F64.SideIR
public import Mathri.Special.BetaincReg.F64.Exp2IR
public import Mathri.Special.BetaincReg.F64.PhiIR
public import Mathri.Special.BetaincReg.F64.SRowIR
public import Mathri.Special.BetaincReg.F64.Frac2IR
import Mathri.Special.BetaincReg.F64.IREv
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

private theorem ev_sqrt {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) : (Exp.sqrt64 a).evalP rwPool ρ = ExecFloat.Binary.sqrt (a.evalP rwPool ρ : Binary64) := id rfl

/-! ## The row of the fraction -/

/-- `frRow` of the low side, on `[g1, f1, ml, mh, zl, zh, sh, rl, rh, bs, as, f, e, dl, dh, yl, yh, xh, c, a, El, Eh]`: `z` is `x` scaled, `m = (a + c)·z`. -/
def lfB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]
    (.tup [.f64, .f64, .u64]) :=
  .note (.rem "The front factor x^a*y^c/(a + c)^... from Stirling's formula, times a continued fraction.") <|
  .let_ "ia" (.div64 (.f64 0x3ff0000000000000) (v# 19)) <|
  .let_ "ic" (.div64 (.f64 0x3ff0000000000000) (v# 19)) <|
  .let_ "st" (.sub64 (.sub64 (sdlC b (.div64 (v# 14) (v# 10))) (sdlC b (v# 1))) (sdlC b (v# 0))) <|
  .let_ "L" (.neg64 (v# 17)) <|
  .let_ "sg" (.sqrt64 (.div64 (.f64 0x3ff0000000000000) (.add64 (v# 3) (v# 2)))) <|
  .let_ "is" (.div64 (.f64 0x3ff0000000000000) (.ite (.lt64 (v# 0) (v# 1)) (v# 1) (v# 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (f2DLC b (v# 18) (v# 16) (v# 15) (v# 23) (.mul64 (v# 23) (v# 18)) (.add64 (v# 16) (v# 12)) (v# 0) (.mul64 (v# 0)
      (v# 17)) (v# 2) (.add64 (.f64 0x3ff0000000000000) (v# 22))) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (pAd2C (v# 4) (.neg64 (v# 21)) (.f64 0x3ff0000000000000) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (f2QC b (v# 22) (v# 20) (v# 19) (v# 10) (v# 4) (v# 15) (v# 14) (v# 26) (v# 25) (v# 1) (v# 0) (v# 13) (v# 12)
      (v# 3) (v# 2)) <|
  .let_ "less" (.lt64 (v# 31) (v# 30)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pDivNC b (.ite (v# 0) (v# 22) (v# 23)) (.f64 0) (v# 21) (v# 20)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulDC b (v# 1) (v# 0) (.ite (v# 2) (v# 25) (v# 24))) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pSqrtNC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulDC b (.mul64 (v# 1) (v# 20)) (.mul64 (v# 0) (v# 20)) (v# 13)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (v# 1) (v# 0) (.f64 0x3fd9884533d43651) (.f64 0xbc7cbc0d30ebfd15)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (t2sC (.neg64 (v# 44)) (.sub64 (v# 20) (v# 43))) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 1) (v# 0) (.f64 0x3ff71547652b82fe) (.f64 0x3c7777d0ffda0d24)) <|
  .unpack (ts := [.f64, .f64, .u64]) (names := ["Dh", "Dl", "k"]) (x2C b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (v# 2) (v# 1) (v# 8) (v# 7)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (v# 1) (v# 0) (v# 21) (v# 20)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 4) .tnil))

@[inherit_doc lfB]
def lfKC {Γ : List Ty} (b : Bool) (Eh El a c xh yh yl dh dl e f as bs rh rl sh zh zl mh ml f1 g1 : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["Eh", "El", "a", "c", "xh", "yh", "yl", "dh", "dl", "e", "f", "as", "bs", "rh", "rl", "sh", "zh", "zl", "mh", "ml", "f1", "g1"])
        (nm b "betainc_frac_form") .hot
    (lfB b) (.tcons Eh (.tcons El (.tcons a (.tcons c (.tcons xh (.tcons yh (.tcons yl (.tcons dh (.tcons dl (.tcons e (.tcons f (.tcons as (.tcons bs (.tcons rh
      (.tcons rl (.tcons sh (.tcons zh (.tcons zl (.tcons mh (.tcons ml (.tcons f1 (.tcons g1 .tnil))))))))))))))))))))))

/-- The value of `lfB`. -/
noncomputable def lfV (b : Bool) (a c e f f1 g1 : Binary64) (x y d E : Pair) : Pair × BitVec 64 :=
  frRow b E (lfDl b a c e (t2s (a * e) (c * e))) (lfG b a c e f1 (t2s (a * e) (c * e))) (lfI a c d.1)
    (f2Q b (lfC a c e f x y d) (lfK b a c e f1 g1 x y d) (f2DL b (lfC a c e f x y d)).1 (f2DL b (lfC a c e f x y d)).2)

theorem lfB_eval (b : Bool) (a c e f f1 g1 : Binary64) (x y d E : Pair) :
    (lfB b).evalP rwPool (.cons g1 (.cons f1 (.cons (pMul b (t2s (a * e) (c * e)) (lowXs x f1)).2 (.cons (pMul b (t2s (a * e) (c * e)) (lowXs x f1)).1
      (.cons (lowXs x f1).2 (.cons (lowXs x f1).1 (.cons (d.1 * e) (.cons (t2s (a * e) (c * e)).2 (.cons (t2s (a * e) (c * e)).1 (.cons (c * e) (.cons (a * e)
          (.cons f (.cons e
        (.cons d.2 (.cons d.1 (.cons y.2 (.cons y.1 (.cons x.1 (.cons c (.cons a (.cons E.2 (.cons E.1 .nil)))))))))))))))))))))) = tR (lfV b a c e f f1 g1 x y d E) := by
  have o : dK 1 = d64 0x3ff0000000000000 := rfl
  unfold lfB lfV frRow frEx lfDl lfG
  rw [← f2Q_cc b (lfC a c e f x y d)]
  unfold lfC lfK lfI ldC pNeg pSc iln2P rt2pP
  simp only [iteL, o]
  generalize lowXs x f1 = Z
  generalize t2s (a * e) (c * e) = R
  ir_ev [ev_sqrt, sdlC_eval, f2DLC_eval, f2QC_eval, t2sC_eval, x2C_eval, pDivNC_eval, pMulDC_eval, pSqrtNC_eval, pMulC_eval, pAd2C_eval]

theorem lfKC_ev {Γ : List Ty} (b : Bool) (Eh El a c xh yh yl dh dl e f as bs rh rl sh zh zl mh ml f1 g1 : Exp Γ .f64) (ρ : Env Γ) :
    (lfKC b Eh El a c xh yh yl dh dl e f as bs rh rl sh zh zl mh ml f1 g1).evalP rwPool ρ =
      (lfB b).evalP rwPool (.cons (g1.evalP rwPool ρ) (.cons (f1.evalP rwPool ρ) (.cons (ml.evalP rwPool ρ) (.cons (mh.evalP rwPool ρ) (.cons (zl.evalP rwPool ρ)
          (.cons (zh.evalP rwPool ρ) (.cons (sh.evalP rwPool ρ) (.cons (rl.evalP rwPool ρ) (.cons (rh.evalP rwPool ρ) (.cons (bs.evalP rwPool ρ)
          (.cons (as.evalP rwPool ρ) (.cons (f.evalP rwPool ρ) (.cons (e.evalP rwPool ρ) (.cons (dl.evalP rwPool ρ) (.cons (dh.evalP rwPool ρ)
          (.cons (yl.evalP rwPool ρ) (.cons (yh.evalP rwPool ρ) (.cons (xh.evalP rwPool ρ) (.cons (c.evalP rwPool ρ) (.cons (a.evalP rwPool ρ)
          (.cons (El.evalP rwPool ρ) (.cons (Eh.evalP rwPool ρ) .nil)))))))))))))))))))))) :=
  call_ev _ _ _ _ _ ρ

/-! ## The low side -/

/-- The value 0. -/
def zR {Γ : List Ty} : Exp Γ (.tup [.f64, .f64, .u64]) := .tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 2048#64) .tnil))

/-- `lowK`, on `[dl, dh, yl, yh, xl, xh, g1, f1, f, e, c, a]`. -/
def lowKB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .u64]) :=
  .note (.rem "I_x(a, c) = (rh + rl)*2^(k - 2048) for x at most the mean, D = dh + dl = (a + c)*x - a <= 0. e = 1/f scales a and c, f1 = 1/g1 scales x.") <|
  .let_ "as" (.mul64 (v# 11) (v# 9)) <|
  .let_ "bs" (.mul64 (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (t2sC (v# 1) (v# 0)) <|
  .let_ "zh" (.mul64 (v# 9) (v# 11)) <|
  .let_ "zl" (.mul64 (v# 9) (v# 12)) <|
  .let_ "small" (.lt64 (v# 1) (.f64 0x08f0000000000000)) <|
  .let_ "zh" (.ite (v# 0) (.f64 0x08f0000000000000) (v# 2)) <|
  .let_ "zl" (.ite (v# 1) (.f64 0) (v# 2)) <|
  .let_ "sh" (.mul64 (v# 10) (v# 18)) <|
  .let_ "sl" (.mul64 (v# 10) (v# 19)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 8) (v# 7) (v# 3) (v# 2)) <|
  .let_ "af" (.mul64 (v# 12) (v# 20)) <|
  .let_ "k" (.sub64 (v# 12) (v# 4)) <|
  .note (.rem "Far below the mean the value is less than 2^-1480: from the exponent's bound D^2/(2 min(a, c - D)), or from (a + c)*x/a itself.") <|
  .ite (.ite (.lt64 (.mul64 (.f64 0x40a4500000000000) (.ite (.lt64 (v# 14) (v# 0)) (v# 14) (v# 0))) (.mul64 (.neg64 (v# 16)) (.neg64 (v# 5)))) (.bconst true)
      (.lt64 (v# 3) (.mul64 (v# 1) (.f64 0x2f10000000000000)))) (zR) <|
  .note (.rem "E = a*phi(D/a) + c*phi(-D/c), phi(u) = u - log(1 + u).") <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (pDivNC b (v# 3) (v# 2) (v# 1) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pDivNC b (v# 7) (v# 6) (v# 16) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pDivNC b (.neg64 (v# 9)) (.neg64 (v# 8)) (v# 17) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Eh", "El"]) (ephC b (v# 24) (v# 23) (v# 34) (v# 5) (v# 4) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Fh", "Fl"]) (ephC b (.neg64 (v# 26)) (.neg64 (v# 25)) (v# 35) (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Eh", "El"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .ite (.lt64 (.f64 0x4092c00000000000) (v# 1)) (zR) <|
  .note (.rem "Near the mean, for a and c at least 32: a uniform form.") <|
  .let_ "cc" (.add64 (.div64 (.f64 0x3ff0000000000000) (v# 40)) (.div64 (.f64 0x3ff0000000000000) (v# 39))) <|
  .let_ "w" (.div64 (v# 20) (.add64 (.mul64 (v# 28) (v# 35)) (.mul64 (v# 29) (v# 33)))) <|
  .ite (.ite (.lt64 (v# 42) (.f64 0x4040000000000000)) (.bconst false) (.ite (.lt64 (v# 41) (.f64 0x4040000000000000)) (.bconst false)
      (.ite (.lt64 (v# 0) (.f64 0xbfc3126e978d4fdf)) (.bconst false) (.ite (.lt64 (.mul64 (.f64 0x402bcccccccccccd) (v# 1)) (.mul64 (.mul64 (.f64 0x4000000000000000)
      (v# 0)) (v# 0))) (.bconst false) (.bconst true))))) (sLC b (v# 3) (v# 2) (.div64 (.sub64 (v# 29) (v# 30)) (v# 28)) (v# 0) (v# 1)) <|
  lfKC b (v# 3) (v# 2) (v# 42) (v# 41) (v# 36) (v# 34) (v# 33) (v# 32) (v# 31) (v# 40) (v# 39) (v# 30) (v# 29) (v# 28) (v# 27) (v# 21) (v# 23) (v# 22) (v# 19) (v# 18)
      (v# 38) (v# 37)

@[inherit_doc lowKB]
def lowKC {Γ : List Ty} (b : Bool) (a c e f f1 g1 xh xl yh yl dh dl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["a", "c", "e", "f", "f1", "g1", "xh", "xl", "yh", "yl", "dh", "dl"]) (nm b "betainc_low_side") .hot (lowKB b)
    (.tcons a (.tcons c (.tcons e (.tcons f (.tcons f1 (.tcons g1 (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons dh (.tcons dl .tnil))))))))))))

private theorem b_or (d e : Bool) : (if d = true then true else e) = (d || e) := by cases d <;> rfl
private theorem b_nand (d e : Bool) : (if d = true then false else e) = (!d && e) := by cases d <;> rfl
private theorem ite_tR (c1 c2 c3 : Bool) (u v w z : Pair × BitVec 64) : (if c1 = true then tR u else if c2 = true then tR v else if c3 = true then tR w else tR z) =
    tR (if c1 = true then u else if c2 = true then v else if c3 = true then w else z) := by cases c1 <;> cases c2 <;> cases c3 <;> rfl
private theorem zR_eval {Γ : List Ty} (ρ : Env Γ) : (zR : Exp Γ _).evalP rwPool ρ = tR ((d64 0, d64 0), 2048) := id rfl

theorem lowKB_eval (b : Bool) (a c e f f1 g1 : Binary64)
    (x y d : Pair) : (lowKB b).evalP rwPool (.cons d.2 (.cons d.1 (.cons y.2 (.cons y.1 (.cons x.2 (.cons x.1 (.cons g1
    (.cons f1 (.cons f (.cons e (.cons c (.cons a .nil)))))))))))) = tR (lowK b a c e f f1 g1 x y d) := by
  have z : ((if decide (x.1 * f1 < d64 0x08f0000000000000) = true then d64 0x08f0000000000000 else x.1 * f1),
      (if decide (x.1 * f1 < d64 0x08f0000000000000) = true then d64 0 else x.2 * f1)) = lowXs x f1 := by
    unfold lowXs pSc
    rw [iteL]
    exact pIte _ _ _ (x.1 * f1, x.2 * f1)
  have z1 := congrArg Prod.fst z
  have z2 := congrArg Prod.snd z
  dsimp only at z1 z2
  unfold lowKB
  ir_ev [t2sC_eval, pMulC_eval, pAd2C_eval, pDivNC_eval, ephC_eval, sLC_eval, zR_eval, z1, z2, lfKC_ev]
  rw [lfB_eval]
  simp only [b_or, b_nand, Bool.and_true]
  refine (ite_tR _ _ _ _ _ _ _).trans (congrArg tR ?_)
  unfold lowK lx1 lx2 loE loO lowT lowS ldM ldW ldC lfV pNeg pSc
  simp only [iteL, Bool.and_assoc]

theorem lowKC_eval {Γ : List Ty} (b : Bool) (a c e f f1 g1 xh xl yh yl dh dl : Exp Γ .f64) (ρ : Env Γ) : (lowKC b a c e f f1 g1 xh xl yh yl dh dl).evalP rwPool ρ =
    tR (lowK b (a.evalP rwPool ρ) (c.evalP rwPool ρ) (e.evalP rwPool ρ) (f.evalP rwPool ρ) (f1.evalP rwPool ρ) (g1.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
      (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (dh.evalP rwPool ρ, dl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (lowKB_eval b _ _ _ _ _ _ (_, _) (_, _) (_, _))

/-! ## The kernel -/

/-- `K2`, on `[yl, yh, x, b, a]`. -/
def K2B (β : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .u64, .bool]) :=
  .note (.rem "I_x(a, b) for a, b >= 8, as (h + l)*2^(k - 2048), or with comp 1 - I_x(a, b): the smaller of the two sides of the mean a/(a + b).") <|
  .note (.rem "Parameters above 2^600 are scaled by e = 2^-400, x then by f1 = 2^200.") <|
  .let_ "big" (.lt64 (.f64 0x6570000000000000) (.ite (.lt64 (v# 3) (v# 4)) (v# 4) (v# 3))) <|
  .let_ "e" (.ite (v# 0) (.f64 0x26f0000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "f" (.ite (v# 1) (.f64 0x58f0000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "f1" (.ite (v# 2) (.f64 0x4c70000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "g1" (.ite (v# 3) (.f64 0x3370000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "g" (.ite (v# 4) (.f64 0x5030000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "as" (.mul64 (v# 10) (v# 4)) <|
  .let_ "xg" (.mul64 (v# 9) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (dfDC β (v# 1) (.mul64 (v# 11) (v# 6)) (.ite (.lt64 (v# 0) (.f64 0x0cb0000000000000)) (.f64 0x0cb0000000000000)
      (v# 0)) (.mul64 (v# 1) (v# 2))) <|
  .let_ "comp" (.lt64 (.f64 0) (v# 1)) <|
  .let_ "dh" (.ite (v# 0) (.neg64 (v# 2)) (v# 2)) <|
  .let_ "dl" (.ite (v# 1) (.neg64 (v# 2)) (v# 2)) <|
  .let_ "far" (.lt64 (v# 1) (.f64 0xdcb0000000000000)) <|
  .let_ "s" (.ite (v# 13) (.f64 0x48b0000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "dh" (.mul64 (.ite (v# 1) (.f64 0xdcb0000000000000) (v# 3)) (v# 0)) <|
  .let_ "dl" (.mul64 (.ite (v# 2) (.f64 0) (v# 3)) (v# 1)) <|
  .unpack (ts := [.f64, .f64, .u64]) (names := ["h", "l", "k"]) (lowKC β (.ite (v# 6) (v# 20) (v# 21)) (.ite (v# 6) (v# 21) (v# 20)) (v# 15) (v# 14) (v# 13) (v# 12)
      (.ite (v# 6) (v# 18) (v# 19)) (.ite (v# 6) (v# 17) (.f64 0)) (.ite (v# 6) (v# 19) (v# 18)) (.ite (v# 6) (.f64 0) (v# 17)) (v# 1) (v# 0)) <|
  .tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 9) .tnil)))

@[inherit_doc K2B]
def K2IR (β : Bool) : K2E := fun a b x yh yl =>
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "x", "yh", "yl"]) (nm β "betainc_both_large") .dontCare (K2B β)
    (.tcons a (.tcons b (.tcons x (.tcons yh (.tcons yl .tnil)))))

theorem K2B_eval (β : Bool) (a b x : Binary64) (y : Pair) :
    (K2B β).evalP rwPool (.cons y.2 (.cons y.1 (.cons x (.cons b (.cons a .nil))))) = tK (K2 β a b x y) := by
  have p1 : ∀ t : Bool, (if t = true then d64 0x26f0000000000000 else d64 0x3ff0000000000000) = k2p t 0x26f0000000000000 := fun t => by cases t <;> rfl
  have p2 : ∀ t : Bool, (if t = true then d64 0x58f0000000000000 else d64 0x3ff0000000000000) = k2p t 0x58f0000000000000 := fun t => by cases t <;> rfl
  have p3 : ∀ t : Bool, (if t = true then d64 0x4c70000000000000 else d64 0x3ff0000000000000) = k2p t 0x4c70000000000000 := fun t => by cases t <;> rfl
  have p4 : ∀ t : Bool, (if t = true then d64 0x3370000000000000 else d64 0x3ff0000000000000) = k2p t 0x3370000000000000 := fun t => by cases t <;> rfl
  have p5 : ∀ t : Bool, (if t = true then d64 0x5030000000000000 else d64 0x3ff0000000000000) = k2p t 0x5030000000000000 := fun t => by cases t <;> rfl
  have p6 : ∀ t : Bool, (if t = true then d64 0x48b0000000000000 else d64 0x3ff0000000000000) = k2p t 0x48b0000000000000 := fun t => by cases t <;> rfl
  have q1 : ∀ (t : Bool) (d : Pair), (if t = true then -d.1 else d.1) = (if t = true then pNeg d else d).1 := fun t d => by cases t <;> rfl
  have q2 : ∀ (t : Bool) (d : Pair), (if t = true then -d.2 else d.2) = (if t = true then pNeg d else d).2 := fun t d => by cases t <;> rfl
  have hb : decide (d64 0x6570000000000000 < if decide (b < a) = true then a else b) = k2Big a b := by unfold k2Big; rw [iteL]
  unfold K2B
  ir_ev [hb, p1, p2, p3, p4, p5, p6, q1, q2, dfDC_eval, ev_un3, lowKC_eval, pIte, pIte']
  unfold K2 k2L k2D k2E pSc
  simp only [iteL]
  generalize dfD β _ _ _ _ = D
  generalize (if decide (d64 0 < D.1) = true then pNeg D else D) = D'
  have r : ∀ (t : Bool) (u : Pair), (if t = true then d64 0xdcb0000000000000 else u.1) = (if t = true then (d64 0xdcb0000000000000, d64 0) else u).1 ∧
      (if t = true then d64 0 else u.2) = (if t = true then (d64 0xdcb0000000000000, d64 0) else u).2 := fun t u => by cases t <;> exact ⟨rfl, rfl⟩
  simp only [(r _ _).1, (r _ _).2]

theorem K2IR_ev (β : Bool) : K2Ev (K2IR β) (K2 β) := fun _ _ _ _ _ ρ => (call_ev _ _ _ _ _ ρ).trans (K2B_eval β _ _ _ (_, _))

end Mathri.Special.BetaincReg.F64
