/-
The program of the binary64 `comp_ellint_3`, part 2: the scaling, the first step, the last operations and the whole pair
(`Mathri.Special.CompEllint3.F64.Pair`), each a body `…B` with its value `…B_eval` and a call `…C`.
-/
module

public import Mathri.Special.CompEllint3.F64.Pair
public import Mathri.Special.CompEllint3.F64.StepIR

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm bw ofW wSgn)

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `cSc`. -/
def cScB : Exp [.f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "|n|, and for |n| >= 1 the power of four q that brings it into [2, 8), its root r, with the sign of n, and |n| q.") <|
  .let_ "w" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "s" (.and (.bits64 (v# 1)) (.word 0x8000000000000000#64)) <|
  .let_ "e" (.isub (.word 0x7ff0000000000000#64) (.shl (.shr (v# 1) 53) 53)) <|
  .let_ "x" (.ofBits64 (v# 2)) <|
  .let_ "q" (.ite (.ult (v# 3) (.word 0x3ff0000000000000#64)) (.f64 0x3ff0000000000000) (.ofBits64 (v# 1))) <|
  .let_ "r" (.ite (.ult (v# 4) (.word 0x3ff0000000000000#64)) (.f64 0x3ff0000000000000) (.ofBits64 (.shr (.iadd (v# 2) (.word 0x3ff0000000000000#64)) 1))) <|
  .let_ "g" (.ofBits64 (.or (v# 4) (.word 0x3ff0000000000000#64))) <|
  .tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (.mul64 (v# 0) (v# 2)) (.tcons (.neg64 (.mul64 (v# 0) (v# 1))) (.tcons (.mul64 (v# 3) (v# 2)) .tnil)))))

@[inherit_doc cScB]
def cScC {Γ : List Ty} (n : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64]) (params := ["n"]) "cel_scale" .hot cScB (.tcons n .tnil)

theorem cScB_eval (n : Binary64) :
    (cScB).evalP rwPool (.cons n .nil) = ((cSc n).an, (cSc n).r4, (cSc n).r, (cSc n).sr, (cSc n).j, (cSc n).h, ()) := by
  cel_eval [cScB]

theorem cScC_eval {Γ : List Ty} (n : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cScC n⟫ = ((cSc ⟪n⟫).an, (cSc ⟪n⟫).r4, (cSc ⟪n⟫).r, (cSc ⟪n⟫).sr, (cSc ⟪n⟫).j, (cSc ⟪n⟫).h, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (cScB_eval _)

/-- `cNm`. -/
def cNmB (b : Bool) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "m = k^2 and |n| - m sign(n), the latter scaled.") <|
  .let_ "Q" (.mul64 (v# 2) (v# 2)) <|
  .let_ "m" (mulEIR b (v# 3) (v# 3) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pAd2C (v# 2) (.f64 0x0) (.neg64 (.mul64 (v# 1) (v# 3))) (.neg64 (.mul64 (v# 0) (v# 3)))) <|
  .tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc cNmB]
def cNmC {Γ : List Ty} (b : Bool) (k s h : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["k", "s", "h"]) (nm b "cel_pole") .hot (cNmB b) (.tcons k (.tcons s (.tcons h .tnil)))

theorem cNmB_eval (b : Bool) (k s h : Binary64) :
    (cNmB b).evalP rwPool (.cons h (.cons s (.cons k .nil))) = ((cNm b k s h).1.1, (cNm b k s h).1.2, (cNm b k s h).2.1, (cNm b k s h).2.2, ()) := by
  cel_eval [cNmB, pAd2C_eval]

theorem cNmC_eval {Γ : List Ty} (b : Bool) (k s h : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cNmC b k s h⟫ = ((cNm b ⟪k⟫ ⟪s⟫ ⟪h⟫).1.1, (cNm b ⟪k⟫ ⟪s⟫ ⟪h⟫).1.2, (cNm b ⟪k⟫ ⟪s⟫ ⟪h⟫).2.1, (cNm b ⟪k⟫ ⟪s⟫ ⟪h⟫).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (cNmB_eval b _ _ _)

/-- `cInit`. -/
def cInitB (b : Bool) : Exp [.f64, .f64, .f64, .bool] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "The first step from a = 1, b = sqrt(1 - k^2), P = sqrt(p), with A and W times p: A = 0 or p, W = P.") <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pOneSubC b (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["bh", "bl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ph", "Pl"]) (pSqrtC b (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 3) (v# 2) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pDivC b (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["xh", "xl"]) (pHalfC (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (pSqrtC b (v# 13) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pMeanC (v# 13) (v# 12) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pHalfC (.ite (v# 23) (.f64 0x3ff0000000000000) (v# 11)) (.ite (v# 23) (.f64 0x0) (v# 10))) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pHalfC (.ite (v# 25) (v# 17) (v# 11)) (.ite (v# 25) (v# 16) (v# 10))) <|
  .tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

@[inherit_doc cInitB]
def cInitC {Γ : List Ty} (b : Bool) (f : Exp Γ .bool) (k ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.bool, .f64, .f64, .f64]) (params := ["f", "k", "ph", "pl"]) (nm b "cel_first") .hot (cInitB b) (.tcons f (.tcons k (.tcons ph (.tcons pl .tnil))))

theorem cInitB_eval (b : Bool) (f : Bool) (k ph pl : Binary64) :
    (cInitB b).evalP rwPool (.cons pl (.cons ph (.cons k (.cons f .nil)))) = tC (cInit b f k (ph, pl)) := by
  cel_eval [cInitB, pAd2C_eval, pHalfC_eval, pMeanC_eval, pMulC_eval, pDivC_eval, pSqrtC_eval, pOneSubC_eval]

theorem cInitC_eval {Γ : List Ty} (b : Bool) (f : Exp Γ .bool) (k ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cInitC b f k ph pl⟫ = tC (cInit b ⟪f⟫ ⟪k⟫ (⟪ph⟫, ⟪pl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (cInitB_eval b _ _ _ _)

/-- `cEnd`. -/
def cEndB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool, .bool] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "Past the pole k^2 is taken from k scaled into [1, 2), and the power of two goes to the scales.") <|
  .let_ "x" (.ofBits64 (.or (.and (.bits64 (v# 13)) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64))) <|
  .let_ "y" (.ofBits64 (.shl (.shr (.bits64 (v# 14)) 52) 52)) <|
  .let_ "Q" (.mul64 (v# 1) (v# 1)) <|
  .let_ "q" (mulEIR b (v# 2) (v# 2) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 5) (v# 4) (.ite (v# 18) (v# 1) (v# 13)) (.ite (v# 18) (v# 0) (v# 12))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Vh", "Vl"]) (pDivC b (.ite (v# 21) (v# 1) (v# 7)) (.ite (v# 21) (v# 0) (v# 6)) (v# 11) (v# 10)) <|
  .note (.rem "The term without k: pi/2 over the root of (1 - n)(1 - k^2/n).") <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (.ite (v# 22) (v# 18) (v# 11)) (.ite (v# 22) (.f64 0x0) (v# 10)) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pDivC b (.f64 0x3ff921fb54442d18) (.f64 0x3c91a62633145c07) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Th", "Tl"]) (pAd2C (v# 1) (v# 0) (.mul64 (v# 7) (v# 25)) (.mul64 (v# 6) (v# 25))) <|
  .let_ "z" (.mul64 (v# 14) (v# 28)) <|
  .tcons (.ite (v# 31) (v# 10) (.ite (v# 32) (v# 2) (v# 10))) (.tcons (.ite (v# 31) (v# 9) (.ite (v# 32) (v# 1) (v# 9))) (.tcons (.ite (v# 31) (.neg64 (v# 0)) (.ite (v# 32) (v# 29) (.f64 0x3ff0000000000000))) (.tcons (.ite (v# 31) (v# 0) (.f64 0x3ff0000000000000)) .tnil)))

@[inherit_doc cEndB]
def cEndC {Γ : List Ty} (b : Bool) (f o : Exp Γ .bool) (k r j h mh ml ph pl Nh Nl nh nl Yh Yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.bool, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["f", "o", "k", "r", "j", "h", "mh", "ml", "ph", "pl", "Nh", "Nl", "nh", "nl", "Yh", "Yl"]) (nm b "cel_end") .hot (cEndB b) (.tcons f (.tcons o (.tcons k (.tcons r (.tcons j (.tcons h (.tcons mh (.tcons ml (.tcons ph (.tcons pl (.tcons Nh (.tcons Nl (.tcons nh (.tcons nl (.tcons Yh (.tcons Yl .tnil))))))))))))))))

theorem cEndB_eval (b : Bool) (f o : Bool) (k r j h mh ml ph pl Nh Nl nh nl Yh Yl : Binary64) :
    (cEndB b).evalP rwPool (.cons Yl (.cons Yh (.cons nl (.cons nh (.cons Nl (.cons Nh (.cons pl (.cons ph (.cons ml (.cons mh (.cons h (.cons j (.cons r (.cons k (.cons o (.cons f .nil)))))))))))))))) = ((cEnd b f o k r j h (mh, ml) (ph, pl) (Nh, Nl) (nh, nl) (Yh, Yl)).v.1, (cEnd b f o k r j h (mh, ml) (ph, pl) (Nh, Nl) (nh, nl) (Yh, Yl)).v.2, (cEnd b f o k r j h (mh, ml) (ph, pl) (Nh, Nl) (nh, nl) (Yh, Yl)).s1, (cEnd b f o k r j h (mh, ml) (ph, pl) (Nh, Nl) (nh, nl) (Yh, Yl)).s2, ()) := by
  cel_eval [cEndB, pAd2C_eval, pMulC_eval, pDivC_eval, pSqrtC_eval]

theorem cEndC_eval {Γ : List Ty} (b : Bool) (f o : Exp Γ .bool) (k r j h mh ml ph pl Nh Nl nh nl Yh Yl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cEndC b f o k r j h mh ml ph pl Nh Nl nh nl Yh Yl⟫ = ((cEnd b ⟪f⟫ ⟪o⟫ ⟪k⟫ ⟪r⟫ ⟪j⟫ ⟪h⟫ (⟪mh⟫, ⟪ml⟫) (⟪ph⟫, ⟪pl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪nh⟫, ⟪nl⟫) (⟪Yh⟫, ⟪Yl⟫)).v.1, (cEnd b ⟪f⟫ ⟪o⟫ ⟪k⟫ ⟪r⟫ ⟪j⟫ ⟪h⟫ (⟪mh⟫, ⟪ml⟫) (⟪ph⟫, ⟪pl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪nh⟫, ⟪nl⟫) (⟪Yh⟫, ⟪Yl⟫)).v.2, (cEnd b ⟪f⟫ ⟪o⟫ ⟪k⟫ ⟪r⟫ ⟪j⟫ ⟪h⟫ (⟪mh⟫, ⟪ml⟫) (⟪ph⟫, ⟪pl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪nh⟫, ⟪nl⟫) (⟪Yh⟫, ⟪Yl⟫)).s1, (cEnd b ⟪f⟫ ⟪o⟫ ⟪k⟫ ⟪r⟫ ⟪j⟫ ⟪h⟫ (⟪mh⟫, ⟪ml⟫) (⟪ph⟫, ⟪pl⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪nh⟫, ⟪nl⟫) (⟪Yh⟫, ⟪Yl⟫)).s2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (cEndB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `cJY`. -/
def cJYC {Γ : List Ty} (b six : Bool) (k ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  if six then cjSixC b ah al bh bl Ph Pl Ah Al Wh Wl
  else .ite (.expect (.lt64 (.f64 0x3feb000000000000) k) false) (cjSixC b ah al bh bl Ph Pl Ah Al Wh Wl) (cjTailC b ah al bh bl Ph Pl Ah Al Wh Wl)

theorem cJYC_eval {Γ : List Ty} (b six : Bool) (k ah al bh bl Ph Pl Ah Al Wh Wl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪cJYC b six k ah al bh bl Ph Pl Ah Al Wh Wl⟫ = tP (cJY b six ⟪k⟫ ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Ph⟫, ⟪Pl⟫), (⟪Ah⟫, ⟪Al⟫), (⟪Wh⟫, ⟪Wl⟫)⟩) := by
  cases six
  · simp only [cJYC, cJY, Bool.false_eq_true, ite_false, Exp.evalP, cjSixC_eval, cjTailC_eval]
    split
    · next h => exact (congrArg tP (ite_eq_left h)).symm
    · next h => exact (congrArg tP (ite_eq_right h)).symm
  · simp only [cJYC, cJY, ite_true, cjSixC_eval]

/-- `compS`. -/
def compSB (b six : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x", "q", "r", "s", "j", "h"]) (cScC (v# 0)) <|
  .let_ "f" (.lt64 (.f64 0x3a50000000000000) (v# 7)) <|
  .let_ "t" (.ite (v# 0) (v# 8) (.f64 0x0)) <|
  .let_ "y" (.ite (v# 1) (v# 9) (.f64 0x3a50000000000000)) <|
  .let_ "o" (.lt64 (.f64 0x3ff0000000000000) (v# 9)) <|
  .note (.rem "Far from n = 0 the program runs on k^2/n in the place of n.") <|
  .let_ "f" (.lt64 (v# 1) (v# 9)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["mh", "ml", "wh", "wl"]) (cNmC b (v# 3) (v# 7) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (t2sC (v# 13) (.neg64 (.mul64 (v# 15) (v# 13)))) <|
  .let_ "Nh" (.ite (v# 6) (v# 3) (v# 1)) <|
  .let_ "Nl" (.ite (v# 7) (v# 3) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pDivC b (v# 1) (v# 0) (.ite (v# 8) (v# 13) (.f64 0x3ff0000000000000)) (.f64 0x0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["ah", "al", "bh", "bl", "Ph", "Pl", "Ah", "Al", "Wh", "Wl"]) (cInitC b (v# 10) (v# 22) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Yh", "Yl"]) (cJYC b six (v# 32) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  cEndC b (v# 22) (v# 23) (v# 34) (v# 30) (v# 28) (v# 27) (v# 21) (v# 20) (v# 13) (v# 12) (v# 15) (v# 14) (v# 17) (v# 16) (v# 1) (v# 0)

@[inherit_doc compSB]
def compSC {Γ : List Ty} (b six : Bool) (k n : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["k", "n"]) (nm b (if six then "cel_pair6" else "cel_pair")) .hot (compSB b six) (.tcons k (.tcons n .tnil))

theorem compSB_eval (b six : Bool) (k n : Binary64) :
    (compSB b six).evalP rwPool (.cons n (.cons k .nil)) = ((compS b six k n).v.1, (compS b six k n).v.2, (compS b six k n).s1, (compS b six k n).s2, ()) := by
  cel_eval [compSB, t2sC_eval, pDivC_eval, cScC_eval, cNmC_eval, cInitC_eval, cEndC_eval, cJYC_eval]

theorem compSC_eval {Γ : List Ty} (b six : Bool) (k n : Exp Γ .f64) (ρ : Env Γ) :
    ⟪compSC b six k n⟫ = ((compS b six ⟪k⟫ ⟪n⟫).v.1, (compS b six ⟪k⟫ ⟪n⟫).v.2, (compS b six ⟪k⟫ ⟪n⟫).s1, (compS b six ⟪k⟫ ⟪n⟫).s2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (compSB_eval b six _ _)

end Mathri.Special.CompEllint3.F64
