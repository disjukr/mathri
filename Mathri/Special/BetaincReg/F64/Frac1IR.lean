/-
The program of fraction 1 of the binary64 `betainc_reg`, the start of the recurrence in `B` for large `(1-x)·A`: `fr1P` (`fr1PC`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac1P
public import Mathri.Special.BetaincReg.F64.SerIR
import Mathri.Special.BetaincReg.F64.IREv
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-- `fr1S`, on `[q, p, V, al, a, k]`. -/
def fr1SB : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Two terms of the S-fraction, on p/q.") <|
  .let_ "w" (.mul64 (.mul64 (v# 5) (.add64 (dKI 1) (.mul64 (.sub64 (v# 5) (v# 4)) (v# 3)))) (v# 2)) <|
  .let_ "v" (.mul64 (.mul64 (.sub64 (.add64 (v# 5) (v# 6)) (dKI 1)) (.add64 (dKI 1) (.mul64 (.sub64 (v# 6) (dKI 1)) (v# 4)))) (v# 3)) <|
  .let_ "t" (.add64 (.mul64 (.add64 (dKI 1) (.mul64 (.sub64 (.mul64 (dKI 2) (v# 7)) (dKI 1)) (v# 5))) (v# 3)) (.mul64 (v# 1) (v# 2))) <|
  .let_ "P" (.add64 (.mul64 (.add64 (dKI 1) (.mul64 (.sub64 (.mul64 (dKI 2) (v# 8)) (dKI 2)) (v# 6))) (v# 0)) (.mul64 (v# 1) (v# 4))) <|
  .tcons (v# 0) (.tcons (v# 1) .tnil)

@[inherit_doc fr1SB]
def fr1SC {Γ : List Ty} (k a al V p q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "a", "al", "V", "p", "q"]) "betainc_frac_far_step" .hot fr1SB
    (.tcons k (.tcons a (.tcons al (.tcons V (.tcons p (.tcons q .tnil))))))

theorem fr1SC_eval {Γ : List Ty} (k a al V p q : Exp Γ .f64) (ρ : Env Γ) : (fr1SC k a al V p q).evalP rwPool ρ =
    tP (fr1S (k.evalP rwPool ρ) (a.evalP rwPool ρ) (al.evalP rwPool ρ) (V.evalP rwPool ρ) (p.evalP rwPool ρ, q.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  unfold fr1SB fr1S
  ir_ev [Env.pushT, dKI_eval]

/-- `fr1Q`, on `[q, p, V, al, a, j]`. -/
def fr1QB : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Eight terms of the S-fraction, from k = j down to j - 3.") <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1SC (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1SC (.sub64 (v# 7) (dKI 1)) (v# 6) (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1SC (.sub64 (v# 9) (dKI 2)) (v# 8) (v# 7) (v# 6) (v# 1) (v# 0)) <|
  fr1SC (.sub64 (v# 11) (dKI 3)) (v# 10) (v# 9) (v# 8) (v# 1) (v# 0)

@[inherit_doc fr1QB]
def fr1QC {Γ : List Ty} (j a al V p q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["j", "a", "al", "V", "p", "q"]) "betainc_frac_far_steps" .dontCare fr1QB
    (.tcons j (.tcons a (.tcons al (.tcons V (.tcons p (.tcons q .tnil))))))

theorem fr1QC_eval {Γ : List Ty} (k a al V p q : Exp Γ .f64) (ρ : Env Γ) : (fr1QC k a al V p q).evalP rwPool ρ =
    tP (fr1Q (k.evalP rwPool ρ) (a.evalP rwPool ρ) (al.evalP rwPool ρ) (V.evalP rwPool ρ) (p.evalP rwPool ρ, q.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  unfold fr1QB fr1Q
  ir_ev [Env.pushT, dKI_eval, fr1SC_eval]

/-- `fr1P`, on `[wl, wh, xl, xh, al, ah, B]`, `w = y·A`. -/
def fr1PB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The start for large y*A from an S-fraction in x/(y*A) of 40 terms; the last step is in pairs.") <|
  .let_ "c" (.sub64 (dKI 1) (v# 6)) <|
  .let_ "r" (.div64 (dKI 1) (v# 6)) <|
  .let_ "V" (.div64 (v# 5) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1QC (dKI 21) (v# 2) (v# 1) (v# 0) (dKI 1) (dKI 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1QC (dKI 17) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1QC (dKI 13) (v# 6) (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1QC (dKI 9) (v# 8) (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (fr1QC (dKI 5) (v# 10) (v# 9) (v# 8) (v# 1) (v# 0)) <|
  .let_ "T" (.div64 (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Xh", "Xl"]) (pDivNC b (v# 17) (v# 16) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pDivNC b (dKI 1) (dKI 0) (v# 21) (v# 20)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (dKI 1) (dKI 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulDC b (v# 1) (v# 0) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulDC b (v# 5) (v# 4) (v# 28)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (dKI 1) (dKI 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 11) (v# 10) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pAd2C (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (t2sC (dKI 1) (.neg64 (v# 36))) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pMulC b (v# 17) (v# 16) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pMulDC b (v# 1) (v# 0) (v# 20)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .tcons (v# 9) (.tcons (v# 8) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc fr1PB]
def fr1PC {Γ : List Ty} (b : Bool) (B ah al xh xl wh wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["B", "ah", "al", "xh", "xl", "wh", "wl"]) (nm b "betainc_frac_far") .dontCare (fr1PB b)
    (.tcons B (.tcons ah (.tcons al (.tcons xh (.tcons xl (.tcons wh (.tcons wl .tnil)))))))

theorem fr1PB_eval (b : Bool) (B : Binary64) (a x yA : Pair) :
    (fr1PB b).evalP rwPool (.cons yA.2 (.cons yA.1 (.cons x.2 (.cons x.1 (.cons a.2 (.cons a.1 (.cons B .nil))))))) = tQ (fr1P b B a x yA) := by
  unfold fr1PB fr1P fr1D
  ir_ev [dKI_eval, fr1QC_eval, pMulC_eval, pAd2C_eval, pDivNC_eval, pMulDC_eval, t2sC_eval]

theorem fr1PC_eval {Γ : List Ty} (b : Bool) (B ah al xh xl wh wl : Exp Γ .f64) (ρ : Env Γ) : (fr1PC b B ah al xh xl wh wl).evalP rwPool ρ =
    tQ (fr1P b (B.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (wh.evalP rwPool ρ, wl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (fr1PB_eval b _ (_, _) (_, _) (_, _))

end Mathri.Special.BetaincReg.F64
