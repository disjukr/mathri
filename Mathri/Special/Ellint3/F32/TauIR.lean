/-
`T` (`Mathri.Special.Ellint3.F32.Tau`) as a program: `tauIR`.
-/
module

public import Mathri.Special.Ellint3.F32.ElemIR

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats

variable {Γ : List Ty}

/-- `tauB`, on `[p, oN, n1, s2, D, c]`: the logarithm and the arctangent both, and a select. -/
def tauIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "b" (.sqrt64 (.mul64 (.add64 (absIR (.mul64 (v# 2) (v# 1))) (.f64 0x35f0000000000000)) (v# 3))) <|
  .let_ "E" (.mul64 (v# 5) (v# 6)) <|
  -- [E, b, p, oN, n1, s2, D, c]
  .let_ "hi" (.ite (.lt64 (v# 0) (v# 1)) (v# 1) (v# 0)) <| .let_ "lo" (.ite (.lt64 (v# 1) (v# 2)) (v# 1) (v# 2)) <|
  .let_ "cc" (.mul64 (v# 9) (v# 9)) <| .let_ "w" (.sub64 (v# 0) (.mul64 (v# 7) (v# 8))) <|
  -- [w, cc, lo, hi, E, b, p, oN, n1, s2, D, c]
  .note (.rem "w = 1 - nu sin^2, whose size is kept from 0 next to the pole.") <|
  .let_ "aw" (absIR (v# 0)) <| .let_ "fl" (.mul64 (.f64 0x3cb0000000000000) (v# 2)) <|
  .let_ "R" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1)) <|
  -- [R, fl, aw, w, cc, lo, hi, E, b, p, oN, n1, s2, D, c]
  .let_ "L" (.mul64 (.f64 0x3fe0000000000000)
    (lgIR false (.div64 (.mul64 (.mul64 (.f64 0x4000000000000000) (v# 5)) (.add64 (v# 6) (v# 5))) (.mul64 (v# 0) (v# 9))))) <|
  .let_ "at" (atnIR (.div64 (v# 6) (v# 7))) <| .let_ "co" (.sub64 (.f64 0x3ff921fb54442d18) (v# 0)) <|
  -- [co, at, L, R, fl, aw, w, cc, lo, hi, E, b, p, oN, n1, s2, D, c]
  .let_ "A" (.ite (.lt64 (v# 10) (v# 11)) (v# 0) (v# 1)) <|
  .div64 (.ite (.lt64 (.f64 0) (v# 15)) (v# 3) (v# 0)) (v# 12)

theorem tauIR_eval (pool : ℕ → Binary32) (c D s2 n1 oN p : Binary64) (ρ : Env Γ) :
    tauIR.evalP pool (.cons p (.cons oN (.cons n1 (.cons s2 (.cons D (.cons c ρ)))))) = tauB c D s2 n1 oN p := by
  unfold tauIR tauB argL mx mn
  simp only [Exp.evalP, Env.get, absIR_eval, lgIR_eval, atnIR_eval, decide_eq_true_eq]

end Mathri.Special.Ellint3.F32
