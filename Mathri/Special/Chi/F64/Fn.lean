/-
`chi` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without (docs/chi.md):

    2^-1022 ≤ x < 1/4    γ + log x + x²·q(x²) (`nearF`)
    1/4 ≤ x < 22         the row of x: Chi(c + z), z = x - c exact (`Shi.F64.hypDir`; `hypMid` from 19.875 on)
    22 ≤ x < 718         Ei(x)/2 (`Shi.F64.hypFar`)
    otherwise            out of line: subnormal x, 0, results beyond the finite ones, x < 0, infinities, NaN
-/
module

public import Mathri.Special.Chi.F64.Near
public import Mathri.Special.Shi.F64.Body
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Chi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Shi.F64
  FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW nm wQ w8 wMin wInf wSgn subF subIR subIR_eval)

/-- `Chi(x)` where the main paths do not run. -/
def chiSlow (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  if (bw x).toNat < wMin.toNat then
    if bw x = 0#64 then ofW 0xfff0000000000000#64 else subF b W x
  else if (bw x).toNat < (wInf + 1#64).toNat then ofW wInf
  else if bw x = wSgn then ofW 0xfff0000000000000#64
  else ofW 0x7ff8000000000000#64

/-- `Chi(x)`. -/
def chiF (b : Bool) (T T' : List (BitVec 64)) (W : L64Words) (K : Ker64) (x : Binary64) : Binary64 :=
  if (bw x - wQ).toNat < (w19 - wQ).toNat then hypDir b T (bw x) x
  else if (bw x - w22).toNat < (wOv2 - w22).toNat then hypFar b T' K x
  else if (bw x - wMin).toNat < (wQ - wMin).toNat then nearF b W x
  else if (bw x - w19).toNat < (w22 - w19).toNat then hypMid b T' x
  else chiSlow b W x

/-- `chiSlow`. -/
def chiSlowFn (b : Bool) (W : L64Words) : Fn1D := ⟨nm b "chi_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.ult (v# 0) (.word wMin))
    (.ite (.eq (v# 0) (.word 0#64))
      (.note (.rem "Chi(0) = -inf.") <| .flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.let_ "xs" (v# 1) (subIR b W))) <|
  .ite (.ult (v# 0) (.word (wInf + 1#64))) (.note (.rem "Chi(x) > 2^1024.") <| .flag .overflow (v# 1) (.ofBits64 (.word wInf))) <|
  .ite (.eq (v# 0) (.word wSgn)) (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64))) <|
  .note (.rem "x < 0 and NaN.") <| .flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

/-- `Chi`. -/
def chiFn (b : Bool) (T T' : List (BitVec 64)) (W : L64Words) (KI : Ker64IR) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "1/4 <= x < 19.875: a table of centers c, 16 to a binade below 8, then k/4; Chi(c + z), z = x - c exact.") <|
  .ite (.ult (.isub (v# 0) (.word wQ)) (.word (w19 - wQ)))
    (.let_ "w" (v# 0) <| .let_ "a" (v# 2) (hypDirIR "chi" b T)) <|
  .note (.rem "\n22 <= x < 718: exp(-x) is absorbed, Chi(x) = Ei(x)/2 = h(1/x)/(2*x)*exp(x), h from the table;") <|
  .note (.rem "exp(x) = 2^31*exp(x - 31*log(2)), as Chi(x) is finite beyond exp(x).") <|
  .ite (.ult (.isub (v# 0) (.word w22)) (.word (wOv2 - w22)))
    (.let_ "a" (v# 1) (hypFarIR "chi" b T' KI)) <|
  .note (.rem "\nx < 1/4.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wMin)) (.word (wQ - wMin))) true)
    (.let_ "a" (v# 1) (nearIR b W)) <|
  .note (.rem "\n19.875 <= x < 22: the last centers, in a table of their own.") <|
  .ite (.ult (.isub (v# 0) (.word w19)) (.word (w22 - w19)))
    (.let_ "a" (v# 1) (hypMidIR "chi" b T')) <|
  .note (.rem "\nSubnormal x, 0, results beyond the finite ones, x < 0, NaN.") ((chiSlowFn b W).cold (nm b "chi_slow") (v# 1))⟩

theorem chiSlowFn_run (b : Bool) (W : L64Words) (x : Binary64) : (chiSlowFn b W).run x = chiSlow b W x := by
  unfold chiSlowFn chiSlow Fn1D.run Exp.eval
  dsimp only
  rw [let_eval]
  refine ite_eval rfl (ite_eval rfl rfl ?_) (ite_eval rfl rfl (ite_eval rfl rfl rfl))
  rw [let_eval, subIR_eval]; rfl

theorem chiFn_run (b : Bool) (T T' : List (BitVec 64)) (W : L64Words) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (name : String)
    (x : Binary64) : (chiFn b T T' W KI name).run x = chiF b T T' W K x := by
  unfold chiFn chiF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, let_eval]
    exact hypDirIR_eval "chi" b T _ _ _
  · rw [note_eval, note_eval]
    refine ite_eval rfl ?_ ?_
    · rw [let_eval]
      exact hypFarIR_eval "chi" b T' hK _ _
    · rw [note_eval]
      refine ite_eval rfl ?_ ?_
      · rw [let_eval]
        exact nearIR_eval b W _ _ _
      · rw [note_eval]
        refine ite_eval rfl ?_ (chiSlowFn_run b W x)
        rw [let_eval]
        exact hypMidIR_eval "chi" b T' _ _

end Mathri.Special.Chi.F64
