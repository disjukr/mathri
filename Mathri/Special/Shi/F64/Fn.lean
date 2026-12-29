/-
`shi` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without; `a = |x|` (docs/shi.md):

    a < 1/4         x + x·x²·q(x²) (`nearF`)
    1/4 ≤ a < 22    the row of a: Shi(c + z), z = a - c exact (`hypDir`; `hypMid` from 19.875 on)
    22 ≤ a < 718    Ei(a)/2 (`hypFar`)
    otherwise       out of line: results beyond the finite ones, infinities, NaN

with the sign of `x` for the last three.
-/
module

public import Mathri.Special.Shi.F64.Near
public import Mathri.Special.Shi.F64.Body
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 FloatLib.Floats

/-- `Shi(x)` where the main paths do not run. -/
def shiSlow (x : Binary64) : Binary64 :=
  if wInf.toNat < (bw x &&& 0x7fffffffffffffff#64).toNat then ofW 0x7ff8000000000000#64 else ofW (wInf ^^^ (bw x &&& wSgn))

/-- `Shi(x)`. -/
def shiF (b : Bool) (T T' : List (BitVec 64)) (K : Ker64) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let g := bw x &&& wSgn
  let a := ofW u
  if (u - wQ).toNat < (w19 - wQ).toNat then ofW (bw (hypDir b T u a) ^^^ g)
  else if (u - w22).toNat < (wOv2 - w22).toNat then ofW (bw (hypFar b T' K a) ^^^ g)
  else if u.toNat < wQ.toNat then nearF b x
  else if u.toNat < w22.toNat then ofW (bw (hypMid b T' a) ^^^ g)
  else shiSlow x

/-- `shiSlow`. -/
def shiSlowFn (b : Bool) : Fn1D := ⟨nm b "shi_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.ult (.word wInf) (.and (v# 0) (.word 0x7fffffffffffffff#64)))
    (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.note (.rem "|Shi(x)| > 2^1024.") <| .flag .overflow (v# 1) (.ofBits64 (.xor (.word wInf) (.and (v# 0) (.word wSgn)))))⟩

/-- `Shi`. -/
def shiFn (b : Bool) (T T' : List (BitVec 64)) (KI : Ker64IR) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "g" (.and (v# 1) (.word wSgn)) <|
  -- [g, u, ux, x]
  .note (.rem "1/4 <= |x| < 19.875: a table of centers c, 16 to a binade below 8, then k/4; Shi(c + z), z = |x| - c exact.") <|
  .ite (.ult (.isub (v# 1) (.word wQ)) (.word (w19 - wQ)))
    (.let_ "w" (v# 1) <| .let_ "a" (.ofBits64 (v# 0)) <| .let_ "y" (hypDirIR "shi" b T) <|
     .ofBits64 (.xor (.bits64 (v# 0)) (v# 3))) <|
  .note (.rem "\n22 <= |x| < 718: exp(-|x|) is absorbed, Shi(x) = Ei(x)/2 = h(1/a)/(2*a)*exp(a), a = |x|, h from the table;") <|
  .note (.rem "exp(a) = 2^31*exp(a - 31*log(2)), as Shi(x) is finite beyond exp(a).") <|
  .ite (.ult (.isub (v# 1) (.word w22)) (.word (wOv2 - w22)))
    (.let_ "a" (.ofBits64 (v# 1)) <| .let_ "y" (hypFarIR "shi" b T' KI) <| .ofBits64 (.xor (.bits64 (v# 0)) (v# 2))) <|
  .note (.rem "\n|x| < 1/4: Shi(x) = x + x*r, r = x^2*(1/18 + x^2/600 + ...).") <|
  .ite (.expect (.ult (v# 1) (.word wQ)) true)
    (.let_ "x1" (v# 3) (nearIR b)) <|
  .note (.rem "\n19.875 <= |x| < 22: the last centers, in a table of their own.") <|
  .ite (.ult (v# 1) (.word w22))
    (.let_ "a" (.ofBits64 (v# 1)) <| .let_ "y" (hypMidIR "shi" b T') <| .ofBits64 (.xor (.bits64 (v# 0)) (v# 2))) <|
  .note (.rem "\nResults beyond the finite ones, infinities, NaN.") ((shiSlowFn b).cold (nm b "shi_slow") (v# 3))⟩

theorem shiSlowFn_run (b : Bool) (x : Binary64) : (shiSlowFn b).run x = shiSlow x := by
  unfold shiSlowFn shiSlow Fn1D.run Exp.eval
  dsimp only
  rw [let_eval]
  exact ite_eval rfl rfl rfl

theorem shiFn_run (b : Bool) (T T' : List (BitVec 64)) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (name : String)
    (x : Binary64) : (shiFn b T T' KI name).run x = shiF b T T' K x := by
  unfold shiFn shiF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval, let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, let_eval, let_eval]
    show ofW (bw ((hypDirIR "shi" b T).evalP rwPool _) ^^^ _) = _
    exact congrArg (fun y => ofW (bw y ^^^ (bw x &&& wSgn))) (hypDirIR_eval "shi" b T _ _ _)
  · rw [note_eval, note_eval]
    refine ite_eval rfl ?_ ?_
    · rw [let_eval, let_eval]
      show ofW (bw ((hypFarIR "shi" b T' KI).evalP rwPool _) ^^^ _) = _
      exact congrArg (fun y => ofW (bw y ^^^ (bw x &&& wSgn))) (hypFarIR_eval "shi" b T' hK _ _)
    · rw [note_eval]
      refine ite_eval rfl ?_ ?_
      · rw [let_eval]
        exact nearIR_eval b _ _ _
      · rw [note_eval]
        refine ite_eval rfl ?_ (shiSlowFn_run b x)
        rw [let_eval, let_eval]
        show ofW (bw ((hypMidIR "shi" b T').evalP rwPool _) ^^^ _) = _
        exact congrArg (fun y => ofW (bw y ^^^ (bw x &&& wSgn))) (hypMidIR_eval "shi" b T' _ _)

end Mathri.Special.Shi.F64
