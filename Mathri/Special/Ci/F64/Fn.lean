/-
`ci` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without (docs/ci.md):

    1/4 ≤ x < 8          the row of x: Ci(c + z), z = x - c exact
    8 ≤ x < 2^59         (F·sin x - G·cos x)/x in pairs (`ciFar`)
    2^59 ≤ x < ∞         sin(x)/x, the kernel of `sinc`
    2^-1022 ≤ x < 1/4    γ + log x + x²·q(x²) (`nearF`)
    otherwise            out of line: subnormal x, 0, x < 0, infinities, NaN
-/
module

public import Mathri.Special.Ci.F64.Near
public import Mathri.Special.Ci.F64.FarIR
public import Mathri.Special.Sinc.F64.Fn
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Ci.F64

-- `sin` and the quotient without FMA: one program serves both kinds of targets
attribute [local instance] Mathri.F64.FmaChoice.no

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Shi.F64
  Mathri.NoFma Mathri.Special.Sinc Mathri.Special.Sinc.F64 FloatLib.Floats
open Mathri.Special.Sin
open Mathri.Special.Expint.F64 (topIdx bw ofW nm wQ w8 wMin wInf wSgn subF subIR subIR_eval)

/-- The word of `2^59`. -/
def wE : BitVec 64 := 0x43a0000000000000#64

/-- `Ci(x)` where the main paths do not run. -/
def ciSlow (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  if (bw x).toNat < wMin.toNat then
    if bw x = 0#64 then ofW 0xfff0000000000000#64 else subF b W x
  else if bw x = wInf then ofW 0#64
  else if bw x = wSgn then ofW 0xfff0000000000000#64
  else ofW 0x7ff8000000000000#64

/-- `Ci(x)`. -/
def ciF (b : Bool) (T : List (BitVec 64)) (W : L64Words) (x : Binary64) : Binary64 :=
  if (bw x - wQ).toNat < (w8 - wQ).toNat then dirF b T (topIdx 0x3fd0#32 (bw x)) x
  else if (bw x - w8).toNat < (wE - w8).toNat then ciFar T b x
  else if (bw x - wE).toNat < (wInf - wE).toNat then sdKF (bw x &&& 0x7fffffffffffffff#64)
  else if (bw x - wMin).toNat < (wQ - wMin).toNat then nearF b W x
  else ciSlow b W x

/-- `ciSlow`. -/
def ciSlowFn (b : Bool) (W : L64Words) : Fn1D := ⟨nm b "ci_slow",
  .let_ "ux" (.bits64 (v# 0)) <|
  .ite (.ult (v# 0) (.word wMin))
    (.ite (.eq (v# 0) (.word 0#64))
      (.note (.rem "Ci(0) = -inf.") <| .flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.let_ "xs" (v# 1) (subIR b W))) <|
  .ite (.eq (v# 0) (.word wInf)) (.ofBits64 (.word 0#64)) <|
  .ite (.eq (v# 0) (.word wSgn)) (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64))) <|
  .note (.rem "x < 0 and NaN.") <| .flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))⟩

/-- `Ci`. -/
def ciFn (b : Bool) (T : List (BitVec 64)) (W : L64Words) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .note (.rem "1/4 <= x < 8: a table of centers c, 16 to a binade; Ci(c + z), z = x - c exact.") <|
  .ite (.ult (.isub (v# 0) (.word wQ)) (.word (w8 - wQ)))
    (.let_ "r" (.shl (.isub (.trunc (.shr (v# 0) 48)) (.word 0x3fd0#32)) 4) <|
     .unpack (names := ["s", "l"]) (rowCall "ci" b T (v# 2) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .note (.rem "\n8 <= x < 2^59: Ci(a) = (F*sin(a) - G*cos(a))/a, a = x, all in pairs, as this is about 0 near the zeros of Ci.") <|
  .ite (.ult (.isub (v# 0) (.word w8)) (.word (wE - w8)))
    (.let_ "a" (v# 1) (farIR T b)) <|
  .note (.rem "\nx >= 2^59: sin(x)/x.") <|
  .ite (.ult (.isub (v# 0) (.word wE)) (.word (wInf - wE)))
    (.call (ps := [.f64, .u64]) (params := ["x", "w"]) "ci_huge" .dontCare sdK
      (.tcons (v# 1) (.tcons (.and (v# 0) (.word 0x7fffffffffffffff#64)) .tnil))) <|
  .note (.rem "\nx < 1/4.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wMin)) (.word (wQ - wMin))) true)
    (.let_ "a" (v# 1) (nearIR b W)) <|
  .note (.rem "\nSubnormal x, 0, x < 0, infinities, NaN.") ((ciSlowFn b W).cold (nm b "ci_slow") (v# 1))⟩

theorem ciSlowFn_run (b : Bool) (W : L64Words) (x : Binary64) : (ciSlowFn b W).run x = ciSlow b W x := by
  unfold ciSlowFn ciSlow Fn1D.run Exp.eval
  dsimp only
  rw [let_eval]
  refine ite_eval rfl (ite_eval rfl rfl ?_) (ite_eval rfl rfl (ite_eval rfl rfl rfl))
  rw [let_eval, subIR_eval]; rfl

private theorem sdK_eval (w : BitVec 64) (x : Binary64) : sdK.evalP rwPool (.cons w (.cons x .nil)) = sdKF w := by
  unfold sdK sdKF
  simp only [Exp.evalP, sinAPCIR_eval, Env.pushT, Env.get, decide_eq_true_eq]
  split_ifs
  · exact dqPairIR_eval _ _ _ _
  · exact congrArg (fun y : Binary64 => y * d64 wScale) (dqPairIR_eval _ _ _ _)

theorem ciFn_run (b : Bool) (T : List (BitVec 64)) (W : L64Words) (name : String) (x : Binary64) :
    (ciFn b T W name).run x = ciF b T W x := by
  unfold ciFn ciF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval]
    exact (rowUnpack_eval "ci" b T _ _ _ _ _).trans rfl
  · rw [note_eval]
    refine ite_eval rfl ?_ ?_
    · rw [let_eval]
      exact farIR_eval T b _ _
    · rw [note_eval]
      refine ite_eval rfl (sdK_eval _ _) ?_
      rw [note_eval]
      refine ite_eval rfl ?_ (ciSlowFn_run b W x)
      rw [let_eval]
      exact nearIR_eval b W _ _ _

end Mathri.Special.Ci.F64
