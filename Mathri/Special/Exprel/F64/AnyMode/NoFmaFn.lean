/-
`sqrt1pm1` of every rounding mode without FMA, faithful in the directed modes. With `s = sqrt(1+x)`
rounded and `es = (1 + x - s^2)/(2 s)` its error, the result is `(s - 1) + es`, rounded once
(`Mathri.F64.fixDD`); near `0` it is `x/2 - x^2/8 + x^3/16`, and from `2^104` up `sqrt x`. The special values
are those of the round-to-nearest program (`Mathri.Special.Exprel.shDIR`).
-/
module

public import Mathri.F64.ModeDD
public import Mathri.F64.ModeOut
public import Mathri.F64.Split
public import Mathri.IR.Mode64
public import Mathri.Special.Exprel.F64.Fn

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Exprel Mathri.Special.Logistic FloatLib.Floats

set_option maxRecDepth 20000

/-- `2^-18`, `2^-900`. -/
def wSmall : BitVec 64 := 0x3ed0000000000000#64
def wTiny : BitVec 64 := 0x07b0000000000000#64

/-- `2^104`, `-1`, `-1 + 2^-53`, `0.5`, `-0.5`, `1`. -/
def wBig : Nat := 0x4670000000000000
def wM1 : Nat := 0xbff0000000000000
def wM1u : Nat := 0xbfefffffffffffff
def wHalf : Nat := 0x3fe0000000000000
def wMHalf : Nat := 0xbfe0000000000000
def wOne : Nat := 0x3ff0000000000000

/-- The main arm: `sqrt(1+x) - 1` for `-1 < x < 2^104`. -/
noncomputable def sqMain (m : Mode) (x : Binary64) : Binary64 :=
  let t := ExecFloat.Binary.add (f64w wOne) x m
  let et := if decide (x < f64w wOne) then ExecFloat.Binary.sub x (ExecFloat.Binary.sub t (f64w wOne) m) m
    else ExecFloat.Binary.sub (f64w wOne) (ExecFloat.Binary.sub t x m) m
  let s := ExecFloat.Binary.sqrt t m
  let sh := hi s 27
  let sl := ExecFloat.Binary.sub s sh m
  let r := ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub
    (ExecFloat.Binary.sub t (ExecFloat.Binary.mul sh sh m) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.add sh sh m) sl m) m)
    (ExecFloat.Binary.mul sl sl m) m) et m
  let es := ExecFloat.Binary.div r (ExecFloat.Binary.add s s m) m
  let h0 := ExecFloat.Binary.sub s (f64w wOne) m
  fixDD m h0 (ExecFloat.Binary.sub es
    (ExecFloat.Binary.sub (ExecFloat.Binary.add h0 (f64w wOne) m) s m) m)

/-- `x/2 - x^2/8 + x^3/16` for `|x| < 2^-18`. -/
noncomputable def sqSmall (m : Mode) (x : Binary64) : Binary64 :=
  if decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat < 1) then x
  else
    let h := ExecFloat.Binary.mul x (f64w wHalf) m
    if decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny.toNat) then h
    else fixDD m h (ExecFloat.Binary.mul h (ExecFloat.Binary.mul h
      (ExecFloat.Binary.add (ExecFloat.Binary.mul h (f64w wHalf) m) (f64w wMHalf) m) m) m)

/-- The model on a finite `x`. -/
noncomputable def sqFin (m : Mode) (x : Binary64) : Binary64 :=
  if decide (f64w wM1 < x) then
    if decide (x < f64w wBig) then
      if decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall.toNat) then sqSmall m x
      else sqMain m x
    else ExecFloat.Binary.sqrt x m
  else if decide (x < f64w wM1u) then
    if decide (x < f64w wM1) then f64w (0x7ff8000000000000#64).toNat else f64w wM1
  else x

/-- The model. -/
noncomputable def sqF (m : Mode) (x : Binary64) : Binary64 :=
  shD (sqFin m) 0x7ff0000000000000#64 0x7ff8000000000000#64 x

/-- `sqMain`, on `[x]`. -/
def sqMainIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "s = sqrt(1+x), t + et = 1 + x, and es = (1 + x - s*s)/(2 s) with the square split.") <|
  .let_ "t" (.add64 (.f64 wOne) (v# 0))
  (.let_ "et" (.ite (.lt64 (v# 1) (.f64 wOne)) (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne)))
      (.sub64 (.f64 wOne) (.sub64 (v# 0) (v# 1))))
  (.let_ "s" (.sqrt64 (v# 1))
  (.let_ "sh" (hiIR (v# 0) 27)
  (.let_ "sl" (.sub64 (v# 1) (v# 0))
  (.let_ "r" (.add64 (.sub64 (.sub64 (.sub64 (v# 4) (.mul64 (v# 1) (v# 1)))
      (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))) (.mul64 (v# 0) (v# 0))) (v# 3))
  (.let_ "es" (.div64 (v# 0) (.add64 (v# 3) (v# 3)))
  (.let_ "h" (.sub64 (v# 4) (.f64 wOne))
  (.let_ "l" (.sub64 (v# 1) (.sub64 (.add64 (v# 0) (.f64 wOne)) (v# 5)))
    fixDDIR))))))))

/-- `sqSmall`, on `[x]`. -/
def sqSmallIR : Exp [.f64] .f64 :=
  .note (.rem "sqrt(1+x) - 1 = x/2 - x^2/8 + x^3/16 - ... near 0; a zero is its own result.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 1)) (v# 1)
    (.let_ "h" (.mul64 (v# 1) (.f64 wHalf))
      (.ite (.ult (v# 1) (.word wTiny)) (v# 0)
        (.let_ "l" (.mul64 (v# 0) (.mul64 (v# 0)
          (.add64 (.mul64 (v# 0) (.f64 wHalf)) (.f64 wMHalf)))) fixDDIR))))

/-- The finite arm. -/
def sqFinIR : Exp [.f64] .f64 :=
  .ite (.expect (.lt64 (.f64 wM1) (v# 0)) true)
    (.ite (.expect (.lt64 (v# 0) (.f64 wBig)) true)
      (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wSmall)) false)
        sqSmallIR sqMainIR)
      (.sqrt64 (v# 0)))
    (.note (.rem "At -1 the result is -1, and below it a NaN.")
      (.ite (.lt64 (v# 0) (.f64 wM1u))
        (.ite (.lt64 (v# 0) (.f64 wM1)) nanIR (.f64 wM1)) (v# 0)))

/-- The program. -/
def sqFn (name : String) : Fn1D :=
  ⟨name, shDIR sqFinIR (k64 0x7ff0000000000000#64) nanIR⟩

theorem sqMainIR_evalM (m : Mode) (x : Binary64) :
    sqMainIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sqMain m x := by
  simp only [sqMainIR, Exp.evalM, Env.get, hiIR, fixDDIR_evalM]
  unfold sqMain hi hiWord
  rfl

theorem sqSmallIR_evalM (m : Mode) (x : Binary64) :
    sqSmallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sqSmall m x := by
  simp only [sqSmallIR, Exp.evalM, Env.get, fixDDIR_evalM]
  rfl

theorem nanIR_evalM (m : Mode) (x : Binary64) :
    nanIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      f64w (0x7ff8000000000000#64).toNat := rfl

theorem sqFinIR_evalM (m : Mode) (x : Binary64) :
    sqFinIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sqFin m x := by
  unfold sqFin
  simp only [sqFinIR, Exp.evalM, Env.get, sqMainIR_evalM, sqSmallIR_evalM, nanIR_evalM,
    decide_eq_true_eq]

theorem sqFn_runM (name : String) (m : Mode) (x : Binary64) : (sqFn name).runM m x = sqF m x := by
  simp only [sqFn, Fn1D.runM, shDIR, Exp.evalM, Env.get, sqFinIR_evalM, nanIR_evalM]
  unfold sqF shD
  rfl

end Mathri.Special.Exprel.F64.AnyMode
