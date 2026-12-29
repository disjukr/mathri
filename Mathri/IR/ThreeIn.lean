/-
The interval functions of three binary32 arguments, `(x, y, z) ↦ (lo, hi)`: the shape of `hypot3f_in`.
As for `Mathri.IR.Fn3`, the body sees `z` as `v# 0`, `y` as `v# 1` and `x` as `v# 2`.
-/
module

public import Mathri.IR
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- A function of three binary32 arguments returning a pair of binary32, `(lo, hi)`. -/
structure Fn3I where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32, .f32, .f32] (.tup [.f32, .f32])

/-- Run a three-argument binary32 interval function: `(lo, hi)`. -/
def Fn3I.run (f : Fn3I) (x y z : Binary32) : Binary32 × Binary32 :=
  let r := f.body.eval (.cons z (.cons y (.cons x .nil)))
  (r.1, r.2.1)

/-- Whether a run of a three-argument interval function fails. -/
def Fn3I.fails (f : Fn3I) (x y z : Binary32) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))

/-- Run a three-argument interval function in the rounding mode `m`. -/
def Fn3I.runM (f : Fn3I) (m : Mode) (x y z : Binary32) : Binary32 × Binary32 :=
  let r := f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))
  (r.1, r.2.1)

end Mathri.IR
