/-
Functions of three arguments of one format (`hypot3`, `betainc_reg`, `ellint_3`), as `Mathri.IR.Fn2` and
`Fn2D`: the body sees the last argument as `v# 0`.
-/
module

public import Mathri.IR
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- A function of three binary32 arguments returning binary32. The body sees `z` as `v# 0`, `y` as `v# 1`
and `x` as `v# 2`. -/
structure Fn3 where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32, .f32, .f32] .f32

/-- Run a three-argument function. -/
def Fn3.run (f : Fn3) (x y z : Binary32) : Binary32 := f.body.eval (.cons z (.cons y (.cons x .nil)))

/-- Whether a run of a three-argument function fails. -/
def Fn3.fails (f : Fn3) (x y z : Binary32) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))

/-- Run a three-argument function in the rounding mode `m`. -/
def Fn3.runM (f : Fn3) (m : Mode) (x y z : Binary32) : Binary32 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))

/-- A function of three binary64 arguments returning binary64, as `Fn3`. -/
structure Fn3D where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64, .f64, .f64] .f64

/-- Run a three-argument binary64 function. -/
def Fn3D.run (f : Fn3D) (x y z : Binary64) : Binary64 := f.body.eval (.cons z (.cons y (.cons x .nil)))

/-- Whether a run of a three-argument binary64 function fails. -/
def Fn3D.fails (f : Fn3D) (x y z : Binary64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))

/-- Run a three-argument binary64 function in the rounding mode `m`. -/
def Fn3D.runM (f : Fn3D) (m : Mode) (x y z : Binary64) : Binary64 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))

end Mathri.IR
