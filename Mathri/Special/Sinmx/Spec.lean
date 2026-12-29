/-
The promises of `sinmx`, `sin x - x`, in binary32 and binary64.

The function is odd and falls from `+∞` to `-∞`: `-x³/6` near `0`, where the result underflows, and near
`-x` for a large `|x|`. `±0` give `∓0`, the sign of every tiny result of a positive or a negative `x`;
`±∞` give `∓∞`, the limits; NaN gives NaN.
-/
module

public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F32.Directed
public import Mathri.Rsqrt.F64.Spec
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Sinmx

open FloatLib.Floats
open Mathri.Rsqrt (nzero32 nzero64)

/-- `sin v - v`. -/
noncomputable def sinmxR (v : ℝ) : ℝ := Real.sin v - v

/-- `sinmxf` on `±0`, `±∞` and NaN. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  f F32.zero32 = nzero32 ∧ f nzero32 = F32.zero32 ∧ f F32.inf32 = F32.ninf32 ∧ f F32.ninf32 = F32.inf32 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `sin x - x` on every finite input, and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - sinmxR (F32.val x)| ≤ 2 ^ p * F32.ulp (sinmxR (F32.val x))) ∧
  Ends32 f

/-- `sinmx` on `±0`, `±∞` and NaN. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  f F64.zero64 = nzero64 ∧ f nzero64 = F64.zero64 ∧ f F64.inf64 = F64.ninf64 ∧ f F64.ninf64 = F64.inf64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `sin x - x` on every finite input, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - sinmxR (F64.val x)| ≤ 2 ^ p * F64.ulp (sinmxR (F64.val x))) ∧
  Ends64 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Sinmx
