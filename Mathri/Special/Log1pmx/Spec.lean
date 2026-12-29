/-
The promise of `log1pmx` in binary64.

`log1pmx x` is `log(1 + x) - x` for `x > -1`, at most `0`, with a relative accuracy down to the underflow
range (`-x²/2` near `0`). `±0` give `+0`, `-1` and `+∞` give `-∞`, `x < -1`, `-∞` and NaN give NaN.
-/
module

public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Mathri.Special.Log1pmx

open FloatLib.Floats

/-- `log(1 + v) - v`. -/
noncomputable def log1pmxR (v : ℝ) : ℝ := Real.log (1 + v) - v

/-- `log1pmx` on `±0`, `-1`, below `-1`, `±∞` and NaN. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.zero64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = -1 → f x = F64.ninf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < -1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.ninf64 ∧
  ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `log(1 + x) - x` on every finite `x > -1`, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - log1pmxR (F64.val x)| ≤ 2 ^ p * F64.ulp (log1pmxR (F64.val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Log1pmx
