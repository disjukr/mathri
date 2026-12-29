/-
The promise of the binary64 `shi`, `Shi(x) = ∫₀ˣ sinh(t)/t dt` (`shiR`): within `2^p` ulp at every finite `x`, and `±∞` where
that reaches beyond the largest finite value (`|x| > 717.04…`). `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN.
-/
module

public import Mathri.Special.Shi.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.F64 FloatLib.Floats

/-- `shi` on NaN, `±∞` and `±0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = ninf64 ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `Shi(x)` at every finite `x`, `±∞` only where that reaches beyond the largest finite value,
and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → Close64 (f x) (shiR (val x)) p) ∧ Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Shi.F64
