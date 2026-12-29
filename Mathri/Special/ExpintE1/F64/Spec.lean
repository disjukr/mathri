/-
The promise of the binary64 `expint_e1`, `E₁(x) = ∫ₓ^∞ e^(-t)/t dt` for `x > 0` (`expintE1R`): within `2^p` ulp at every
finite `x > 0`, results in the subnormal range included. No result overflows; from `x ≈ 738.5` on it is below every
nonzero binary64. `±0` give `+∞`, `+∞` gives `+0`, and NaN and every `x < 0` give NaN.
-/
module

public import Mathri.Special.ExpintE1.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result

@[expose] public section

namespace Mathri.Special.ExpintE1.F64

open Mathri.F64 FloatLib.Floats

/-- `expint_e1` on NaN, `±∞`, `±0` and below `0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = zero64 ∧ ExecFloat.Binary.isNaN (f ninf64) = true ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = inf64) ∧
  (∀ x : Binary64, Fin64 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `E₁(x)` at every finite `x > 0`, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x →
    Fin64 (f x) ∧ |val (f x) - expintE1R (val x)| ≤ 2 ^ p * ulp (expintE1R (val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.ExpintE1.F64
