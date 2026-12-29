/-
The promise of the binary64 `lambertw0`, the principal branch `W₀` of Lambert's `W` (`Mathri.Special.Lambertw0.Spec`), with
the same special values as in binary32: `±0` give `±0`, `+∞` gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN.
-/
module

public import Mathri.Special.Lambertw0.Real
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Lambertw0

open FloatLib.Floats

/-- Within `2^p` binary64 ulp of `W₀ x` for `x ≥ -1/e`, and the special values. -/
def Lambertw0Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -(Real.exp 1)⁻¹ ≤ F64.val x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - lambertW0 (F64.val x)| ≤ 2 ^ p * F64.ulp (lambertW0 (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧ f F64.inf64 = F64.inf64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < -(Real.exp 1)⁻¹ → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `Lambertw0Spec64`. -/
structure CertifiedLambertw0 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Lambertw0Spec64 fn.run p

end Mathri.Special.Lambertw0
