/-
The promise of the binary64 `lambertwm1`, the branch `W₋₁` of Lambert's `W` (`Mathri.Special.Lambertwm1.Spec`), with the same
special values as in binary32: `-0` gives `-∞`, and `+0`, `x < -1/e`, `x > 0`, `±∞` and NaN give NaN.
-/
module

public import Mathri.Special.Lambertw0.Real
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Lambertwm1

open FloatLib.Floats Mathri.Special.Lambertw0

/-- Within `2^p` binary64 ulp of `W₋₁ x` for `-1/e ≤ x < 0`, and the special values. -/
def Lambertwm1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -(Real.exp 1)⁻¹ ≤ F64.val x → F64.val x < 0 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - lambertWm1 (F64.val x)| ≤ 2 ^ p * F64.ulp (lambertWm1 (F64.val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) = F64.ninf64 ∧
  ExecFloat.Binary.isNaN (f F64.zero64) = true ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < -(Real.exp 1)⁻¹ ∨ 0 < F64.val x → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f F64.inf64) = true ∧ ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `Lambertwm1Spec64`. -/
structure CertifiedLambertwm1 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Lambertwm1Spec64 fn.run p

end Mathri.Special.Lambertwm1
