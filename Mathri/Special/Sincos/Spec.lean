/-
What `sincos` and `sincosf` promise: the first result is a `sin` and the second a `cos`, each within `2^p`
units in the last place of the true value, as the functions of one result (`Mathri.Sin`, `Mathri.Cos`).
-/
module

public import Mathri.Sin.F64.P0.SinCosSpec

@[expose] public section

namespace Mathri.Special.Sincos

open FloatLib.Floats

/-- The binary64 `sincos`: `(sin x, cos x)`. -/
abbrev Spec64 := Sin.SinCosSpec64

/-- The binary32 `sincos`: `(sin x, cos x)`. -/
def Spec32 (f : Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  Sin.SinSpecFull (fun x => (f x).1) p ∧ Cos.CosSpecFull (fun x => (f x).2) p

/-- A faithful binary64 `sincos`. -/
abbrev Certified64 := Sin.CertifiedSinCos64

/-- A faithful binary32 `sincos`. -/
structure Certified32 where
  fn : IR.Fn1I
  theorem_ : String
  sound : Spec32 fn.run 0

end Mathri.Special.Sincos
