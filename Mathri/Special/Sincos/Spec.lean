/-
What `sincos` and `sincosf` promise: the first result is a `sin` and the second a `cos`, each within `2^p`
units in the last place of the true value, as the functions of one result (`Mathri.Sin`, `Mathri.Cos`).
-/
module

public import Mathri.Sin.Spec
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Special.Sincos

open FloatLib.Floats

/-- The binary64 `sincos`: `(sin x, cos x)`. -/
def Spec64 (f : Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  Sin.SinSpec64 (fun x => (f x).1) p ∧ Cos.CosSpec64 (fun x => (f x).2) p

/-- The binary32 `sincos`: `(sin x, cos x)`. -/
def Spec32 (f : Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  Sin.SinSpecFull (fun x => (f x).1) p ∧ Cos.CosSpecFull (fun x => (f x).2) p

/-- A faithful binary64 `sincos`. -/
structure Certified64 where
  fn : IR.Fn1DI
  theorem_ : String
  sound : Spec64 fn.run 0

/-- A faithful binary32 `sincos`. -/
structure Certified32 where
  fn : IR.Fn1I
  theorem_ : String
  sound : Spec32 fn.run 0

end Mathri.Special.Sincos
