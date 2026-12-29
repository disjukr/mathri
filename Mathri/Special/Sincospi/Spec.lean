/-
What `sincospi` and `sincospif` promise: the first result is a `sinpi` and the second a `cospi`, each within
`2^p` units in the last place of the true value and exact where the value is 0, as the functions of one result
(`Mathri.Pi`).
-/
module

public import Mathri.Pi.Spec
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Sincospi

open FloatLib.Floats

/-- The binary64 `sincospi`: `(sin πx, cos πx)`. -/
def Spec64 (f : Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  Pi.SinPiSpec64 (fun x => (f x).1) (some p) ∧ Pi.CosPiSpec64 (fun x => (f x).2) (some p)

/-- The binary32 `sincospi`: `(sin πx, cos πx)`. -/
def Spec32 (f : Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  Pi.SinPiSpec32 (fun x => (f x).1) (some p) ∧ Pi.CosPiSpec32 (fun x => (f x).2) (some p)

/-- A faithful binary64 `sincospi`. -/
structure Certified64 where
  fn : IR.Fn1DI
  theorem_ : String
  sound : Spec64 fn.run 0

/-- A faithful binary32 `sincospi`. -/
structure Certified32 where
  fn : IR.Fn1I
  theorem_ : String
  sound : Spec32 fn.run 0

end Mathri.Special.Sincospi
