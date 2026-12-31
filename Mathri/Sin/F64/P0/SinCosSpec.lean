/-
A faithful binary64 `sin` and `cos` of one argument, computed together: the first result is a `sin` and the
second a `cos`, each within `2^p` units in the last place of the true value. `Mathri.Special.Sincos` and the
complex functions run it.
-/
module

public import Mathri.Sin.Spec
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Sin

open FloatLib.Floats

/-- The binary64 `sincos`: `(sin x, cos x)`. -/
def SinCosSpec64 (f : Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  SinSpec64 (fun x => (f x).1) p ∧ Cos.CosSpec64 (fun x => (f x).2) p

/-- A faithful binary64 `sincos`. -/
structure CertifiedSinCos64 where
  fn : IR.Fn1DI
  theorem_ : String
  sound : SinCosSpec64 fn.run 0

end Mathri.Sin
