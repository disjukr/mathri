/-
The promise of the binary64 `expint`, `Ei(x)`, the principal value of `∫_(-∞)^x e^t/t dt` (`expintR`): within `2^p` ulp
at every finite `x ≠ 0`, next to the zero `0.37250741…` and in the subnormal range too, and `+∞` where that reaches beyond
the largest finite value (`x > 716.35…`). `±0` give `-∞`, `-∞` gives `-0`, `+∞` gives `+∞`, NaN gives NaN.
-/
module

public import Mathri.Special.Expint.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.F64 FloatLib.Floats

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- `expint` on NaN, `±∞` and `±0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = nzero64 ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = ninf64)

/-- Within `2^p` binary64 ulp of `Ei(x)` at every finite `x ≠ 0`, `+∞` only where that reaches beyond the largest finite
value, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → val x ≠ 0 → Close64 (f x) (expintR (val x)) p) ∧ Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Expint.F64
