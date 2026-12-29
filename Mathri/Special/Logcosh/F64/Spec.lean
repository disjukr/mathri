/-
The promise of the binary64 `logcosh`, `log(cosh x)` (`Mathri.Special.Logcosh.logcosh`).

Every finite input has a finite result. NaN gives NaN, `±∞` gives `+∞`, `±0` gives `+0`.
-/
module

public import Mathri.Special.Logcosh.Spec
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Logcosh.F64

open Mathri.F64 FloatLib.Floats

/-- The other inputs, common to every binary64 promise. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = inf64 ∧ f zero64 = zero64 ∧ f (d64 0x8000000000000000) = zero64

/-- Within `2^p` binary64 ulp of `logcosh x` on every finite input, and the other inputs. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x →
    Fin64 (f x) ∧ |val (f x) - logcosh (val x)| ≤ 2 ^ p * ulp (logcosh (val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Logcosh.F64
