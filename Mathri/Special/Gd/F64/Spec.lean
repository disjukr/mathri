/-
The promise of the binary64 `gd`, `arctan(sinh x)` (`Mathri.Special.Gd.gd`).

It is odd and increases from `-π/2` to `π/2`. NaN gives NaN, `±∞` gives `±π/2` rounded to nearest, `±0`
gives `±0`.
-/
module

public import Mathri.Special.Gd.Spec
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Gd.F64

open Mathri.F64 FloatLib.Floats

/-- The other inputs, common to every binary64 promise. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = d64 0x3ff921fb54442d18 ∧ f ninf64 = d64 0xbff921fb54442d18 ∧ f zero64 = zero64 ∧
  f (d64 0x8000000000000000) = d64 0x8000000000000000

/-- Within `2^p` binary64 ulp of `gd x` on every finite input, and the other inputs. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x →
    Fin64 (f x) ∧ |val (f x) - gd (val x)| ≤ 2 ^ p * ulp (gd (val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Gd.F64
