/-
The promise of the binary64 `invgd`, `arsinh(tan x)` on `|x| < π/2`: the function of the binary32 `invgdf`
(`Mathri.Special.Invgd.invgd`), with the same domain.

It is odd. No binary64 is `±π/2`, and the result is below `39` in magnitude. Outside `(-π/2, π/2)` the result
is NaN; `±0` gives `±0`.
-/
module

public import Mathri.IR
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F64.Word
public import Mathri.Special.Invgd.Spec

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 FloatLib.Floats
open Mathri.Special.Invgd (invgd)

/-- The other inputs, common to every binary64 promise. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < Real.pi / 2) → ExecFloat.Binary.isNaN (f x) = true) ∧
  f zero64 = zero64 ∧
  f (d64 0x8000000000000000) = d64 0x8000000000000000

/-- Within `2^p` binary64 ulp of `invgd x` on every finite input of `(-π/2, π/2)`, and the other inputs. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → |val x| < Real.pi / 2 →
    Fin64 (f x) ∧ |val (f x) - invgd (val x)| ≤ 2 ^ p * ulp (invgd (val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Invgd.F64
