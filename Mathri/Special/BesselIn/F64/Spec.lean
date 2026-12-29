/-
The promises of the binary64 `i0`, `i1`, `i2`, the modified Bessel functions of the first kind `I_n(x)` by their power series
(`Mathri.Special.BesselI.iR`), and of `i0e` and `i1e`, which are `e^(-|x|)·I_n(x)`: within `2^p` ulp at every finite `x`, with `±∞`
where `I_n(x)` reaches beyond the largest finite value (near `|x| = 713`); `±0` give `±0` in the odd ones, NaN gives NaN.
-/
module

public import Mathri.Special.BesselIn.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Mathri.F64 Mathri.Special.BesselI FloatLib.Floats

/-- `-0`. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- Within `2^p` binary64 ulp of `R(x)` at every finite `x`, `±∞` only where that reaches beyond the largest finite value. -/
def Near64 (R : ℝ → ℝ) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ x : Binary64, Fin64 x → Close64 (f x) (R (val x)) p

/-- The values at NaN, `+∞` and `-∞`. -/
def Ends64 (f : Binary64 → Binary64) (pinf ninf : Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = pinf ∧ f ninf64 = ninf

/-- `±0` give `±0`. -/
def Zero64 (f : Binary64 → Binary64) : Prop := ∀ x : Binary64, Fin64 x → val x = 0 → f x = x

/-- The promise of `i0`. -/
def I0Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop := Near64 (iR 0) f p ∧ Ends64 f inf64 inf64

/-- The promise of `i1`. -/
def I1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop := Near64 (iR 1) f p ∧ Ends64 f inf64 ninf64 ∧ Zero64 f

/-- The promise of `i2`. -/
def I2Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop := Near64 (iR 2) f p ∧ Ends64 f inf64 inf64

/-- The promise of `i0e`. -/
def I0eSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop := Near64 i0eR f p ∧ Ends64 f zero64 zero64

/-- The promise of `i1e`. -/
def I1eSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop := Near64 i1eR f p ∧ Ends64 f zero64 nzero64 ∧ Zero64 f

/-- A binary64 MathriIR function that keeps the promise `S`. -/
structure Certified64 (S : (Binary64 → Binary64) → ℤ → Prop) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : S fn.run p

end Mathri.Special.BesselIn.F64
