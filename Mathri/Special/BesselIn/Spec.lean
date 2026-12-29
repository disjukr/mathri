/-
The promises of `i0e`, `i1e` and `i2`: `e^(-|x|)·I₀(x)`, `e^(-|x|)·I₁(x)` and `I₂(x)`, with `I_n` the modified Bessel
function of the first kind by its power series (`Mathri.Special.BesselI.iR`), in binary32.

The scaled ones are bounded by 1 and tend to 0 at `±∞`, where they give `±0`; `I₂` is even and leaves the finite range
near `|x| = 92`. `i1e` is odd and keeps the sign of `±0`. NaN gives NaN.
-/
module

public import Mathri.Special.BesselI.Order
public import Mathri.Pow.Spec
public import Mathri.F32.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.BesselIn

open Mathri.Special.BesselI FloatLib.Floats

/-- `e^(-|x|)·I₀(x)`. -/
noncomputable def i0eR (x : ℝ) : ℝ := Real.exp (-|x|) * iR 0 x

/-- `e^(-|x|)·I₁(x)`. -/
noncomputable def i1eR (x : ℝ) : ℝ := Real.exp (-|x|) * iR 1 x

/-- `-0`. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- Within `2^p` binary32 ulp of `R(x)` at every finite `x`, `±∞` only where that reaches beyond the largest finite
value. -/
def Near32 (R : ℝ → ℝ) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → Pow.Close32 (f x) (R (F32.val x)) p

/-- The values at NaN, `+∞` and `-∞`. -/
def Ends32 (f : Binary32 → Binary32) (pinf ninf : Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = pinf ∧ f F32.ninf32 = ninf

/-- The promise of `i0ef`. -/
def I0eSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop := Near32 i0eR f p ∧ Ends32 f F32.zero32 F32.zero32

/-- The promise of `i1ef`. -/
def I1eSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  Near32 i1eR f p ∧ Ends32 f F32.zero32 nzero32 ∧ ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x

/-- The promise of `i2f`. -/
def I2Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop := Near32 (iR 2) f p ∧ Ends32 f F32.inf32 F32.inf32

/-- A binary32 MathriIR function together with its `I0eSpec32`. -/
structure CertifiedI0ef where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : I0eSpec32 fn.run p

/-- A binary32 MathriIR function together with its `I1eSpec32`. -/
structure CertifiedI1ef where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : I1eSpec32 fn.run p

/-- A binary32 MathriIR function together with its `I2Spec32`. -/
structure CertifiedI2f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : I2Spec32 fn.run p

end Mathri.Special.BesselIn
