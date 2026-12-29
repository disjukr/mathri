/-
The promise of `si`, the sine integral `Si(x) = ∫₀ˣ sin(t)/t dt` (`siR`, DLMF 6.2.9), in binary32 and binary64.

`Si` is odd, `Si(x) ≈ x` near `0`, and it tends to `±π/2`. `±0` give `±0`, `±∞` give `±π/2` rounded to nearest, NaN gives NaN.
-/
module

public import Mathri.Special.Real.SinInt
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Si

open Mathri.Special.SinInt FloatLib.Floats

/-- `si` on NaN, `±∞` and `±0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 ∧ f F64.ninf64 = ExecFloat.Binary.ofNatBits 0xbff921fb54442d18 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `Si(x)` at every finite `x`, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.Fin64 (f x) ∧ |F64.val (f x) - siR (F64.val x)| ≤ 2 ^ p * F64.ulp (siR (F64.val x))) ∧ Ends64 f

/-- `sif` on NaN, `±∞` and `±0`. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧ f F32.ninf32 = ExecFloat.Binary.ofNatBits 0xbfc90fdb ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `Si(x)` at every finite `x`, and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.Fin32 (f x) ∧ |F32.val (f x) - siR (F32.val x)| ≤ 2 ^ p * F32.ulp (siR (F32.val x))) ∧ Ends32 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.Si
