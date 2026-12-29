/-
The promises of `rcbrt`, the reciprocal cube root `1/∛x` (`Mathri.Real.cbrt`, odd on the negatives).

Every finite nonzero input has a finite, normal result: binary32 between `2^-43` and `2^50` in
magnitude, binary64 between `2^-342` and `2^358`. `±0` give `±∞`, `±∞` give `±0`, NaN gives NaN.
-/
module

public import Mathri.Real.Cbrt
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F32.Directed
public import Mathri.Rsqrt.F64.Spec
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Rcbrt

open FloatLib.Floats
open Mathri.Rsqrt (nzero32 nzero64)

/-- `1/∛v`. -/
noncomputable def rcbrtR (v : ℝ) : ℝ := (Real.cbrt v)⁻¹

/-- `rcbrtf` on `±0`, `±∞` and NaN. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  f F32.zero32 = F32.inf32 ∧ f nzero32 = F32.ninf32 ∧ f F32.inf32 = F32.zero32 ∧ f F32.ninf32 = nzero32 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `1/∛x` on every finite nonzero input, and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    F32.Fin32 (f x) ∧ |F32.val (f x) - rcbrtR (F32.val x)| ≤ 2 ^ p * F32.ulp (rcbrtR (F32.val x))) ∧
  Ends32 f

/-- Correct rounding: `RN(1/∛x)` on every finite nonzero input, and the ends. -/
def Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    F32.Fin32 (f x) ∧ F32.val (f x) =
      Formats.BinaryInterchange.Model.roundAt F32.fmt (rcbrtR (F32.val x))) ∧
  Ends32 f

/-- `rcbrt` on `±0`, `±∞` and NaN. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  f F64.zero64 = F64.inf64 ∧ f nzero64 = F64.ninf64 ∧ f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = nzero64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `1/∛x` on every finite nonzero input, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - rcbrtR (F64.val x)| ≤ 2 ^ p * F64.ulp (rcbrtR (F64.val x))) ∧
  Ends64 f

/-- Correct rounding: `RN(1/∛x)` on every finite nonzero input, and the ends. -/
def Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 →
    F64.Fin64 (f x) ∧ F64.val (f x) =
      Formats.BinaryInterchange.Model.roundAt F64.fmt (rcbrtR (F64.val x))) ∧
  Ends64 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Rcbrt
