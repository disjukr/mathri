/-
The promises of `hypot3 x y z = √(x² + y² + z²)`. As in C's `hypot`, an infinite argument gives `+∞`
even with a NaN; otherwise a NaN gives NaN. Three zeros give `+0`.
-/
module

public import Mathri.F32.Directed
public import Mathri.IR.ThreeIn
public import Mathri.Hypot.Spec
public import Mathri.IR.Three

@[expose] public section

namespace Mathri.Special.Hypot3

open FloatLib.Floats
open Mathri.Hypot (IsInf32 IsInf64 ovf32)
open Mathri.F32 (inf32 zero32)
open Mathri.F64 (inf64 zero64 max64)

/-- `√(x² + y² + z²)`. -/
noncomputable def norm3 (x y z : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)

/-- The infinities, NaN and the zeros. -/
def Ends32 (f : Binary32 → Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y z : Binary32, IsInf32 x ∨ IsInf32 y ∨ IsInf32 z → f x y z = inf32) ∧
  (∀ x y z : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true ∨
      ExecFloat.Binary.isNaN z = true → ¬(IsInf32 x ∨ IsInf32 y ∨ IsInf32 z) →
    ExecFloat.Binary.isNaN (f x y z) = true) ∧
  (∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z → F32.val x = 0 → F32.val y = 0 →
    F32.val z = 0 → f x y z = zero32)

/-- Correct rounding: `RN(√(x² + y² + z²))` below the overflow threshold, `+∞` from it up; and the
special inputs. -/
def Spec32CR (f : Binary32 → Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z →
    norm3 (F32.val x) (F32.val y) (F32.val z) < ovf32 →
    F32.Fin32 (f x y z) ∧ F32.val (f x y z) =
      Formats.BinaryInterchange.Model.roundAt F32.fmt (norm3 (F32.val x) (F32.val y) (F32.val z))) ∧
  (∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z →
    ovf32 ≤ norm3 (F32.val x) (F32.val y) (F32.val z) → f x y z = inf32) ∧
  Ends32 f

/-- The interval promise: a strict enclosure (`Mathri.F32.EnclX`) on finite inputs, and the special
inputs for both ends. -/
def Spec32In (f : Binary32 → Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z →
    F32.EnclX (f x y z).1 (f x y z).2 (norm3 (F32.val x) (F32.val y) (F32.val z))) ∧
  Ends32 (fun x y z => (f x y z).1) ∧ Ends32 (fun x y z => (f x y z).2)

/-- A binary32 MathriIR interval function together with its `Spec32In`. -/
structure CertifiedIn32 where
  fn : Mathri.IR.Fn3I
  theorem_ : String
  sound : Spec32In fn.run

/-- `Ends32` for binary64. -/
def Ends64 (f : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y z : Binary64, IsInf64 x ∨ IsInf64 y ∨ IsInf64 z → f x y z = inf64) ∧
  (∀ x y z : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true ∨
      ExecFloat.Binary.isNaN z = true → ¬(IsInf64 x ∨ IsInf64 y ∨ IsInf64 z) →
    ExecFloat.Binary.isNaN (f x y z) = true) ∧
  (∀ x y z : Binary64, F64.Fin64 x → F64.Fin64 y → F64.Fin64 z → F64.val x = 0 → F64.val y = 0 →
    F64.val z = 0 → f x y z = zero64)

/-- Within `2^p` binary64 ulp of `√(x² + y² + z²)`, or `+∞` where a value within `2^p` ulp is beyond
the largest finite one; and the special inputs. -/
def Spec64 (f : Binary64 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y z : Binary64, F64.Fin64 x → F64.Fin64 y → F64.Fin64 z →
    (F64.Fin64 (f x y z) ∧
      |F64.val (f x y z) - norm3 (F64.val x) (F64.val y) (F64.val z)| ≤
        2 ^ p * F64.ulp (norm3 (F64.val x) (F64.val y) (F64.val z))) ∨
    (f x y z = inf64 ∧ max64 < norm3 (F64.val x) (F64.val y) (F64.val z) +
      2 ^ p * F64.ulp (norm3 (F64.val x) (F64.val y) (F64.val z)))) ∧
  Ends64 f

/-- A binary32 MathriIR function together with its `Spec32CR`. -/
structure CertifiedCR32 where
  fn : Mathri.IR.Fn3
  theorem_ : String
  sound : Spec32CR fn.run

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn3D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Hypot3
