/-
The promises of `cathetus x y = √(x² − y²)`, the other leg of a right triangle with hypotenuse `x` and
leg `y`. It is defined for `|y| ≤ |x|`, and is then at most `|x|`, so it never overflows.

Special inputs: NaN gives NaN; `x = ±∞` with a finite `y` gives `+∞`; an infinite `y` gives NaN
(`cathetus(∞, ∞)` too: `∞² − ∞²` has no value); `|y| > |x|` gives NaN; `|x| = |y|` gives `+0`.
-/
module

public import Mathri.Hypot.Spec
public import Mathri.F32.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Cathetus

open FloatLib.Floats
open Mathri.Hypot (IsInf32 IsInf64)
open Mathri.F32 (inf32 zero32)
open Mathri.F64 (inf64 zero64)

/-- `√(x² − y²)`. -/
noncomputable def cath (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 - y ^ 2)

/-- The inputs outside `|y| ≤ |x|`, both finite or not, and `|x| = |y|`. -/
def Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, IsInf32 x → F32.Fin32 y → f x y = inf32) ∧
  (∀ x y : Binary32, IsInf32 y → ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val x| < |F32.val y| →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val x| = |F32.val y| → f x y = zero32)

/-- Correct rounding: `RN(√(x² − y²))` on finite `|y| ≤ |x|`, and the ends. -/
def Spec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val y| ≤ |F32.val x| →
    F32.Fin32 (f x y) ∧ F32.val (f x y) =
      Formats.BinaryInterchange.Model.roundAt F32.fmt (cath (F32.val x) (F32.val y))) ∧
  Ends32 f

/-- The interval promise: a strict enclosure (`Mathri.F32.EnclX`) on finite `|y| ≤ |x|`, and the ends
for both. -/
def Spec32In (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → |F32.val y| ≤ |F32.val x| →
    F32.EnclX (f x y).1 (f x y).2 (cath (F32.val x) (F32.val y))) ∧
  Ends32 (fun x y => (f x y).1) ∧ Ends32 (fun x y => (f x y).2)

/-- A binary32 MathriIR interval function together with its `Spec32In`. -/
structure CertifiedIn32 where
  fn : Mathri.IR.Fn2I
  theorem_ : String
  sound : Spec32In fn.run

/-- `Ends32` for binary64. -/
def Ends64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, IsInf64 x → F64.Fin64 y → f x y = inf64) ∧
  (∀ x y : Binary64, IsInf64 y → ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val x| < |F64.val y| →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val x| = |F64.val y| → f x y = zero64)

/-- Within `2^p` binary64 ulp of `√(x² − y²)` on finite `|y| ≤ |x|`, and the ends. -/
def Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → |F64.val y| ≤ |F64.val x| →
    F64.Fin64 (f x y) ∧ |F64.val (f x y) - cath (F64.val x) (F64.val y)| ≤
      2 ^ p * F64.ulp (cath (F64.val x) (F64.val y))) ∧
  Ends64 f

/-- A binary32 MathriIR function together with its `Spec32CR`. -/
structure CertifiedCR32 where
  fn : Mathri.IR.Fn2
  theorem_ : String
  sound : Spec32CR fn.run

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Cathetus
