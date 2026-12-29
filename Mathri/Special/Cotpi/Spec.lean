/-
The promises of `cotpif` and `cotpi`, `cot(πx) = 1/tan(πx)`. The poles are the integers and the zeros the
halves of odd integers, all of them floating-point numbers; the signs there are those of the reciprocal of
IEEE 754's `tanPi`:

* `cotpi(+n) = +∞` for even and `-∞` for odd integers `n ≥ 0`, and `cotpi(-n) = -cotpi(n)`; `cotpi(±0) = ±∞`;
* `cotpi(n + 1/2) = +0` for even and `-0` for odd integers `n`;
* NaN for NaN and infinities.
-/
module

public import Mathri.Complex.Basic
public import Mathri.F64.Result
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

@[expose] public section

namespace Mathri.Special.Cotpi

open FloatLib.Floats

/-- `cot(πx)`. -/
noncomputable def cotpiR (x : ℝ) : ℝ := Real.cot (Real.pi * x)

/-- A binary32 `cotpi`: within `2^p` ulp off the poles and the zeros, or `±∞` where a value within `2^p` ulp
is beyond the largest finite binary32; and the signs of the poles and the zeros. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, 2 * F32.val x ≠ n) →
    Mathri.Complex.Close32 (f x) (cotpiR (F32.val x)) p) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x) =
      0x7f800000 + (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 `cotpi`, as `Spec32`. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → (∀ n : ℤ, 2 * F64.val x ≠ n) →
    F64.Close64 (f x) (cotpiR (F64.val x)) p) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n →
    ExecFloat.Binary.toNatBits (f x) =
      0x7ff0000000000000 + (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℤ, F64.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = n.natAbs % 2 * 2 ^ 63) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 program with its promise. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

/-- A binary64 program with its promise. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Cotpi
