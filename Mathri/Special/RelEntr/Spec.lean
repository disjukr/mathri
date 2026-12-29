/-
The promises of `rel_entrf` and `rel_entr`, and of `kl_divf` and `kl_div`, which share them:

    rel_entr(x, y) = x·log(x/y)              for x, y > 0
    kl_div(x, y)   = x·log(x/y) - x + y      for x, y > 0

in one definition by the flag `k` (`true`: `kl_div`). On the other inputs both are SciPy's: at `x = ±0`
and `y ≥ 0`, `+0` and `y`; `+∞` for a negative argument and for `y = ±0` with `x > 0`; a NaN for a NaN.
Infinite arguments give the limits: `+∞` at `x = +∞`, and at `y = +∞` `-∞` for `rel_entr` and `+∞`
for `kl_div`; both infinite give a NaN.
-/
module

public import Mathri.Pow.Spec
public import Mathri.F64.Result
public import Mathri.Special.F32.XLog
public import Mathri.Special.F64.XLog

@[expose] public section

namespace Mathri.Special.RelEntr

open FloatLib.Floats

/-- `x·log(x/y)`, less `x - y` for `kl_div`. -/
noncomputable def F (k : Bool) (x y : ℝ) : ℝ := x * Real.log (x / y) - if k then x - y else 0

theorem F_false (x y : ℝ) : F false x y = x * Real.log (x / y) := by simp [F]
theorem F_true (x y : ℝ) : F true x y = x * Real.log (x / y) - x + y := by simp [F]; ring

section
open Mathri.F32 Mathri.F32.XLog

/-- The inputs with an argument that is not finite and positive, in binary32. -/
structure Ends32 (k : Bool) (f : Binary32 → Binary32 → Binary32) : Prop where
  nan : ∀ x y : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true
  /-- `x = ±0`, `y ≥ 0`. -/
  zero : ∀ x y : Binary32, Fin32 x → val x = 0 → y = inf32 ∨ (Fin32 y ∧ 0 ≤ val y) →
    f x y = if k then ExecFloat.Binary.abs y else zero32
  neg : ∀ x y : Binary32, ExecFloat.Binary.isNaN x = false → ExecFloat.Binary.isNaN y = false →
    Neg x ∨ Neg y → f x y = inf32
  /-- `x > 0`, `y = ±0`. -/
  pole : ∀ x y : Binary32, Pos x → Fin32 y → val y = 0 → f x y = inf32
  infx : ∀ y : Binary32, Fin32 y → 0 < val y → f inf32 y = inf32
  infy : ∀ x : Binary32, Fin32 x → 0 < val x → f x inf32 = if k then inf32 else ninf32
  both : ExecFloat.Binary.isNaN (f inf32 inf32) = true

/-- Within `2^p` ulp of the function for finite `x, y > 0`, or `±∞` where that leaves the finite range;
and the other inputs. -/
def Spec32 (k : Bool) (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y → 0 < val x → 0 < val y →
    Pow.Close32 (f x y) (F k (val x) (val y)) p) ∧ Ends32 k f

end

section
open Mathri.F64 Mathri.F64.XLog

/-- The inputs with an argument that is not finite and positive, in binary64. -/
structure Ends64 (k : Bool) (f : Binary64 → Binary64 → Binary64) : Prop where
  nan : ∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true
  /-- `x = ±0`, `y ≥ 0`. -/
  zero : ∀ x y : Binary64, Fin64 x → val x = 0 → y = inf64 ∨ (Fin64 y ∧ 0 ≤ val y) →
    f x y = if k then ExecFloat.Binary.abs y else zero64
  neg : ∀ x y : Binary64, ExecFloat.Binary.isNaN x = false → ExecFloat.Binary.isNaN y = false →
    Neg x ∨ Neg y → f x y = inf64
  /-- `x > 0`, `y = ±0`. -/
  pole : ∀ x y : Binary64, Pos x → Fin64 y → val y = 0 → f x y = inf64
  infx : ∀ y : Binary64, Fin64 y → 0 < val y → f inf64 y = inf64
  infy : ∀ x : Binary64, Fin64 x → 0 < val x → f x inf64 = if k then inf64 else ninf64
  both : ExecFloat.Binary.isNaN (f inf64 inf64) = true

/-- Within `2^p` ulp of the function for finite `x, y > 0`, or `±∞` where that leaves the finite range;
and the other inputs. -/
def Spec64 (k : Bool) (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y → 0 < val x → 0 < val y →
    Close64 (f x y) (F k (val x) (val y)) p) ∧ Ends64 k f

end

/-- Correct rounding for finite `x, y > 0`; and the other inputs. -/
def Spec32CR (k : Bool) (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → 0 < F32.val x → 0 < F32.val y →
    Pow.RN32 (f x y) (F k (F32.val x) (F32.val y))) ∧ Ends32 k f

/-- Correct rounding for finite `x, y > 0`; and the other inputs. -/
def Spec64CR (k : Bool) (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 0 < F64.val x → 0 < F64.val y →
    F64.RN64 (f x y) (F k (F64.val x) (F64.val y))) ∧ Ends64 k f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 (k : Bool) where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Spec32 k fn.run p

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 (k : Bool) where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 k fn.run p

end Mathri.Special.RelEntr
