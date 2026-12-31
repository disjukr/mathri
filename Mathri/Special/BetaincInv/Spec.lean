/-
The promises of `betainc_reg_inv` and `betaincc_reg_inv` in binary32.

For finite `a, b > 0`, `I_x(a, b)` rises from 0 to 1 for `x` from 0 to 1. For `0 < p < 1`, `betainc_reg_inv(a, b, p)` is the `x` with
`I_x(a, b) = p`, and `betaincc_reg_inv(a, b, p)` the one with `1 - I_x(a, b) = p`. At `p = ±0` and `p = 1` they are the ends of `(0, 1)`. An `a` or
`b` that is not finite and positive, a `p` outside `[0, 1]` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.IR.Three
public import Mathri.Special.BetaincReg.Spec

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos32 Zero32 Neg32)
open Mathri.Special.GammaInc (one32)

/-- `I_x(a, b)`, or `1 - I_x(a, b)`. -/
noncomputable def tailR (c : Bool) (a b x : ℝ) : ℝ := if c then 1 - betainc a b x else betainc a b x

/-- The value for `p = 0` of the inverse of `I` (`c = false`) or of `1 - I` (`c = true`). -/
def at0 (c : Bool) : Binary32 := if c then one32 else F32.zero32

/-- The ends of `p`, and the arguments outside the domain (binary32). -/
def Ends32 (c : Bool) (f : Binary32 → Binary32 → Binary32 → Binary32) : Prop :=
  (∀ a b p : Binary32, (¬ Pos32 a ∨ ¬ Pos32 b) → ExecFloat.Binary.isNaN (f a b p) = true) ∧
  (∀ a b p : Binary32, (ExecFloat.Binary.isNaN p = true ∨ Neg32 p ∨ p = F32.inf32 ∨ F32.Fin32 p ∧ 1 < F32.val p) →
    ExecFloat.Binary.isNaN (f a b p) = true) ∧
  (∀ a b p : Binary32, Pos32 a → Pos32 b → Zero32 p → f a b p = at0 c) ∧
  (∀ a b p : Binary32, Pos32 a → Pos32 b → p = one32 → f a b p = at0 (!c))

/-- Within `2^p` binary32 ulp of the `x` with `I_x(a, b) = q` or `1 - I_x(a, b) = q`, for finite `a, b > 0` and `0 < q < 1`; and the ends. -/
def Spec32 (c : Bool) (f : Binary32 → Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a b q : Binary32, Pos32 a → Pos32 b → Pos32 q → F32.val q < 1 →
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (∀ y : ℝ, 0 < y → y < 1 → (tailR c (F32.val a) (F32.val b) y = F32.val q ↔ y = x)) ∧
      F32.Fin32 (f a b q) ∧ |F32.val (f a b q) - x| ≤ 2 ^ p * F32.ulp x) ∧
  Ends32 c f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 (c : Bool) where
  fn : Mathri.IR.Fn3
  p : ℤ
  theorem_ : String
  sound : Spec32 c fn.run p

end Mathri.Special.BetaincInv
