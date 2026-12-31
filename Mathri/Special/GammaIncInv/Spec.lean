/-
The promises of `gamma_p_inv` and `gamma_q_inv` in binary32.

For finite `a > 0`, `P(a, ·)` rises from 0 to 1 on `(0, ∞)` and `Q(a, ·) = 1 - P(a, ·)` falls from 1 to 0. For `0 < p < 1`, `gamma_p_inv(a, p)`
is the `x > 0` with `P(a, x) = p`, and `gamma_q_inv(a, p)` the one with `Q(a, x) = p`. At `p = ±0` and `p = 1` they are the ends of `(0, ∞)`. An `a` that is not
finite and positive, a `p` outside `[0, 1]` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.Special.GammaInc.Spec

@[expose] public section

namespace Mathri.Special.GammaIncInv

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos32 Zero32 Neg32)
open Mathri.Special.GammaInc (pqR one32)

/-- Where the inverse of `P` (`c = false`) or `Q` (`c = true`) is 0, and where it is `+∞`. -/
def at0 (c : Bool) : Binary32 := if c then F32.inf32 else F32.zero32
def at1 (c : Bool) : Binary32 := if c then F32.zero32 else F32.inf32

/-- The ends of `p`, and the arguments outside the domain (binary32). -/
def Ends32 (c : Bool) (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ a p : Binary32, ¬ Pos32 a → ExecFloat.Binary.isNaN (f a p) = true) ∧
  (∀ a p : Binary32, (ExecFloat.Binary.isNaN p = true ∨ Neg32 p ∨ p = F32.inf32 ∨ F32.Fin32 p ∧ 1 < F32.val p) →
    ExecFloat.Binary.isNaN (f a p) = true) ∧
  (∀ a p : Binary32, Pos32 a → Zero32 p → f a p = at0 c) ∧
  (∀ a p : Binary32, Pos32 a → p = one32 → f a p = at1 c)

/-- Within `2^p` binary32 ulp of the `x > 0` with `P(a, x) = q` or `Q(a, x) = q`, for finite `a > 0` and `0 < q < 1`; and the ends. -/
def Spec32 (c : Bool) (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a q : Binary32, Pos32 a → Pos32 q → F32.val q < 1 →
    ∃ x : ℝ, 0 < x ∧ (∀ y : ℝ, 0 < y → (pqR c (F32.val a) y = F32.val q ↔ y = x)) ∧
      F32.Fin32 (f a q) ∧ |F32.val (f a q) - x| ≤ 2 ^ p * F32.ulp x) ∧
  Ends32 c f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 (c : Bool) where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Spec32 c fn.run p

end Mathri.Special.GammaIncInv
