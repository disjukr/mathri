/-
The promises of `gamma_p` and `gamma_q` in binary32.

`gamma_p(a, x)` is `P(a, x) = (1/Γ(a))·∫_0^x t^(a-1)·e^-t dt` and `gamma_q(a, x)` is `Q(a, x) = 1 - P(a, x)`, for finite
`a, x > 0`. At the ends the limits, where one exists whatever way the arguments go there: `P = 0` at `x = 0` and at
`a = +∞` with a finite `x`, `P = 1` at `x = +∞` with a finite `a` and at `a = 0` with `x > 0`. Both arguments zero, both
`+∞`, a negative argument, `-∞` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.Special.Beta.Spec
public import Mathri.Special.GammaInc.Cmp

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos32 Zero32 Neg32)

/-- `P` (`c = false`) or `Q` (`c = true`). -/
noncomputable def pqR (c : Bool) (a x : ℝ) : ℝ := if c then igammac a x else igamma a x

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- The value where `P` is `0`, and where it is `1`. -/
def atP0 (c : Bool) : Binary32 := if c then one32 else F32.zero32
def atP1 (c : Bool) : Binary32 := if c then F32.zero32 else one32

/-- `gamma_p` and `gamma_q` where an argument is not finite and positive (binary32). -/
def Ends32 (c : Bool) (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ a x : Binary32, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN x = true ∨ Neg32 a ∨ Neg32 x) →
    ExecFloat.Binary.isNaN (f a x) = true) ∧
  (∀ a x : Binary32, (Zero32 a ∧ Zero32 x ∨ a = F32.inf32 ∧ x = F32.inf32) → ExecFloat.Binary.isNaN (f a x) = true) ∧
  (∀ a x : Binary32, ((Pos32 a ∨ a = F32.inf32) ∧ Zero32 x ∨ a = F32.inf32 ∧ Pos32 x) → f a x = atP0 c) ∧
  (∀ a x : Binary32, (Zero32 a ∧ (Pos32 x ∨ x = F32.inf32) ∨ Pos32 a ∧ x = F32.inf32) → f a x = atP1 c)

/-- Within `2^p` binary32 ulp of `P(a, x)` or `Q(a, x)` for finite positive `a` and `x`, and the ends. -/
def Spec32 (c : Bool) (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a x : Binary32, Pos32 a → Pos32 x →
    F32.Fin32 (f a x) ∧
      |F32.val (f a x) - pqR c (F32.val a) (F32.val x)| ≤ 2 ^ p * F32.ulp (pqR c (F32.val a) (F32.val x))) ∧
  Ends32 c f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 (c : Bool) where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Spec32 c fn.run p

end Mathri.Special.GammaInc
