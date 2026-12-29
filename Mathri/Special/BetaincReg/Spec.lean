/-
The promise of `betainc_regf(a, b, x)`, `I_x(a, b) = (1/B(a, b))·∫_0^x t^(a-1)·(1-t)^(b-1) dt`, for finite `a, b > 0` and `0 < x < 1`.

At the ends the limits in `a` and `b` for a fixed `x`, as SciPy has them: `I_x` is the distribution function of the beta distribution, which
tends to a point mass at 0 for `a → 0` and `b → ∞` and at 1 for `b → 0` and `a → ∞`. So `I_0 = 0`, `I_1 = 1`, and in between `1` and `0`.
`a` and `b` both zero or both `+∞`, a negative one, `x` outside `[0, 1]` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.IR.Three
public import Mathri.Special.Beta.Spec
public import Mathri.Special.GammaInc.Spec
public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos32 Zero32 Neg32)
open Mathri.Special.GammaInc (one32)

/-- `a` and `b` for which a value exists, one of them zero or `+∞`: the point mass at 0, and at 1. -/
def Mass0 (a b : Binary32) : Prop := Zero32 a ∧ (Pos32 b ∨ b = F32.inf32) ∨ Pos32 a ∧ b = F32.inf32
def Mass1 (a b : Binary32) : Prop := Zero32 b ∧ (Pos32 a ∨ a = F32.inf32) ∨ Pos32 b ∧ a = F32.inf32

/-- `betainc_reg` where `a` or `b` is not finite and positive or `x` not between 0 and 1 (binary32). -/
def Ends32 (f : Binary32 → Binary32 → Binary32 → Binary32) : Prop :=
  (∀ a b x : Binary32, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN b = true ∨ ExecFloat.Binary.isNaN x = true ∨
      Neg32 a ∨ Neg32 b ∨ Neg32 x ∨ x = F32.inf32 ∨ F32.Fin32 x ∧ 1 < F32.val x) → ExecFloat.Binary.isNaN (f a b x) = true) ∧
  (∀ a b x : Binary32, (Zero32 a ∧ Zero32 b ∨ a = F32.inf32 ∧ b = F32.inf32) → ExecFloat.Binary.isNaN (f a b x) = true) ∧
  (∀ a b x : Binary32, (Pos32 a ∧ Pos32 b ∨ Mass0 a b ∨ Mass1 a b) → (Zero32 x → f a b x = F32.zero32) ∧
    (F32.Fin32 x → F32.val x = 1 → f a b x = one32)) ∧
  (∀ a b x : Binary32, Pos32 x → F32.val x < 1 → (Mass0 a b → f a b x = one32) ∧ (Mass1 a b → f a b x = F32.zero32))

/-- Within `2^p` binary32 ulp of `I_x(a, b)` for finite positive `a` and `b` and `0 < x < 1`, and the ends. -/
def Spec32 (f : Binary32 → Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a b x : Binary32, Pos32 a → Pos32 b → Pos32 x → F32.val x < 1 →
    F32.Fin32 (f a b x) ∧ |F32.val (f a b x) - betainc (F32.val a) (F32.val b) (F32.val x)| ≤
      2 ^ p * F32.ulp (betainc (F32.val a) (F32.val b) (F32.val x))) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn3
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.BetaincReg
