/-
The promise of `betainc_reg(a, b, x)` in binary64: `I_x(a, b)` for finite `a, b > 0` and `0 < x < 1`, and the ends of `betainc_regf`
(`Mathri.Special.BetaincReg.Spec`).
-/
module

public import Mathri.F64.Special
public import Mathri.IR.Three
public import Mathri.Special.Beta.Spec64
public import Mathri.Special.GammaInc.Spec64
public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos64 Zero64 Neg64)
open Mathri.Special.GammaInc (one64)

/-- `a` and `b` for which a value exists, one of them zero or `+∞`: the point mass at 0, and at 1. -/
def Mass0D (a b : Binary64) : Prop := Zero64 a ∧ (Pos64 b ∨ b = F64.inf64) ∨ Pos64 a ∧ b = F64.inf64
def Mass1D (a b : Binary64) : Prop := Zero64 b ∧ (Pos64 a ∨ a = F64.inf64) ∨ Pos64 b ∧ a = F64.inf64

/-- `betainc_reg` where `a` or `b` is not finite and positive or `x` not between 0 and 1 (binary64). -/
def Ends64 (f : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  (∀ a b x : Binary64, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN b = true ∨ ExecFloat.Binary.isNaN x = true ∨
      Neg64 a ∨ Neg64 b ∨ Neg64 x ∨ x = F64.inf64 ∨ F64.Fin64 x ∧ 1 < F64.val x) → ExecFloat.Binary.isNaN (f a b x) = true) ∧
  (∀ a b x : Binary64, (Zero64 a ∧ Zero64 b ∨ a = F64.inf64 ∧ b = F64.inf64) → ExecFloat.Binary.isNaN (f a b x) = true) ∧
  (∀ a b x : Binary64, (Pos64 a ∧ Pos64 b ∨ Mass0D a b ∨ Mass1D a b) → (Zero64 x → f a b x = F64.zero64) ∧
    (F64.Fin64 x → F64.val x = 1 → f a b x = one64)) ∧
  (∀ a b x : Binary64, Pos64 x → F64.val x < 1 → (Mass0D a b → f a b x = one64) ∧ (Mass1D a b → f a b x = F64.zero64))

/-- Within `2^p` binary64 ulp of `I_x(a, b)` for finite positive `a` and `b` and `0 < x < 1`, and the ends. -/
def Spec64 (f : Binary64 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a b x : Binary64, Pos64 a → Pos64 b → Pos64 x → F64.val x < 1 →
    F64.Fin64 (f a b x) ∧ |F64.val (f a b x) - betainc (F64.val a) (F64.val b) (F64.val x)| ≤
      2 ^ p * F64.ulp (betainc (F64.val a) (F64.val b) (F64.val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn3D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.BetaincReg
