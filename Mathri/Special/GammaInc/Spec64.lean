/-
The promises of `gamma_p` and `gamma_q` in binary64: as in binary32 (`Mathri.Special.GammaInc.Spec`), the values at the ends included.
-/
module

public import Mathri.F64.Result
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.Special.Beta.Spec64
public import Mathri.Special.GammaInc.Spec

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Beta (Pos64 Zero64 Neg64)

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- The value where `P` is `0`, and where it is `1`. -/
def atP0D (c : Bool) : Binary64 := if c then one64 else F64.zero64
def atP1D (c : Bool) : Binary64 := if c then F64.zero64 else one64

/-- `gamma_p` and `gamma_q` where an argument is not finite and positive (binary64). -/
def Ends64 (c : Bool) (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ a x : Binary64, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN x = true ∨ Neg64 a ∨ Neg64 x) →
    ExecFloat.Binary.isNaN (f a x) = true) ∧
  (∀ a x : Binary64, (Zero64 a ∧ Zero64 x ∨ a = F64.inf64 ∧ x = F64.inf64) → ExecFloat.Binary.isNaN (f a x) = true) ∧
  (∀ a x : Binary64, ((Pos64 a ∨ a = F64.inf64) ∧ Zero64 x ∨ a = F64.inf64 ∧ Pos64 x) → f a x = atP0D c) ∧
  (∀ a x : Binary64, (Zero64 a ∧ (Pos64 x ∨ x = F64.inf64) ∨ Pos64 a ∧ x = F64.inf64) → f a x = atP1D c)

/-- Within `2^p` binary64 ulp of `P(a, x)` or `Q(a, x)` for finite positive `a` and `x`, and the ends. -/
def Spec64 (c : Bool) (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a x : Binary64, Pos64 a → Pos64 x → F64.Close64 (f a x) (pqR c (F64.val a) (F64.val x)) p) ∧ Ends64 c f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 (c : Bool) where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 c fn.run p

end Mathri.Special.GammaInc
