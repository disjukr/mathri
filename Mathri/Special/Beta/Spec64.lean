/-
The promise of `beta` in binary64: `B(a, b) = Γ(a)Γ(b)/Γ(a + b)` for `a, b > 0`. The special inputs are those of `betaf`
(`Mathri.Special.Beta.Spec`): `+∞` at a zero of either sign with a zero or a finite positive argument, `+0` at `+∞` with `+∞`
or a finite positive argument; a negative argument, `-∞`, a zero with `+∞`, and NaN give NaN.
-/
module

public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR
public import Mathri.Special.Beta.Real

@[expose] public section

namespace Mathri.Special.Beta

open FloatLib.Floats

/-- A finite positive number. -/
def Pos64 (x : Binary64) : Prop := F64.Fin64 x ∧ 0 < F64.val x
/-- `±0`. -/
def Zero64 (x : Binary64) : Prop := F64.Fin64 x ∧ F64.val x = 0
/-- A finite negative number, or `-∞`. -/
def Neg64 (x : Binary64) : Prop := x = F64.ninf64 ∨ (F64.Fin64 x ∧ F64.val x < 0)

/-- The special inputs of `beta` and `lbeta`, `r` their value at `+∞`. -/
def Ends64 (r : Binary64) (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ a b : Binary64, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN b = true ∨ Neg64 a ∨ Neg64 b) →
    ExecFloat.Binary.isNaN (f a b) = true) ∧
  (∀ a b : Binary64, (Zero64 a ∧ b = F64.inf64 ∨ a = F64.inf64 ∧ Zero64 b) →
    ExecFloat.Binary.isNaN (f a b) = true) ∧
  (∀ a b : Binary64, (Zero64 a ∧ (Zero64 b ∨ Pos64 b) ∨ Pos64 a ∧ Zero64 b) → f a b = F64.inf64) ∧
  (∀ a b : Binary64, (a = F64.inf64 ∧ (b = F64.inf64 ∨ Pos64 b) ∨ Pos64 a ∧ b = F64.inf64) → f a b = r)

/-- Within `2^p` ulp of `B(a, b)` for finite positive `a` and `b`, or `+∞` where a value within `2^p` ulp of it lies beyond the
largest finite binary64, and the special inputs. -/
def BetaSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a b : Binary64, Pos64 a → Pos64 b → F64.Close64 (f a b) (betaR (F64.val a) (F64.val b)) p) ∧ Ends64 F64.zero64 f

/-- A binary64 MathriIR function together with its `BetaSpec64`. -/
structure CertifiedBeta64 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : BetaSpec64 fn.run p

end Mathri.Special.Beta
