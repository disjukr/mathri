/-
The promise of the binary64 `trigamma`, `ψ₁(x) = ∑ 1/(x + n)²` for `x > 0` (`Mathri.Special.Trigamma.Spec`), with the same
special values as in binary32: `±0` give `+∞`, `+∞` gives `+0`, every `x < 0` (`-∞` included) and NaN give NaN.
-/
module

public import Mathri.Special.Trigamma.Spec
public import Mathri.Special.Digamma.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Trigamma

open FloatLib.Floats

/-- Within `2^p` binary64 ulp of `ψ₁(x)` at every finite `x > 0`, `+∞` only where a value within `2^p` ulp lies beyond the
largest finite one; and the special values. -/
def TrigammaSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.Close64 (f x) (psi1 (F64.val x)) p) ∧
  f F64.zero64 = F64.inf64 ∧ f Mathri.Special.Digamma.nzero64 = F64.inf64 ∧ f F64.inf64 = F64.zero64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `TrigammaSpec64`. -/
structure CertifiedTrigamma where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : TrigammaSpec64 fn.run p

end Mathri.Special.Trigamma
