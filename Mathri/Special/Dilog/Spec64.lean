/-
What the binary64 `dilog` promises: the real dilogarithm `Re Li₂(x) = -∫₀ˣ log|1-t|/t dt` (`Mathri.Special.Dilog.dilog`)
within `2^p` ulp for every finite `x`, next to its zeros too; `±0` give `±0`, both infinities `-∞` (the limits), and NaN
gives NaN. As the binary32 one (`DilogSpec32`).
-/
module

public import Mathri.Special.Dilog.Real
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Dilog

open FloatLib.Floats

/-- The promise of a binary64 `dilog`. -/
def DilogSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.Fin64 (f x) ∧
    |F64.val (f x) - dilog (F64.val x)| ≤ 2 ^ p * F64.ulp (dilog (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧
  f F64.inf64 = F64.ninf64 ∧ f F64.ninf64 = F64.ninf64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its promise. -/
structure CertifiedDilog where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : DilogSpec64 fn.run p

end Mathri.Special.Dilog
