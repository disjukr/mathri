/-
The promise of binary64 `zeta(s, q)`: `Mathri.Special.Zeta.Spec` in the other format.
-/
module

public import Mathri.Special.Zeta.Real
public import Mathri.Pow.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result

@[expose] public section

namespace Mathri.Special.Zeta

open FloatLib.Floats Mathri.Pow

/-- `s > 1`, `+∞` included. -/
def Above64 (s : Binary64) : Prop := (F64.Fin64 s ∧ 1 < F64.val s) ∨ s = F64.inf64

/-- Within `2^p` binary64 ulp of `ζ(s, q)` for finite `s > 1`, `q > 0`, or `+∞` where the largest finite value
is that near to it or exceeded; the limits at `s = 1`, `s = +∞` and `q = +∞`; `+∞` at the integers `q ≤ 0`;
NaN for `s < 1`, for any other `q < 0` and for NaN. -/
def ZetaSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ s q : Binary64, F64.Fin64 s → F64.Fin64 q → 1 < F64.val s → 0 < F64.val q →
    F64.Close64 (f s q) (hz (F64.val s) (F64.val q)) p) ∧
  (∀ s q : Binary64, F64.Fin64 s → F64.val s = 1 → ExecFloat.Binary.isNaN q = false → f s q = F64.inf64) ∧
  (∀ s q : Binary64, (F64.Fin64 s ∧ F64.val s < 1) ∨ s = F64.ninf64 → ExecFloat.Binary.isNaN (f s q) = true) ∧
  (∀ s q : Binary64, Above64 s → F64.Fin64 q → F64.val q ≤ 0 → IsInt (F64.val q) → f s q = F64.inf64) ∧
  (∀ s q : Binary64, Above64 s → (F64.Fin64 q ∧ F64.val q < 0 ∧ ¬ IsInt (F64.val q)) ∨ q = F64.ninf64 →
    ExecFloat.Binary.isNaN (f s q) = true) ∧
  (∀ s : Binary64, Above64 s → F64.Fin64 (f s F64.inf64) ∧ F64.val (f s F64.inf64) = 0) ∧
  (∀ q : Binary64, F64.Fin64 q → 0 < F64.val q →
    (F64.val q < 1 → f F64.inf64 q = F64.inf64) ∧
    (F64.val q = 1 → F64.Fin64 (f F64.inf64 q) ∧ F64.val (f F64.inf64 q) = 1) ∧
    (1 < F64.val q → F64.Fin64 (f F64.inf64 q) ∧ F64.val (f F64.inf64 q) = 0)) ∧
  (∀ s q : Binary64, ExecFloat.Binary.isNaN s = true ∨ ExecFloat.Binary.isNaN q = true →
    ExecFloat.Binary.isNaN (f s q) = true)

/-- A binary64 MathriIR function together with its `ZetaSpec64`. -/
structure CertifiedZeta where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : ZetaSpec64 fn.run p

end Mathri.Special.Zeta
