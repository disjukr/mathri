/-
The promise of `zeta(s, q)`, the Hurwitz zeta function `ζ(s, q) = Σ_{n ≥ 0} (n + q)^-s` (the function
of two arguments of SciPy and Cephes), for `s > 1` and `q > 0`.

Outside that domain: `s = 1`, the pole, gives `+∞`, the limit from the right, and `s < 1` gives NaN, as in
SciPy. For `s > 1` a zero or a negative integer `q` gives `+∞`, a term of the series being infinite there,
and any other negative `q` NaN: the values that SciPy gives there at the integers `s` are left out.
-/
module

public import Mathri.Special.Zeta.Real
public import Mathri.Pow.Spec
public import Mathri.F32.Special

@[expose] public section

namespace Mathri.Special.Zeta

open FloatLib.Floats Mathri.Pow

/-- `s > 1`, `+∞` included. -/
def Above32 (s : Binary32) : Prop := (F32.Fin32 s ∧ 1 < F32.val s) ∨ s = F32.inf32

/-- Within `2^p` binary32 ulp of `ζ(s, q)` for finite `s > 1`, `q > 0`, or `+∞` where the largest finite value
is that near to it or exceeded; the limits at `s = 1`, `s = +∞` and `q = +∞`; `+∞` at the integers `q ≤ 0`;
NaN for `s < 1`, for any other `q < 0` and for NaN. -/
def ZetaSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ s q : Binary32, F32.Fin32 s → F32.Fin32 q → 1 < F32.val s → 0 < F32.val q →
    Close32 (f s q) (hz (F32.val s) (F32.val q)) p) ∧
  (∀ s q : Binary32, F32.Fin32 s → F32.val s = 1 → ExecFloat.Binary.isNaN q = false → f s q = F32.inf32) ∧
  (∀ s q : Binary32, (F32.Fin32 s ∧ F32.val s < 1) ∨ s = F32.ninf32 → ExecFloat.Binary.isNaN (f s q) = true) ∧
  (∀ s q : Binary32, Above32 s → F32.Fin32 q → F32.val q ≤ 0 → IsInt (F32.val q) → f s q = F32.inf32) ∧
  (∀ s q : Binary32, Above32 s → (F32.Fin32 q ∧ F32.val q < 0 ∧ ¬ IsInt (F32.val q)) ∨ q = F32.ninf32 →
    ExecFloat.Binary.isNaN (f s q) = true) ∧
  (∀ s : Binary32, Above32 s → F32.Fin32 (f s F32.inf32) ∧ F32.val (f s F32.inf32) = 0) ∧
  (∀ q : Binary32, F32.Fin32 q → 0 < F32.val q →
    (F32.val q < 1 → f F32.inf32 q = F32.inf32) ∧
    (F32.val q = 1 → F32.Fin32 (f F32.inf32 q) ∧ F32.val (f F32.inf32 q) = 1) ∧
    (1 < F32.val q → F32.Fin32 (f F32.inf32 q) ∧ F32.val (f F32.inf32 q) = 0)) ∧
  (∀ s q : Binary32, ExecFloat.Binary.isNaN s = true ∨ ExecFloat.Binary.isNaN q = true →
    ExecFloat.Binary.isNaN (f s q) = true)

/-- A binary32 MathriIR function together with its `ZetaSpec32`. -/
structure CertifiedZetaf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : ZetaSpec32 fn.run p

end Mathri.Special.Zeta
