/-
The promises of `comp_ellint_3(k, n)`, the complete elliptic integral of the third kind

    Π(n, k) = ∫₀^{π/2} dθ/((1 - n sin²θ)√(1 - k² sin²θ))        (`Mathri.Real.incP n (k^2) (π/2)`),

with the arguments and the sign of `n` of C++17's `std::comp_ellint_3`: `|k| ≤ 1` and any real `n`, for `n > 1` the Cauchy principal
value. At `n = 1`, and for `n < 1` at `|k| = 1`, the integral of a positive function diverges: `+∞`. For `n > 1` the principal value
goes to `-∞` as `|k|` goes to 1. `n = -∞` gives `+0` and `n = +∞` gives `-0`, the limits, for `|k| < 1`; for `|k| = 1` there is none.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.Pow.Spec
public import Mathri.Special.Real.EllP

@[expose] public section

namespace Mathri.Special.CompEllint3

open FloatLib.Floats

/-- `comp_ellint_3` where it is not a finite integral (binary32). -/
def Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ k n : Binary32, F32.Fin32 k → |F32.val k| ≤ 1 → F32.Fin32 n → F32.val n = 1 → f k n = F32.inf32) ∧
  (∀ k n : Binary32, F32.Fin32 k → |F32.val k| = 1 → F32.Fin32 n → F32.val n < 1 → f k n = F32.inf32) ∧
  (∀ k n : Binary32, F32.Fin32 k → |F32.val k| = 1 → F32.Fin32 n → 1 < F32.val n → f k n = F32.ninf32) ∧
  (∀ k : Binary32, F32.Fin32 k → |F32.val k| < 1 → f k F32.ninf32 = ExecFloat.Binary.ofNatBits 0) ∧
  (∀ k : Binary32, F32.Fin32 k → |F32.val k| < 1 → f k F32.inf32 = ExecFloat.Binary.ofNatBits 0x80000000) ∧
  (∀ k n : Binary32, F32.Fin32 k → |F32.val k| = 1 → ¬F32.Fin32 n → ExecFloat.Binary.isNaN (f k n) = true) ∧
  (∀ k n : Binary32, ¬(F32.Fin32 k ∧ |F32.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN n = true → ExecFloat.Binary.isNaN (f k n) = true)

/-- Within `2^p` binary32 ulp of `Π(n, k)` for finite `|k| < 1` and `n ≠ 1`, and the ends. -/
def Spec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ k n : Binary32, F32.Fin32 k → F32.Fin32 n → |F32.val k| < 1 → F32.val n ≠ 1 →
    Pow.Close32 (f k n) (Mathri.Real.incP (F32.val n) (F32.val k ^ 2) (Real.pi / 2)) p) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.CompEllint3
