/-
The promises of `ellint_2(k, φ)`, the incomplete elliptic integral of the second kind

    E(k, φ) = ∫₀^φ √(1 - k² sin²θ) dθ        (`Mathri.Real.incE (k^2) φ`),

with the arguments of C++17's `std::ellint_2`: `|k| ≤ 1` and any real `φ`. `φ = ±∞` gives `φ`, a zero `φ` itself, and
`|k| > 1` or a NaN a NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.IR
public import Mathri.Pow.Spec
public import Mathri.Special.Real.EllInc

@[expose] public section

namespace Mathri.Special.Ellint2

open FloatLib.Floats

/-- `ellint_2` at an infinite and a zero `φ`, and out of its domain (binary32). -/
def Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ k x : Binary32, F32.Fin32 k → |F32.val k| ≤ 1 → (x = F32.inf32 ∨ x = F32.ninf32 ∨ F32.Fin32 x ∧ F32.val x = 0) → f k x = x) ∧
  (∀ k x : Binary32, ¬(F32.Fin32 k ∧ |F32.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f k x) = true)

/-- Within `2^p` binary32 ulp of `E(k, φ)` for finite `|k| ≤ 1` and `φ` (or `±∞` where a value within `2^p` ulp of it lies beyond the
largest finite binary32: `Mathri.Pow.Close32`), and the ends. -/
def Spec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ k x : Binary32, F32.Fin32 k → F32.Fin32 x → |F32.val k| ≤ 1 →
    Pow.Close32 (f k x) (Mathri.Real.incE (F32.val k ^ 2) (F32.val x)) p) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.Ellint2
