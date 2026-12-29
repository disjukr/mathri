/-
The promise of `riemann_zeta`, the Riemann zeta function `ζ(s)` at every real `s` (C++17's name).

`ζ` has its only pole at `s = 1`, where the function gives `+∞`, the limit from the right, and its real
zeros are the negative even integers, where the result is exactly a zero (of either sign). `ζ(s) → 1` as
`s → +∞`. For `s → -∞` it oscillates with growing amplitude: at large negative `s` it is `±∞` (the
overflow) except at the zeros, and at `-∞` itself NaN.
-/
module

public import Mathri.Special.RiemannZeta.EulerMac
public import Mathri.Pow.Spec
public import Mathri.F32.Special
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.RiemannZeta

open FloatLib.Floats Mathri.Pow

/-- Within `2^p` binary32 ulp of `ζ(s)` at every finite `s ≠ 1`, or `±∞` where the largest finite value
is that near to `ζ(s)` or exceeded; a zero at the negative even integers; `+∞` at 1, 1 at `+∞`, NaN at `-∞` and NaN. -/
def RiemannZetaSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 1 → Close32 (f x) (zetaR (F32.val x)) p) ∧
  (∀ x : Binary32, F32.Fin32 x → (∃ n : ℕ, F32.val x = -(2 * (n + 1))) →
    F32.Fin32 (f x) ∧ F32.val (f x) = 0) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 1 → f x = F32.inf32) ∧
  F32.Fin32 (f F32.inf32) ∧ F32.val (f F32.inf32) = 1 ∧
  ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its `RiemannZetaSpec32`. -/
structure CertifiedRiemannZetaf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : RiemannZetaSpec32 fn.run p

/-- Within `2^p` binary64 ulp of `ζ(s)` at every finite `s ≠ 1`, or `±∞` where the largest finite value
is that near to `ζ(s)` or exceeded; a zero at the negative even integers; `+∞` at 1, 1 at `+∞`, NaN at `-∞` and NaN. -/
def RiemannZetaSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 1 → F64.Close64 (f x) (zetaR (F64.val x)) p) ∧
  (∀ x : Binary64, F64.Fin64 x → (∃ n : ℕ, F64.val x = -(2 * (n + 1))) →
    F64.Fin64 (f x) ∧ F64.val (f x) = 0) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 1 → f x = F64.inf64) ∧
  F64.Fin64 (f F64.inf64) ∧ F64.val (f F64.inf64) = 1 ∧
  ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `RiemannZetaSpec64`. -/
structure CertifiedRiemannZeta where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : RiemannZetaSpec64 fn.run p

end Mathri.Special.RiemannZeta
