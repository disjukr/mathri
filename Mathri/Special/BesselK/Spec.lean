/-
The promises of `k0`, `k1`, `k2` and of `k0e`, `k1e`: `K_n(x)` and `e^x·K_n(x)` for `x > 0`, with `K_n` the modified Bessel
function of the second kind (`kR`, DLMF 10.32.9: `K_n(x) = ∫₀^∞ e^(-x·cosh t)·cosh(n·t) dt`), in binary32.

They decrease from `+∞` at 0 to 0. `±0` give `+∞`, `+∞` gives `+0`, and NaN and every `x < 0`, where `K_n` is not real,
give NaN. `K₁` and `K₂` leave the finite range near 0.
-/
module

public import Mathri.Special.BesselK.Int
public import Mathri.Pow.Spec
public import Mathri.F32.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.BesselK

open FloatLib.Floats

/-- `e^x·K_n(x)`. -/
noncomputable def keR (n : ℕ) (x : ℝ) : ℝ := Real.exp x * kR n x

/-- The values at NaN, `±∞`, `±0` and below `0`. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = F32.zero32 ∧ ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.inf32) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `R(x)` at every finite `x > 0`, `+∞` only where that reaches beyond the largest finite
value, and the ends. -/
def Spec32 (R : ℝ → ℝ) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Pow.Close32 (f x) (R (F32.val x)) p) ∧ Ends32 f

/-- A binary32 MathriIR function together with its `Spec32` for `K_n`. -/
structure CertifiedKf (n : ℕ) where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 (kR n) fn.run p

/-- A binary32 MathriIR function together with its `Spec32` for `e^x·K_n(x)`. -/
structure CertifiedKef (n : ℕ) where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 (keR n) fn.run p

end Mathri.Special.BesselK
