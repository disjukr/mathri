/-
The promises of the binary64 `k0`, `k1`, `k2` and of `k0e`, `k1e`: `K_n(x)` and `e^x·K_n(x)` for `x > 0` (`kR`, `keR` of
`Mathri.Special.BesselK.Spec`), within `2^p` ulp, subnormal results included. `±0` give `+∞`, `+∞` gives `+0`, and NaN and
every `x < 0`, where `K_n` is not real, give NaN. `K₁` and `K₂` leave the finite range near 0.
-/
module

public import Mathri.Special.BesselK.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.F64 FloatLib.Floats

/-- The values at NaN, `±∞`, `±0` and below `0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = zero64 ∧ ExecFloat.Binary.isNaN (f ninf64) = true ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = inf64) ∧
  (∀ x : Binary64, Fin64 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `R(x)` at every finite `x > 0`, `+∞` only where that reaches beyond the largest finite
value, and the ends. -/
def Spec64 (R : ℝ → ℝ) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → Close64 (f x) (R (val x)) p) ∧ Ends64 f

/-- A binary64 MathriIR function together with its `Spec64` for `K_n`. -/
structure CertifiedK64 (n : ℕ) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 (kR n) fn.run p

/-- A binary64 MathriIR function together with its `Spec64` for `e^x·K_n(x)`. -/
structure CertifiedKe64 (n : ℕ) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 (keR n) fn.run p

end Mathri.Special.BesselK.F64
