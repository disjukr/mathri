/-
The promise of `chi`, the hyperbolic cosine integral `Chi(x) = γ + ln x + ∫₀ˣ (cosh t - 1)/t dt` for `x > 0` (`chiR`,
DLMF 6.2.16), in binary32 and binary64.

`Chi` increases from `-∞`, vanishes at `0.52382257…` and is about `e^x/(2x)` for large `x`. `±0` give `-∞`, `+∞` gives `+∞`,
and NaN and every `x < 0`, where `Chi` is not real, give NaN.
-/
module

public import Mathri.Pow.Spec
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Chi

open FloatLib.Floats

/-- The hyperbolic cosine integral of `x > 0`. -/
noncomputable def chiR (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log x + ∫ t in (0 : ℝ)..x, (Real.cosh t - 1) / t

/-- `chi` on NaN, `±∞`, `±0` and below `0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.inf64 ∧ ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.ninf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `Chi(x)` at every finite `x > 0`, `+∞` only where that reaches beyond the largest finite
value, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.Close64 (f x) (chiR (F64.val x)) p) ∧ Ends64 f

/-- `chif` on NaN, `±∞`, `±0` and below `0`. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = F32.inf32 ∧ ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.ninf32) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `Chi(x)` at every finite `x > 0`, `+∞` only where that reaches beyond the largest finite
value, and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Pow.Close32 (f x) (chiR (F32.val x)) p) ∧ Ends32 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.Chi
