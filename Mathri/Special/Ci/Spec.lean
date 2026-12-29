/-
The promise of `ci`, the cosine integral `Ci(x) = γ + ln x + ∫₀ˣ (cos t - 1)/t dt` for `x > 0` (`ciR`, DLMF 6.2.13), in
binary32 and binary64.

`Ci` increases from `-∞` to `0.472` at `π/2` and then oscillates about 0, as `sin(x)/x` for large `x`. It vanishes near every
multiple of `π`, as close to a floating-point number as chance has it: a relative bound at all of these would need a
search of the closest numbers, and as much more precision. The promise is therefore (`tol64`, `tol32`) in ulps for `x < 8` and for
`x ≥ 2^120`, where `Ci(x)` is `sin(x)/x` up to less than an ulp, and between them in ulps or against `1/x`, whichever is larger;
`1/x` is about what `|Ci|` reaches between two zeros.

`±0` give `-∞`, `+∞` gives `+0`, and NaN and every `x < 0`, where `Ci` is not real, give NaN.
-/
module

public import Mathri.Special.Real.SinInt
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Ci

open Mathri.Special.SinInt FloatLib.Floats

/-- The unit of the binary64 promise: an ulp of `Ci(x)`, or `2^-55/x` if that is larger and `8 ≤ x < 2^120`. -/
noncomputable def tol64 (x : ℝ) : ℝ := if 8 ≤ x ∧ x < 2 ^ 120 then max (F64.ulp (ciR x)) (1 / 2 ^ 55 / x) else F64.ulp (ciR x)

/-- The unit of the binary32 promise: an ulp of `Ci(x)`, or `2^-52/x` if that is larger and `8 ≤ x < 2^120`. -/
noncomputable def tol32 (x : ℝ) : ℝ := if 8 ≤ x ∧ x < 2 ^ 120 then max (F32.ulp (ciR x)) (1 / 2 ^ 52 / x) else F32.ulp (ciR x)

/-- `ci` on NaN, `±∞`, `±0` and below `0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0 ∧ ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.ninf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` times `tol64 x` of `Ci(x)` at every finite `x > 0`, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - ciR (F64.val x)| ≤ 2 ^ p * tol64 (F64.val x)) ∧ Ends64 f

/-- `cif` on NaN, `±∞`, `±0` and below `0`. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = ExecFloat.Binary.ofNatBits 0 ∧ ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.ninf32) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` times `tol32 x` of `Ci(x)` at every finite `x > 0`, and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - ciR (F32.val x)| ≤ 2 ^ p * tol32 (F32.val x)) ∧ Ends32 f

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

end Mathri.Special.Ci
