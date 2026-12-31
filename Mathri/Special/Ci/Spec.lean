/-
The promise of `ci`, the cosine integral `Ci(x) = γ + ln x + ∫₀ˣ (cos t - 1)/t dt` for `x > 0` (`ciR`, DLMF 6.2.13), in
binary32 and binary64.

`Ci` increases from `-∞` to `0.472` at `π/2` and then oscillates about 0, as `sin(x)/x` for large `x`. It vanishes near every
multiple of `π`, as close to a floating-point number as chance has it: a relative bound at all of these would need a
search of the closest numbers, and as much more precision. The promise is therefore `F32.AmpClose` (`_pNa`) with the amplitude `1/x`,
about what `|Ci|` reaches between two zeros, for `8 ≤ x < 2^120`: an ulp or `2^-24/x` (`2^-53/x` in binary64), whichever is larger. It is
in ulps for `x < 8` and for `x ≥ 2^120`, where `Ci(x)` is `sin(x)/x` up to less than an ulp. A stronger one holds (`Strong64`,
`Strong32`), with `2^-55/x` and `2^-52/x` (`tol64`, `tol32`).

`±0` give `-∞`, `+∞` gives `+0`, and NaN and every `x < 0`, where `Ci` is not real, give NaN.
-/
module

public import Mathri.Special.Real.SinInt
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR
public import Mathri.Promise.Amp

@[expose] public section

namespace Mathri.Special.Ci

open Mathri.Special.SinInt FloatLib.Floats

/-- The amplitude of `Ci`, where the promise is not in ulps alone. -/
noncomputable def amp (x : ℝ) : ℝ := if 8 ≤ x ∧ x < 2 ^ 120 then 1 / x else 0

/-- The unit of the stronger binary64 bound: an ulp of `Ci(x)`, or `2^-55/x` if that is larger and `8 ≤ x < 2^120`. -/
noncomputable def tol64 (x : ℝ) : ℝ := if 8 ≤ x ∧ x < 2 ^ 120 then max (F64.ulp (ciR x)) (1 / 2 ^ 55 / x) else F64.ulp (ciR x)

/-- The unit of the stronger binary32 bound: an ulp of `Ci(x)`, or `2^-52/x` if that is larger and `8 ≤ x < 2^120`. -/
noncomputable def tol32 (x : ℝ) : ℝ := if 8 ≤ x ∧ x < 2 ^ 120 then max (F32.ulp (ciR x)) (1 / 2 ^ 52 / x) else F32.ulp (ciR x)

/-- `ci` on NaN, `±∞`, `±0` and below `0`. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0 ∧ ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.ninf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Finite, and within `2^p` ulp of `Ci(x)`, or `2^p` units of its amplitude, at every finite `x > 0`, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧ F64.AmpClose (f x) (ciR (F64.val x)) (amp (F64.val x)) p) ∧ Ends64 f

/-- Within `2^p` times `tol64 x` of `Ci(x)` at every finite `x > 0`, and the ends. -/
def Strong64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - ciR (F64.val x)| ≤ 2 ^ p * tol64 (F64.val x)) ∧ Ends64 f

/-- `cif` on NaN, `±∞`, `±0` and below `0`. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = ExecFloat.Binary.ofNatBits 0 ∧ ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.ninf32) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Finite, and within `2^p` ulp of `Ci(x)`, or `2^p` units of its amplitude, at every finite `x > 0`, and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
    F32.Fin32 (f x) ∧ F32.AmpClose (f x) (ciR (F32.val x)) (amp (F32.val x)) p) ∧ Ends32 f

/-- Within `2^p` times `tol32 x` of `Ci(x)` at every finite `x > 0`, and the ends. -/
def Strong32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - ciR (F32.val x)| ≤ 2 ^ p * tol32 (F32.val x)) ∧ Ends32 f

theorem Strong64.spec {f : Binary64 → Binary64} {p : ℤ} (h : Strong64 f p) : Spec64 f p := by
  refine ⟨fun x fx h0 => ?_, h.2⟩
  obtain ⟨a, b⟩ := h.1 x fx h0
  refine ⟨a, .inl ⟨a, b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩⟩
  unfold tol64 amp
  split_ifs
  · refine max_le_max le_rfl ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · exact le_max_left _ _

theorem Strong32.spec {f : Binary32 → Binary32} {p : ℤ} (h : Strong32 f p) : Spec32 f p := by
  refine ⟨fun x fx h0 => ?_, h.2⟩
  obtain ⟨a, b⟩ := h.1 x fx h0
  refine ⟨a, .inl ⟨a, b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩⟩
  unfold tol32 amp
  split_ifs
  · refine max_le_max le_rfl ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · exact le_max_left _ _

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
