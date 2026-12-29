/-
The promises of `ellint_3(k, ν, φ)`, the incomplete elliptic integral of the third kind

    Π(ν, φ, k) = ∫₀^φ dθ/((1 - ν sin²θ)√(1 - k² sin²θ))        (`pi3`, `Mathri.Real.incP ν (k^2) φ`),

with the arguments and the sign of `ν` of C++17's `std::ellint_3`: `|k| ≤ 1`, any real `ν` and any real `φ`, the Cauchy principal value
where the path crosses the poles `ν sin²θ = 1`.

Next to a pole `Π` goes to infinity and next to a zero, which it has for `ν > 1`, no bound in ulps alone is known: how near an argument
comes to them is not. So the promise is `F32.CondClose` (`_pNk`), within `2^N·(1 + κ)` ulp, with `κ·|Π|` the sum of `|xᵢ·∂Π/∂xᵢ|`
(`sens`). Two stronger ones: with the term of `φ` alone (`Strong32`), and within one ulp where `ν ≤ 1`, or `|φ| ≤ π/2` and `ν sin²φ` is
not within about `2^-9 cos²φ` of 1 (`Ulp32`).

The binary64 function has the same promises, with `2^-53` in the place of `2^-24` (`F64.CondClose`), and that of one ulp for
`ν ≤ 1` (`Ulp64`).
-/
module

public import Mathri.Promise.Cond
public import Mathri.IR.Three
public import Mathri.Special.Real.EllP

@[expose] public section

namespace Mathri.Special.Ellint3

open FloatLib.Floats _root_.Real

/-- `Π`. -/
noncomputable def pi3 (k ν φ : ℝ) : ℝ := Mathri.Real.incP ν (k ^ 2) φ

/-- `|φ·∂Π/∂φ|`. -/
noncomputable def sensφ (k ν φ : ℝ) : ℝ := |φ * deriv (fun t => pi3 k ν t) φ|

/-- `|k·∂Π/∂k| + |ν·∂Π/∂ν| + |φ·∂Π/∂φ|`. -/
noncomputable def sens (k ν φ : ℝ) : ℝ := |k * deriv (fun t => pi3 t ν φ) k| + |ν * deriv (fun t => pi3 k t φ) ν| + sensφ k ν φ

/-- Where `Π` is a real number, or `φ` a pole. -/
def Dom (k ν φ : ℝ) : Prop := |k| ≤ 1 ∧ (|φ| < π / 2 ∨ (|k| < 1 ∧ ν ≠ 1))

/-- Where one ulp is promised. -/
def UlpDom (ν φ : ℝ) : Prop := ν ≤ 1 ∨ (|φ| ≤ π / 2 ∧ cos φ ^ 2 ≤ 2 ^ 9 * (1 - ν * sin φ ^ 2))

/-- Whether the sign bit of `x` is set. -/
def Sgn (x : Binary32) : Prop := 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x

instance (x : Binary32) : Decidable (Sgn x) := inferInstanceAs (Decidable (_ ≤ _))

/-- `±∞` with the sign of `x`, or the other. -/
def infLike (x : Binary32) : Binary32 := if Sgn x then F32.ninf32 else F32.inf32
def infUnlike (x : Binary32) : Binary32 := if Sgn x then F32.inf32 else F32.ninf32

/-- `±0` with the sign of `x`, or the other. -/
def zeroLike (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (if Sgn x then 0x80000000 else 0)
def zeroUnlike (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (if Sgn x then 0 else 0x80000000)

def Inf32 (x : Binary32) : Prop := x = F32.inf32 ∨ x = F32.ninf32

/-- `ellint_3` where it is not a finite integral (binary32), `x` the amplitude. -/
def Ends32 (f : Binary32 → Binary32 → Binary32 → Binary32) : Prop :=
  -- `φ = ±0`
  (∀ k n x : Binary32, F32.Fin32 k → |F32.val k| ≤ 1 → ExecFloat.Binary.isNaN n = false → F32.Fin32 x → F32.val x = 0 → f k n x = x) ∧
  -- `φ` infinite; `|k| = 1` or `ν = 1` with `|φ| ≥ π/2`
  (∀ k n x : Binary32, F32.Fin32 k → |F32.val k| ≤ 1 → F32.Fin32 n →
    (Inf32 x ∨ (F32.Fin32 x ∧ π / 2 ≤ |F32.val x| ∧ (|F32.val k| = 1 ∨ F32.val n = 1))) →
    (F32.val n ≤ 1 → f k n x = infLike x) ∧ (1 < F32.val n → (Inf32 x → F32.val k ≠ 0) → f k n x = infUnlike x) ∧
      (1 < F32.val n → Inf32 x → F32.val k = 0 → ExecFloat.Binary.isNaN (f k n x) = true)) ∧
  -- `ν` infinite
  (∀ k x : Binary32, F32.Fin32 k → |F32.val k| ≤ 1 → F32.Fin32 x → F32.val x ≠ 0 → (|F32.val k| < 1 ∨ |F32.val x| < π / 2) →
    f k F32.ninf32 x = zeroLike x ∧ f k F32.inf32 x = zeroUnlike x) ∧
  (∀ k n x : Binary32, F32.Fin32 k → |F32.val k| ≤ 1 → Inf32 n → (Inf32 x ∨ (F32.Fin32 x ∧ |F32.val k| = 1 ∧ π / 2 ≤ |F32.val x|)) →
    ExecFloat.Binary.isNaN (f k n x) = true) ∧
  -- a pole
  (∀ k n x : Binary32, F32.Fin32 k → F32.Fin32 n → F32.Fin32 x → Dom (F32.val k) (F32.val n) (F32.val x) →
    F32.val n * sin (F32.val x) ^ 2 = 1 → ExecFloat.Binary.isNaN (f k n x) = false) ∧
  -- no integral
  (∀ k n x : Binary32, ¬(F32.Fin32 k ∧ |F32.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN n = true ∨ ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f k n x) = true)

/-- Within `2^p·(1 + κ)` binary32 ulp of `Π`, and the ends. -/
def Spec32 (f : Binary32 → Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ k n x : Binary32, F32.Fin32 k → F32.Fin32 n → F32.Fin32 x → Dom (F32.val k) (F32.val n) (F32.val x) →
    F32.val n * sin (F32.val x) ^ 2 ≠ 1 →
    F32.CondClose (f k n x) (pi3 (F32.val k) (F32.val n) (F32.val x)) (sens (F32.val k) (F32.val n) (F32.val x)) p) ∧
  Ends32 f

/-- **The error that a change of `φ` alone causes** is enough: within `2^p·(ulp Π + 2^-24·|φ·∂Π/∂φ|)`. -/
def Strong32 (f : Binary32 → Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ k n x : Binary32, F32.Fin32 k → F32.Fin32 n → F32.Fin32 x → Dom (F32.val k) (F32.val n) (F32.val x) →
    F32.val n * sin (F32.val x) ^ 2 ≠ 1 →
    F32.CondClose (f k n x) (pi3 (F32.val k) (F32.val n) (F32.val x)) (sensφ (F32.val k) (F32.val n) (F32.val x)) p

/-- **Within `2^p` ulp** on `UlpDom`. -/
def Ulp32 (f : Binary32 → Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ k n x : Binary32, F32.Fin32 k → F32.Fin32 n → F32.Fin32 x → Dom (F32.val k) (F32.val n) (F32.val x) →
    F32.val n * sin (F32.val x) ^ 2 ≠ 1 → UlpDom (F32.val n) (F32.val x) →
    F32.CondClose (f k n x) (pi3 (F32.val k) (F32.val n) (F32.val x)) 0 p

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn3
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

/-! ## Binary64 -/

/-- Where one ulp is promised of binary64. -/
def UlpDom64 (ν : ℝ) : Prop := ν ≤ 1

/-- Whether the sign bit of `x` is set. -/
def Sgn64 (x : Binary64) : Prop := 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x

instance (x : Binary64) : Decidable (Sgn64 x) := inferInstanceAs (Decidable (_ ≤ _))

/-- `±∞` with the sign of `x`, or the other. -/
def infLike64 (x : Binary64) : Binary64 := if Sgn64 x then F64.ninf64 else F64.inf64
def infUnlike64 (x : Binary64) : Binary64 := if Sgn64 x then F64.inf64 else F64.ninf64

/-- `±0` with the sign of `x`, or the other. -/
def zeroLike64 (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (if Sgn64 x then 0x8000000000000000 else 0)
def zeroUnlike64 (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (if Sgn64 x then 0 else 0x8000000000000000)

def Inf64 (x : Binary64) : Prop := x = F64.inf64 ∨ x = F64.ninf64

/-- `ellint_3` where it is not a finite integral (binary64), `x` the amplitude. -/
def Ends64 (f : Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  -- `φ = ±0`
  (∀ k n x : Binary64, F64.Fin64 k → |F64.val k| ≤ 1 → ExecFloat.Binary.isNaN n = false → F64.Fin64 x → F64.val x = 0 → f k n x = x) ∧
  -- `φ` infinite; `|k| = 1` or `ν = 1` with `|φ| ≥ π/2`
  (∀ k n x : Binary64, F64.Fin64 k → |F64.val k| ≤ 1 → F64.Fin64 n →
    (Inf64 x ∨ (F64.Fin64 x ∧ π / 2 ≤ |F64.val x| ∧ (|F64.val k| = 1 ∨ F64.val n = 1))) →
    (F64.val n ≤ 1 → f k n x = infLike64 x) ∧ (1 < F64.val n → (Inf64 x → F64.val k ≠ 0) → f k n x = infUnlike64 x) ∧
      (1 < F64.val n → Inf64 x → F64.val k = 0 → ExecFloat.Binary.isNaN (f k n x) = true)) ∧
  -- `ν` infinite
  (∀ k x : Binary64, F64.Fin64 k → |F64.val k| ≤ 1 → F64.Fin64 x → F64.val x ≠ 0 → (|F64.val k| < 1 ∨ |F64.val x| < π / 2) →
    f k F64.ninf64 x = zeroLike64 x ∧ f k F64.inf64 x = zeroUnlike64 x) ∧
  (∀ k n x : Binary64, F64.Fin64 k → |F64.val k| ≤ 1 → Inf64 n → (Inf64 x ∨ (F64.Fin64 x ∧ |F64.val k| = 1 ∧ π / 2 ≤ |F64.val x|)) →
    ExecFloat.Binary.isNaN (f k n x) = true) ∧
  -- a pole
  (∀ k n x : Binary64, F64.Fin64 k → F64.Fin64 n → F64.Fin64 x → Dom (F64.val k) (F64.val n) (F64.val x) →
    F64.val n * sin (F64.val x) ^ 2 = 1 → ExecFloat.Binary.isNaN (f k n x) = false) ∧
  -- no integral
  (∀ k n x : Binary64, ¬(F64.Fin64 k ∧ |F64.val k| ≤ 1) ∨ ExecFloat.Binary.isNaN n = true ∨ ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f k n x) = true)

/-- Within `2^p·(1 + κ)` binary64 ulp of `Π`, and the ends. -/
def Spec64 (f : Binary64 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ k n x : Binary64, F64.Fin64 k → F64.Fin64 n → F64.Fin64 x → Dom (F64.val k) (F64.val n) (F64.val x) →
    F64.val n * sin (F64.val x) ^ 2 ≠ 1 →
    F64.CondClose (f k n x) (pi3 (F64.val k) (F64.val n) (F64.val x)) (sens (F64.val k) (F64.val n) (F64.val x)) p) ∧
  Ends64 f

/-- **The error that a change of `φ` alone causes** is enough: within `2^p·(ulp Π + 2^-53·|φ·∂Π/∂φ|)`. -/
def Strong64 (f : Binary64 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ k n x : Binary64, F64.Fin64 k → F64.Fin64 n → F64.Fin64 x → Dom (F64.val k) (F64.val n) (F64.val x) →
    F64.val n * sin (F64.val x) ^ 2 ≠ 1 →
    F64.CondClose (f k n x) (pi3 (F64.val k) (F64.val n) (F64.val x)) (sensφ (F64.val k) (F64.val n) (F64.val x)) p

/-- **Within `2^p` ulp** on `UlpDom64`. -/
def Ulp64 (f : Binary64 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ k n x : Binary64, F64.Fin64 k → F64.Fin64 n → F64.Fin64 x → Dom (F64.val k) (F64.val n) (F64.val x) →
    F64.val n * sin (F64.val x) ^ 2 ≠ 1 → UlpDom64 (F64.val n) →
    F64.CondClose (f k n x) (pi3 (F64.val k) (F64.val n) (F64.val x)) 0 p

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn3D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Ellint3
