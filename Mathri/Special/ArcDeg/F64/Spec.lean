/-
What the binary64 `asind`, `acosd` and `atand` promise: `arcsin x`, `arccos x` and `arctan x` in degrees, `180/π`
times the radians, within `2^p` ulp. `atand(±∞) = ±90`, exactly; `atand(±0)` and `asind(±0)` are `±0`; `asind` and
`acosd` outside `[-1, 1]`, and every function on a NaN, give a NaN.
-/
module

public import Mathri.F64.EFT
public import Mathri.F64.Ops
public import Mathri.Special.ArcDeg.Spec

@[expose] public section

namespace Mathri.Special.ArcDeg

open FloatLib.Floats

/-- A binary64 result within `2^p` ulp of `v`. -/
def Close64 (p : ℤ) (y : Binary64) (v : ℝ) : Prop :=
  F64.Fin64 y ∧ |F64.val y - v| ≤ 2 ^ p * F64.ulp v

/-- The promise of a binary64 `atand`. -/
def AtanDSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Close64 p (f x) (Real.arctan (F64.val x) * (180 / Real.pi))) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = ExecFloat.Binary.ofNatBits 0x4056800000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = ExecFloat.Binary.ofNatBits 0xc056800000000000 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary64 `asind`. -/
def AsinDSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    Close64 p (f x) (Real.arcsin (F64.val x) * (180 / Real.pi))) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary64 `acosd`. -/
def AcosDSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    Close64 p (f x) (Real.arccos (F64.val x) * (180 / Real.pi))) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of `fn` in degrees in binary64. -/
def ArcDegSpec64 : ArcFn → (Binary64 → Binary64) → ℤ → Prop
  | .sin => AsinDSpec64
  | .cos => AcosDSpec64
  | .tan => AtanDSpec64

/-- A binary64 MathriIR function together with its promise. -/
structure CertifiedArcDeg64 where
  which : ArcFn
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ArcDegSpec64 which fn.run p

end Mathri.Special.ArcDeg
