/-
The promises of `powm1`: `x^y - 1`, on the domain of `pow` (finite `x > 0`, or finite `x < 0` and an integer
`y`), with the overflow of `pow`. Every other input gives what C's `pow` gives there (Annex F, F.10.4.5:
`Mathri.Pow.PowEnds`) less 1, a NaN for a NaN.
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Special.Powm1

open FloatLib.Floats Mathri.Pow

/-- `x^y - 1`. -/
noncomputable def powm1R (x y : ℝ) : ℝ := powR x y - 1

/-- `+1` of each format. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- Off the domain, a `pow` of Annex F less 1. -/
def Powm1Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  ∃ g : Binary32 → Binary32 → Binary32, PowEnds32 g ∧ ∀ x y, ¬ PowDom32 x y → f x y = g x y - one32

/-- `powm1f` within `2^p` ulp. -/
def Powm1Spec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y, PowDom32 x y → Close32 (f x y) (powm1R (F32.val x) (F32.val y)) p) ∧ Powm1Ends32 f

structure CertifiedPowm1f where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Powm1Spec32 fn.run p

/-- Off the domain, a `pow` of Annex F less 1. -/
def Powm1Ends64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  ∃ g : Binary64 → Binary64 → Binary64, PowEnds64 g ∧ ∀ x y, ¬ PowDom64 x y → f x y = g x y - one64

/-- `powm1` within `2^p` ulp. -/
def Powm1Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y, PowDom64 x y → F64.Close64 (f x y) (powm1R (F64.val x) (F64.val y)) p) ∧ Powm1Ends64 f

structure CertifiedPowm1 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Powm1Spec64 fn.run p

end Mathri.Special.Powm1
