/-
What `rerf` promises, as statements over the reals: `1/erf x`, the reciprocal of the error function. It
is odd, has a pole at `0` and falls to `±1` as `x → ±∞`. Near `0` it is `√π/(2x)`, which leaves the finite
range for the subnormal `x` up to about `0.886·2^-128` (binary64: `0.886·2^-1024`): there the functions
give `±∞` or the largest finite value, as the rounding modes of IEEE 754 do. `±0` give `±∞`, `±∞` give
`±1` and NaN gives NaN.
-/
module

public import Mathri.Tgamma.Spec
public import Mathri.IR.Mode
public import Mathri.IR.ModeIn
public import Mathri.F32.Directed
public import Mathri.F64.Result
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.Special.Rerf

open FloatLib.Floats
open Mathri.Tgamma (Ovf nzero32)

/-- `1/erf x`. -/
noncomputable def rerf (x : ℝ) : ℝ := 1 / FloatLib.Numerics.erf x

theorem rerf_neg (x : ℝ) : rerf (-x) = -rerf x := by
  unfold rerf; rw [FloatLib.Numerics.erf_neg, div_neg]

/-! ## binary32 -/

section
open Mathri.F32

/-- The words of `±1`. -/
abbrev one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000
abbrev mone32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- The special inputs. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f zero32 = inf32 ∧ f nzero32 = ninf32 ∧ f inf32 = one32 ∧ f ninf32 = mone32

/-- Within `2^p` binary32 ulp of `1/erf x` up to the largest finite binary32, an overflow past it, and
the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 →
    (|rerf (val x)| ≤ maxR → Fin32 (f x) ∧ |val (f x) - rerf (val x)| ≤ 2 ^ p * ulp (rerf (val x))) ∧
    (maxR < |rerf (val x)| → Ovf (rerf (val x)) (f x))) ∧ Ends32 f

/-- Correct rounding in the mode `m` at every finite nonzero input (`F32.IsRound`: the overflow
included), and the ends. -/
def Spec32RM (m : Mathri.IR.Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (rerf (val x)) (f x)) ∧ Ends32 f

/-- Correct rounding to nearest-even. -/
abbrev Spec32CR (f : Binary32 → Binary32) : Prop := Spec32RM .nearest f

/-- The interval version: at every finite nonzero input a strict enclosure of `1/erf x`
(`Mathri.F32.EnclX`; `[M, +∞]` or `[-∞, -M]` past the largest finite value `M`), and the ends. -/
def Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → EnclX (f x).1 (f x).2 (rerf (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f zero32 = (inf32, inf32) ∧ f nzero32 = (ninf32, ninf32) ∧
  f inf32 = (one32, one32) ∧ f ninf32 = (mone32, mone32)

/-- A binary32 MathriIR function together with its `Spec32CR`. -/
structure CertifiedCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Spec32CR fn.run

/-- A binary32 MathriIR interval function together with its `Spec32In`. -/
structure CertifiedIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Spec32In fn.run

end

/-! ## binary64 -/

section
open Mathri.F64

/-- The special inputs. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) = ExecFloat.Binary.ofNatBits 0xfff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = ExecFloat.Binary.ofNatBits 0xbff0000000000000

/-- Within `2^p` binary64 ulp of `1/erf x` at every finite nonzero input, or `±∞` where a value within
`2^p` ulp of it lies beyond the largest finite one (`Mathri.F64.Close64`), and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → val x ≠ 0 → Close64 (f x) (rerf (val x)) p) ∧ Ends64 f

/-- Correct rounding to nearest-even (`Mathri.F64.RN64`: the overflow included), and the ends. -/
def Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → val x ≠ 0 → RN64 (f x) (rerf (val x))) ∧ Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end

end Mathri.Special.Rerf
