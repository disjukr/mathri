/-
The promise of `jincpi` in binary32.

`jincpi x` is `2·J_1(πx)/(πx)`, with `1` at `0`: the Fourier transform of a uniform disc (the Airy pattern is its square). It is
even and at most 1 in magnitude. `±0` give `1`, `±∞` give the limit `+0`, NaN gives NaN.
-/
module

public import Mathri.Special.BesselJ.Real
public import Mathri.F32.Special
public import Mathri.F32.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Jincpi

open FloatLib.Floats

/-- `2·J_1(πv)/(πv)`, `1` at `0`. -/
noncomputable def jincpiR (v : ℝ) : ℝ := if v = 0 then 1 else 2 * BesselJ.jR 1 (Real.pi * v) / (Real.pi * v)

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `jincpi` on `±0`, `±∞` and NaN. -/
def JincpiEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = one32) ∧
  f F32.inf32 = F32.zero32 ∧
  f F32.ninf32 = F32.zero32 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `jincpi x` on every finite input, and the ends. -/
def JincpiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - jincpiR (F32.val x)| ≤ 2 ^ p * F32.ulp (jincpiR (F32.val x))) ∧ JincpiEnds32 f

theorem JincpiSpec32.mono {f : Binary32 → Binary32} {m n : ℤ} (h : JincpiSpec32 f m) (hmn : m ≤ n) : JincpiSpec32 f n :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
    (le_trans (by positivity) (F32.ulp_ge _)))⟩, h.2⟩

/-- A binary32 MathriIR function together with its `JincpiSpec32`. -/
structure CertifiedJincpi32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : JincpiSpec32 fn.run p

end Mathri.Special.Jincpi
