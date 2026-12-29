/-
The promise of `jincpi` in binary64: `2·J_1(πx)/(πx)` (`Mathri.Special.Jincpi.jincpiR`) within `2^p` ulp. `±0` give `1`, `±∞` give
the limit `+0`, NaN gives NaN.
-/
module

public import Mathri.Special.Jincpi.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.F64 FloatLib.Floats

/-- `jincpi` on `±0`, `±∞` and NaN. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000) ∧
  f inf64 = zero64 ∧ f ninf64 = zero64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `jincpi x` on every finite input, and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → Fin64 (f x) ∧ |val (f x) - jincpiR (val x)| ≤ 2 ^ p * ulp (jincpiR (val x))) ∧ Ends64 f

theorem Spec64.mono {f : Binary64 → Binary64} {m n : ℤ} (h : Spec64 f m) (hmn : m ≤ n) : Spec64 f n :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
    (le_trans (by positivity) (ulp_ge _)))⟩, h.2⟩

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure CertifiedJincpi where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Jincpi.F64
