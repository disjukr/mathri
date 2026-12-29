/-
What the binary64 `fresnel_s` and `fresnel_c` promise: `S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`
(`Mathri.Special.Fresnel.fresnel`) within `2^p` ulp for every finite `x`; `±0` give `±0`, `±∞` give `±1/2` and NaN gives
NaN. As the binary32 ones (`FresnelSpec32`).
-/
module

public import Mathri.Special.Fresnel.Spec
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Fresnel

open FloatLib.Floats

/-- The promise of a binary64 `S` (`false`) or `C` (`true`). -/
def FresnelSpec64 (c : Bool) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.Fin64 (f x) ∧
    |F64.val (f x) - fresnel c (F64.val x)| ≤ 2 ^ p * F64.ulp (fresnel c (F64.val x))) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0x3fe0000000000000 ∧
  f F64.ninf64 = ExecFloat.Binary.ofNatBits 0xbfe0000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- A binary64 MathriIR function together with its promise. -/
structure CertifiedFresnel64 (c : Bool) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : FresnelSpec64 c fn.run p

end Mathri.Special.Fresnel
