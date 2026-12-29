/-
The `fresnel_s` and `fresnel_c` families in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.Fresnel.Spec64
public import Mathri.Promise
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Fresnel

/-- The promise of `mathri_fresnel_{s,c}_<acc>`: none for correct rounding, which the families do not have. -/
def fresnelPromise64 (c : Bool) (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => FresnelSpec64 c f.run n

theorem fresnelPromise64_weaken {c : Bool} {f : IR.Fn1D} : ∀ {a b : Acc}, fresnelPromise64 c f a → a.le b → fresnelPromise64 c f b
  | .p _, .p _, h, hmn => ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        ((mul_nonneg (by positivity) (abs_nonneg _)).trans (F64.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

/-- The binary64 family of `S` (`false`) or `C` (`true`). -/
def fresnel64 (c : Bool) : Family IR.Fn1D where
  name := if c then "fresnel_c" else "fresnel_s"
  progs := .f64
  promise := fresnelPromise64 c
  weaken := fresnelPromise64_weaken
  doc := if c then
    "C(x) = integral of cos(pi*t^2/2) from 0 to x, a Fresnel integral: for every finite binary64 x,
   mathri_fresnel_c_pN(x) is within 2^N ulp of C(x); +-0 give +-0, +-inf give +-1/2, NaN gives NaN."
  else
    "S(x) = integral of sin(pi*t^2/2) from 0 to x, a Fresnel integral: for every finite binary64 x,
   mathri_fresnel_s_pN(x) is within 2^N ulp of S(x); +-0 give +-0, +-inf give +-1/2, NaN gives NaN."
  noCR := some "no search of the hardest cases of the Fresnel integrals to round exists"

def ofFresnel64 (c : Bool) (f : CertifiedFresnel64 c) : Impl (fresnel64 c) := ⟨f.fn, .p f.p, f.theorem_, none, f.sound, none⟩

end Mathri.Special.Fresnel
