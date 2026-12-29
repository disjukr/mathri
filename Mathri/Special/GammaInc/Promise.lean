/-
The `gamma_pf` and `gamma_qf` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.GammaInc.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Floats

/-- The promise of `mathri_gamma_pf_<acc>` and `mathri_gamma_qf_<acc>`. -/
def promise32 (c : Bool) (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 c f.run n

theorem promise32_weaken {c : Bool} {f : IR.Fn2} :
    ∀ {a b : Acc}, promise32 c f a → a.le b → promise32 c f b
  | .p _, .p _, h, hmn => ⟨fun a x ha hx => ⟨(h.1 a x ha hx).1, (h.1 a x ha hx).2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        (le_trans (by positivity) (F32.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def gamma_pf : Family IR.Fn2 where
  name := "gamma_pf"
  progs := .f32x2
  promise := promise32 false
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and x, mathri_gamma_pf_pN(a, x) is within 2^N ulp of the regularized lower
   incomplete gamma function P(a, x) = (integral of t^(a-1) e^-t from 0 to x)/Gamma(a). It is +0 for x = 0 with a
   positive a and for a = +inf with a finite x, 1 for x = +inf with a finite a and for a = 0 with a positive x; both
   arguments zero, both +inf, a negative argument and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def gamma_qf : Family IR.Fn2 where
  name := "gamma_qf"
  progs := .f32x2
  promise := promise32 true
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and x, mathri_gamma_qf_pN(a, x) is within 2^N ulp of the regularized upper
   incomplete gamma function Q(a, x) = 1 - P(a, x) = (integral of t^(a-1) e^-t from x to infinity)/Gamma(a). It is 1
   for x = 0 with a positive a and for a = +inf with a finite x, +0 for x = +inf with a finite a and for a = 0 with a
   positive x; both arguments zero, both +inf, a negative argument and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofP32 (c : Certified32 false) : Impl gamma_pf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofQ32 (c : Certified32 true) : Impl gamma_qf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.GammaInc
