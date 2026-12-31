/-
The `betainc_reg_invf` and `betaincc_reg_invf` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BetaincInv.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Floats

/-- The promise of `mathri_betainc_reg_invf_<acc>` and `mathri_betaincc_reg_invf_<acc>`. -/
def promise32 (c : Bool) (f : IR.Fn3) : Acc → Prop
  | .cr => False
  | .p n => Spec32 c f.run n

theorem promise32_weaken {c : Bool} {f : IR.Fn3} :
    ∀ {a b : Acc}, promise32 c f a → a.le b → promise32 c f b
  | .p _, .p _, h, hmn => ⟨fun a b q ha hb hq h1 => by
      obtain ⟨x, x0, x1, hu, hf, he⟩ := h.1 a b q ha hb hq h1
      exact ⟨x, x0, x1, hu, hf, he.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        (le_trans (by positivity) (F32.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def betainc_reg_invf : Family IR.Fn3 where
  name := "betainc_reg_invf"
  progs := .f32x3
  promise := promise32 false
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and b and 0 < p < 1, mathri_betainc_reg_invf_pN(a, b, p) is within 2^N ulp of the
   x with I_x(a, b) = p, I the regularized incomplete beta function (mathri_betainc_regf). It is +0 for p = 0 and 1 for
   p = 1; an a or b that is not finite and positive, a p outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def betaincc_reg_invf : Family IR.Fn3 where
  name := "betaincc_reg_invf"
  progs := .f32x3
  promise := promise32 true
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and b and 0 < q < 1, mathri_betaincc_reg_invf_pN(a, b, q) is within 2^N ulp of the
   x with 1 - I_x(a, b) = q, I the regularized incomplete beta function (mathri_betainc_regf). It is 1 for q = 0 and +0
   for q = 1; an a or b that is not finite and positive, a q outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def of32 (c : Certified32 false) : Impl betainc_reg_invf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofc32 (c : Certified32 true) : Impl betaincc_reg_invf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BetaincInv
