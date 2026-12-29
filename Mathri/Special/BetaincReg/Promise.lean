/-
The `betainc_regf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.BetaincReg.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- The promise of `mathri_betainc_regf_<acc>`. -/
def promise32 (f : IR.Fn3) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn3} : ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .p _, .p _, h, hmn => ⟨fun a b x ha hb hx h1 => ⟨(h.1 a b x ha hb hx h1).1, (h.1 a b x ha hb hx h1).2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        (le_trans (by positivity) (F32.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def betainc_regf : Family IR.Fn3 where
  name := "betainc_regf"
  progs := .f32x3
  promise := promise32
  weaken := promise32_weaken
  doc := "for finite positive binary32 a and b and 0 < x < 1, mathri_betainc_regf_pN(a, b, x) is within 2^N ulp of the
   regularized incomplete beta function I_x(a, b) = (integral of t^(a-1) (1-t)^(b-1) from 0 to x)/B(a, b). It is +0 for
   x = 0 and 1 for x = 1; for 0 < x < 1 it is 1 where a = 0 or b = +inf and +0 where b = 0 or a = +inf; a and b both
   zero or both +inf, a negative argument, x > 1 and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def of32 (c : Certified32) : Impl betainc_regf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BetaincReg
