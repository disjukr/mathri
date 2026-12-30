/-
The `betainc_reg` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.BetaincReg.Spec64
public import Mathri.Promise
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- The promise of `mathri_betainc_reg_<acc>`. -/
def promise64 (f : IR.Fn3D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem promise64_weaken {f : IR.Fn3D} : ∀ {a b : Acc}, promise64 f a → a.le b → promise64 f b
  | .p _, .p _, h, hmn => ⟨fun a b x ha hb hx h1 => ⟨(h.1 a b x ha hb hx h1).1, (h.1 a b x ha hb hx h1).2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        (le_trans (by positivity) (F64.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def betainc_reg : Family IR.Fn3D where
  name := "betainc_reg"
  progs := .f64x3
  promise := promise64
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and b and 0 < x < 1, mathri_betainc_reg_pN(a, b, x) is within 2^N ulp of the
   regularized incomplete beta function I_x(a, b) = (integral of t^(a-1) (1-t)^(b-1) from 0 to x)/B(a, b). It is +0 for
   x = 0 and 1 for x = 1; for 0 < x < 1 it is 1 where a = 0 or b = +inf and +0 where b = 0 or a = +inf; a and b both
   zero or both +inf, a negative argument, x > 1 and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def of64 (c : Certified64) : Impl betainc_reg := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BetaincReg
