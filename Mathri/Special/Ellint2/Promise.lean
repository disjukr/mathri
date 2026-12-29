/-
The `ellint_2f` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Ellint2.Spec
import Mathri.Special.Ellint1.Promise
public import Mathri.Hypot.Promise

@[expose] public section

namespace Mathri.Special.Ellint2

open FloatLib.Floats

/-- The promise of `mathri_ellint_2f_<acc>`. -/
def ellint2fPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem ellint2fPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, ellint2fPromise f a → a.le b → ellint2fPromise f b
  | .p _, .p _, h, hmn => ⟨fun k x hk hx hd => Ellint1.close32_mono (h.1 k x hk hx hd) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ellint2f : Family IR.Fn2 where
  name := "ellint_2f"
  progs := .f32x2
  promise := ellint2fPromise
  weaken := ellint2fPromise_weaken
  doc := "for binary32 k with |k| <= 1 and finite binary32 phi, mathri_ellint_2f_pN(k, phi) is within 2^N ulp of
   the integral of sqrt(1 - k^2 sin(t)^2) from 0 to phi, or +-inf where it is that near to the overflow
   threshold; phi = +-0 and +-inf give phi, |k| > 1 and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofEllint2f (c : Certified32) : Impl ellint2f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ellint2
