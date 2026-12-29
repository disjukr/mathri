/-
The `comp_ellint_3f` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.CompEllint3.Spec
public import Mathri.Special.Ellint1.Promise

@[expose] public section

namespace Mathri.Special.CompEllint3

open FloatLib.Floats

/-- The promise of `mathri_comp_ellint_3f_<acc>`. -/
def compEllint3fPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem compEllint3fPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, compEllint3fPromise f a → a.le b → compEllint3fPromise f b
  | .p _, .p _, h, hmn => ⟨fun k n hk hn h1 hd => Ellint1.close32_mono (h.1 k n hk hn h1 hd) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def compEllint3f : Family IR.Fn2 where
  name := "comp_ellint_3f"
  progs := .f32x2
  promise := compEllint3fPromise
  weaken := compEllint3fPromise_weaken
  doc := "for binary32 k with |k| < 1 and finite binary32 n other than 1, mathri_comp_ellint_3f_pN(k, n) is within 2^N ulp of
   the integral of 1/((1 - n sin(t)^2) sqrt(1 - k^2 sin(t)^2)) from 0 to pi/2, for n > 1 its principal value;
   n = 1 gives +inf, |k| = 1 gives +inf for n < 1 and -inf for n > 1, n = -inf gives +0 and n = +inf gives -0
   for |k| < 1 and NaN for |k| = 1, |k| > 1 and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofCompEllint3f (c : Certified32) : Impl compEllint3f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.CompEllint3
