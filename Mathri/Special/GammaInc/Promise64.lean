/-
The `gamma_p` and `gamma_q` families in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.GammaInc.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.GammaInc

/-- The promise of `mathri_gamma_p_<acc>` and `mathri_gamma_q_<acc>`. -/
def promise64 (c : Bool) (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 c f.run n

theorem promise64_weaken {c : Bool} {f : IR.Fn2D} : ∀ {a b : Acc}, promise64 c f a → a.le b → promise64 c f b
  | .p _, .p _, h, hmn => ⟨fun a x ha hx => (h.1 a x ha hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def gamma_p : Family IR.Fn2D where
  name := "gamma_p"
  progs := .f64x2
  promise := promise64 false
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and x, mathri_gamma_p_pN(a, x) is within 2^N ulp of the regularized lower
   incomplete gamma function P(a, x) = (integral of t^(a-1) e^-t from 0 to x)/Gamma(a). It is +0 for x = 0 with a
   positive a and for a = +inf with a finite x, 1 for x = +inf with a finite a and for a = 0 with a positive x; both
   arguments zero, both +inf, a negative argument and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def gamma_q : Family IR.Fn2D where
  name := "gamma_q"
  progs := .f64x2
  promise := promise64 true
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and x, mathri_gamma_q_pN(a, x) is within 2^N ulp of the regularized upper
   incomplete gamma function Q(a, x) = 1 - P(a, x) = (integral of t^(a-1) e^-t from x to infinity)/Gamma(a). It is 1
   for x = 0 with a positive a and for a = +inf with a finite x, +0 for x = +inf with a finite a and for a = 0 with a
   positive x; both arguments zero, both +inf, a negative argument and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofP64 (c : Certified64 false) : Impl gamma_p := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofQ64 (c : Certified64 true) : Impl gamma_q := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.GammaInc
