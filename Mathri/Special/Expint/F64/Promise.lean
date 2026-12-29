/-
The `expint` family in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.Expint.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Expint.F64

/-- The promise of `mathri_expint_<acc>`. -/
def expintPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem expintPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, expintPromise f a → a.le b → expintPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def expint : Family IR.Fn1D where
  name := "expint"
  progs := .f64
  promise := expintPromise
  weaken := expintPromise_weaken
  doc := "for every finite binary64 x != 0, mathri_expint_pN(x) is within 2^N ulp of expint(x) = Ei(x) = principal
   value of the integral of exp(t)/t from -inf to x, +inf only where that reaches beyond the largest finite
   value (x > 716.35...); +-0 give -inf, -inf gives -0, +inf gives +inf, NaN gives NaN."
  noCR := some "no search of the hard cases of expint was made"

def of64 (c : Certified64) : Impl expint := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Expint.F64
