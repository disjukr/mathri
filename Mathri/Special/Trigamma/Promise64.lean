/-
The binary64 `trigamma` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Trigamma.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Trigamma

/-- The promise of `mathri_trigamma_<acc>`. -/
def trigammaPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => TrigammaSpec64 f.run n

theorem trigammaPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, trigammaPromise f a → a.le b → trigammaPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def trigamma : Family IR.Fn1D where
  name := "trigamma"
  progs := .f64
  promise := trigammaPromise
  weaken := trigammaPromise_weaken
  noCR := some "no search of the hardest cases of trigamma has been run"
  doc := "for every finite binary64 x > 0, mathri_trigamma_pN(x) is within 2^N ulp of trigamma(x),
   the sum of 1/(x + n)^2 over n >= 0, up to the largest finite binary64 and +inf or that value past
   it (x <= 2^-512); +-0 give +inf, +inf gives +0. Negative x are not supported: x < 0, -inf and NaN
   give NaN."

def ofTrigamma (c : CertifiedTrigamma) : Impl trigamma := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Trigamma
