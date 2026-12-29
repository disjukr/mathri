/-
The `beta` family in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.Beta.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Beta

/-- The promise of `mathri_beta_<acc>`. -/
def betaPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => BetaSpec64 f.run n

theorem betaPromise_weaken {f : IR.Fn2D} : ∀ {a b : Acc}, betaPromise f a → a.le b → betaPromise f b
  | .p _, .p _, h, hmn => ⟨fun a b ha hb => (h.1 a b ha hb).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def beta : Family IR.Fn2D where
  name := "beta"
  progs := .f64x2
  promise := betaPromise
  weaken := betaPromise_weaken
  doc := "for finite positive binary64 a and b, mathri_beta_pN(a, b) is within 2^N ulp of B(a, b) =
   Gamma(a) Gamma(b)/Gamma(a + b), or +inf where a value within 2^N ulp of it is beyond the largest finite
   binary64; a zero gives +inf with a zero or a finite positive argument, +inf gives +0 with +inf or a finite
   positive argument, a zero with +inf, a negative argument and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofBeta (c : CertifiedBeta64) : Impl beta := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Beta
