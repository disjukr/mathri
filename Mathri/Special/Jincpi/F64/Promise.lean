/-
The binary64 `jincpi` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Jincpi.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Jincpi.F64

/-- The promise of `mathri_jincpi_<acc>`. -/
def jincpiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem jincpiPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, jincpiPromise f a → a.le b → jincpiPromise f b
  | .p _, .p _, h, hmn => Spec64.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def jincpi : Family IR.Fn1D where
  name := "jincpi"
  progs := .f64
  promise := jincpiPromise
  weaken := jincpiPromise_weaken
  doc := "for every finite binary64 x, mathri_jincpi_pN(x) is within 2^N ulp of 2 J1(pi x)/(pi x), J1 the Bessel
   function of the first kind; +-0 give 1 and +-inf give +0, NaN gives NaN."
  noCR := some "no search of the hard cases of jincpi was made"

def ofJincpi (c : CertifiedJincpi) : Impl jincpi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Jincpi.F64
