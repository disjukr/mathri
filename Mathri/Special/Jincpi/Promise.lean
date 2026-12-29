/-
The `jincpif` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Jincpi.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Jincpi

/-- The promise of `mathri_jincpif_<acc>`. -/
def jincpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => JincpiSpec32 f.run n

theorem jincpifPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, jincpifPromise f a → a.le b → jincpifPromise f b
  | .p _, .p _, h, hmn => JincpiSpec32.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def jincpif : Family IR.Fn1 where
  name := "jincpif"
  progs := .f32
  promise := jincpifPromise
  weaken := jincpifPromise_weaken
  doc := "for every finite binary32 x, mathri_jincpif_pN(x) is within 2^N ulp of 2 J1(pi x)/(pi x), J1 the Bessel
   function of the first kind; +-0 give 1 and +-inf give +0, NaN gives NaN."
  noCR := some "no search of the hard cases of jincpif was made"

def ofJincpif (c : CertifiedJincpi32) : Impl jincpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Jincpi
