/-
The `shi` family in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.Shi.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Shi.F64

/-- The promise of `mathri_shi_<acc>`. -/
def shiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem shiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, shiPromise f a → a.le b → shiPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def shi : Family IR.Fn1D where
  name := "shi"
  progs := .f64
  promise := shiPromise
  weaken := shiPromise_weaken
  doc := "for every finite binary64 x, mathri_shi_pN(x) is within 2^N ulp of shi(x) = Shi(x) = integral of sinh(t)/t
   from 0 to x, +-inf only where that reaches beyond the largest finite value (|x| > 717.04...); +-0 give +-0,
   +-inf give +-inf, NaN gives NaN."
  noCR := some "no search of the hard cases of shi was made"

def of64 (c : Certified64) : Impl shi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Shi.F64
