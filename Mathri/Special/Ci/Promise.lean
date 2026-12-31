/-
The `cif` and `ci` families (`Mathri.Promise`), of the accuracies `_pNa`.
-/
module

public import Mathri.Special.Ci.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Ci

open FloatLib.Floats

/-- The promise of `mathri_cif_<acc>a`. -/
def cifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem cifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, cifPromise f a → a.le b → cifPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => ⟨(h.1 x hx h0).1, (h.1 x hx h0).2.mono hmn⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cif : Family IR.Fn1 where
  name := "cif"
  progs := .f32
  promise := cifPromise
  weaken := cifPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_cif_pNa(x) is within 2^N ulp of ci(x) = Ci(x) = gamma + log(x) +
   integral of (cos(t) - 1)/t from 0 to x; for 8 <= x < 2^120, within 2^N times the larger of an ulp of Ci(x) and
   2^-24/x, which counts only close to the zeros of Ci; +-0 give -inf, +inf gives +0, x < 0 (where Ci is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of cif was made"

def ofCif (c : Certified32) : Impl cif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_ci_<acc>a`. -/
def ciPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem ciPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, ciPromise f a → a.le b → ciPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => ⟨(h.1 x hx h0).1, (h.1 x hx h0).2.mono hmn⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ci : Family IR.Fn1D where
  name := "ci"
  progs := .f64
  promise := ciPromise
  weaken := ciPromise_weaken
  doc := "for every finite binary64 x > 0, mathri_ci_pNa(x) is within 2^N ulp of ci(x) = Ci(x) = gamma + log(x) +
   integral of (cos(t) - 1)/t from 0 to x; for 8 <= x < 2^120, within 2^N times the larger of an ulp of Ci(x) and
   2^-53/x, which counts only close to the zeros of Ci; +-0 give -inf, +inf gives +0, x < 0 (where Ci is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of ci was made"

def ofCi (c : Certified64) : Impl ci := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ci
