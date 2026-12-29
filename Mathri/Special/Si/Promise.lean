/-
The `sif` and `si` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Si.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Si

open FloatLib.Floats

/-- The promise of `mathri_sif_<acc>`. -/
def sifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem sifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sifPromise f a → a.le b → sifPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sif : Family IR.Fn1 where
  name := "sif"
  progs := .f32
  promise := sifPromise
  weaken := sifPromise_weaken
  doc := "for every finite binary32 x, mathri_sif_pN(x) is within 2^N ulp of si(x) = Si(x) = integral of sin(t)/t
   from 0 to x; +-0 give +-0, +-inf give +-pi/2 rounded to nearest, NaN gives NaN."
  noCR := some "no search of the hard cases of sif was made"

def ofSif (c : Certified32) : Impl sif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_si_<acc>`. -/
def siPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem siPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, siPromise f a → a.le b → siPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def si : Family IR.Fn1D where
  name := "si"
  progs := .f64
  promise := siPromise
  weaken := siPromise_weaken
  doc := "for every finite binary64 x, mathri_si_pN(x) is within 2^N ulp of si(x) = Si(x) = integral of sin(t)/t
   from 0 to x; +-0 give +-0, +-inf give +-pi/2 rounded to nearest, NaN gives NaN."
  noCR := some "no search of the hard cases of si was made"

def ofSi (c : Certified64) : Impl si := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Si
