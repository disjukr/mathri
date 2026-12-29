/-
The `sinmxf` and `sinmx` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Sinmx.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Sinmx

/-- The promise of `mathri_sinmxf_<acc>`. -/
def sinmxfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem sinmxfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sinmxfPromise f a → a.le b → sinmxfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sinmxf : Family IR.Fn1 where
  name := "sinmxf"
  progs := .f32
  promise := sinmxfPromise
  weaken := sinmxfPromise_weaken
  doc := "for every finite binary32 x, mathri_sinmxf_pN(x) is finite and within 2^N ulp of sin(x) - x;
   +-0 give -+0, +-inf give -+inf, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def ofSinmxf (c : Certified32) : Impl sinmxf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_sinmx_<acc>`. -/
def sinmxPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem sinmxPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sinmxPromise f a → a.le b → sinmxPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sinmx : Family IR.Fn1D where
  name := "sinmx"
  progs := .f64
  promise := sinmxPromise
  weaken := sinmxPromise_weaken
  doc := "for every finite binary64 x, mathri_sinmx_pN(x) is finite and within 2^N ulp of sin(x) - x;
   +-0 give -+0, +-inf give -+inf, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def ofSinmx (c : Certified64) : Impl sinmx := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Sinmx
