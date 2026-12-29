/-
The `rcbrtf` and `rcbrt` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Rcbrt.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Rcbrt

/-- The promise of `mathri_rcbrtf_<acc>`. -/
def rcbrtfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem rcbrtfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, rcbrtfPromise f a → a.le b → rcbrtfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F32.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def rcbrtf : Family IR.Fn1 where
  name := "rcbrtf"
  progs := .f32
  promise := rcbrtfPromise
  weaken := rcbrtfPromise_weaken
  doc := "for every finite nonzero binary32 x, mathri_rcbrtf_pN(x) is finite and within 2^N ulp of 1/cbrt(x);
   +-0 give +-inf, +-inf give +-0, NaN gives NaN."
  noCR := some "no correctly rounded program has been written"

def ofRcbrtf (c : Certified32) : Impl rcbrtf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_rcbrt_<acc>`. -/
def rcbrtPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem rcbrtPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, rcbrtPromise f a → a.le b → rcbrtPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F64.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def rcbrt : Family IR.Fn1D where
  name := "rcbrt"
  progs := .f64
  promise := rcbrtPromise
  weaken := rcbrtPromise_weaken
  doc := "for every finite nonzero binary64 x, mathri_rcbrt_pN(x) is finite and within 2^N ulp of 1/cbrt(x);
   +-0 give +-inf, +-inf give +-0, NaN gives NaN."
  noCR := some "no correctly rounded program has been written"

def ofRcbrt (c : Certified64) : Impl rcbrt := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Rcbrt
