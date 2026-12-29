/-
The `log1pmx` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Log1pmx.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Log1pmx

/-- The promise of `mathri_log1pmx_<acc>`. -/
def log1pmxPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem log1pmxPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, log1pmxPromise f a → a.le b → log1pmxPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F64.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def log1pmx : Family IR.Fn1D where
  name := "log1pmx"
  progs := .f64
  promise := log1pmxPromise
  weaken := log1pmxPromise_weaken
  doc := "for every finite binary64 x > -1, mathri_log1pmx_pN(x) is finite and within 2^N ulp of log(1 + x) - x;
   +-0 give +0, -1 and +inf give -inf, x < -1, -inf and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofLog1pmx (c : Certified64) : Impl log1pmx := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Log1pmx
