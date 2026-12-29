/-
The binary64 `invgd` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Invgd.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Invgd.F64

/-- The promise of `mathri_invgd_<acc>`. No program is correctly rounded. -/
def promise64 (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem promise64_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, promise64 f a → a.le b → promise64 f b
  | .p _, .p _, h, hmn => ⟨fun x hx hd => F64.close_mono (h.1 x hx hd) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def invgd : Family IR.Fn1D where
  name := "invgd"
  progs := .f64
  promise := promise64
  weaken := promise64_weaken
  doc := "for every finite binary64 x with |x| < pi/2, mathri_invgd_pN(x) is within 2^N ulp of the inverse
   Gudermannian function asinh(tan x); +-0 give +-0, every other input gives NaN."
  noCR := some "no search of its hardest cases exists"

def of64 (c : Certified64) : Impl invgd := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Invgd.F64
