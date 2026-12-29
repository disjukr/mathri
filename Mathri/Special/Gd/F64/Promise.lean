/-
The binary64 `gd` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Gd.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Gd.F64

/-- The promise of `mathri_gd_<acc>`. No program is correctly rounded. -/
def promise64 (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem promise64_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, promise64 f a → a.le b → promise64 f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def gd : Family IR.Fn1D where
  name := "gd"
  progs := .f64
  promise := promise64
  weaken := promise64_weaken
  doc := "for every finite binary64 x, mathri_gd_pN(x) is finite and within 2^N ulp of the Gudermannian
   function gd(x) = atan(sinh x); +-0 give +-0, +-inf give +-pi/2 rounded to nearest, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def of64 (c : Certified64) : Impl gd := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Gd.F64
