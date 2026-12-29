/-
The binary64 `logcosh` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Logcosh.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Logcosh.F64

/-- The promise of `mathri_logcosh_<acc>`. No program is correctly rounded. -/
def promise64 (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem promise64_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, promise64 f a → a.le b → promise64 f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def logcosh : Family IR.Fn1D where
  name := "logcosh"
  progs := .f64
  promise := promise64
  weaken := promise64_weaken
  doc := "for every finite binary64 x, mathri_logcosh_pN(x) is finite and within 2^N ulp of log(cosh x);
   +-0 give +0, +-inf give +inf, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def of64 (c : Certified64) : Impl logcosh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Logcosh.F64
