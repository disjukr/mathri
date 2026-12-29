/-
The binary64 `lambertwm1` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Lambertwm1.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Lambertwm1

/-- The promise of `mathri_lambertwm1_<acc>`. -/
def lambertwm1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Lambertwm1Spec64 f.run n

theorem lambertwm1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, lambertwm1Promise f a → a.le b → lambertwm1Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F64.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def lambertwm1 : Family IR.Fn1D where
  name := "lambertwm1"
  progs := .f64
  promise := lambertwm1Promise
  weaken := lambertwm1Promise_weaken
  noCR := some "no search of the hardest cases of lambertwm1 has been run"
  doc := "for every binary64 -1/e <= x < 0, subnormal ones included, mathri_lambertwm1_pN(x) is finite and
   within 2^N ulp of W-1(x), the y <= -1 with y e^y = x; -0 gives -inf; +0, x < -1/e, x > 0,
   +-inf and NaN give NaN."

def ofLambertwm1 (c : CertifiedLambertwm1) : Impl lambertwm1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Lambertwm1
