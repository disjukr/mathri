/-
The binary64 `lambertw0` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Lambertw0.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Lambertw0

/-- The promise of `mathri_lambertw0_<acc>`. -/
def lambertw0Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Lambertw0Spec64 f.run n

theorem lambertw0Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, lambertw0Promise f a → a.le b → lambertw0Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F64.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def lambertw0 : Family IR.Fn1D where
  name := "lambertw0"
  progs := .f64
  promise := lambertw0Promise
  weaken := lambertw0Promise_weaken
  noCR := some "no search of the hardest cases of lambertw0 has been run"
  doc := "for every finite binary64 x >= -1/e, mathri_lambertw0_pN(x) is finite and within 2^N ulp of
   W0(x), the y >= -1 with y e^y = x; +-0 give +-0, +inf gives +inf, x < -1/e, -inf and NaN
   give NaN."

def ofLambertw0 (c : CertifiedLambertw0) : Impl lambertw0 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Lambertw0
