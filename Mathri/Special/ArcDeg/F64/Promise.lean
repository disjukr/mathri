/-
The `asind`, `acosd` and `atand` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.ArcDeg.F64.Spec
public import Mathri.Special.ArcDeg.Promise

@[expose] public section

namespace Mathri.Special.ArcDeg

open FloatLib.Floats

/-- The promise at an accuracy: none for correct rounding, which these families do not have. -/
def ArcDegAt64 (w : ArcFn) (f : Binary64 → Binary64) : Acc → Prop
  | .cr => False
  | .p n => ArcDegSpec64 w f n

theorem arcDeg64_weaken {w : ArcFn} {f : Binary64 → Binary64} {a b : Acc} (h : ArcDegAt64 w f a)
    (hab : a.le b) : ArcDegAt64 w f b :=
  match a, b, hab with
  | .cr, _, _ => h.elim
  | .p _, .cr, hn => hn.elim
  | .p _, .p _, hmn => by
    cases w
    · exact ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
    · exact ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
    · exact ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩

/-- The binary64 family of `w`: `asind`, `acosd` or `atand`. -/
def arcDeg64 (w : ArcFn) : Family IR.Fn1D where
  name := arcName w ++ "d"
  progs := .f64
  promise f a := ArcDegAt64 w f.run a
  weaken h hab := arcDeg64_weaken h hab
  doc :=
    let f := arcName w ++ "d"
    let d := if w = .tan then "every finite binary64 x" else "every binary64 x in [-1, 1]"
    s!"for {d}, mathri_{f}_pN(x) is finite and within 2^N ulp of
   {arcName w}(x) in degrees, {arcName w}(x) 180 / pi; {arcSpecial w}; NaN gives NaN."
  noCR := some "no search of the hardest cases has been made"

def ofArcDeg64 (c : CertifiedArcDeg64) : Impl (arcDeg64 c.which) :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.ArcDeg
