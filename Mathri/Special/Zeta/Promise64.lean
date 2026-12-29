/-
The `zeta` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Zeta.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Zeta

open Mathri.Pow FloatLib.Floats

/-- The promise of `mathri_zeta_<acc>`: no program is correctly rounded. -/
def zetaPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => ZetaSpec64 f.run n

theorem zetaPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, zetaPromise f a → a.le b → zetaPromise f b
  | .p _, .p _, h, hmn => ⟨fun s q hs hq h1 h2 => (h.1 s q hs hq h1 h2).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def zeta : Family IR.Fn2D where
  name := "zeta"
  progs := .f64x2
  promise := zetaPromise
  weaken := zetaPromise_weaken
  noCR := some "a function of two arguments has no searched hardest cases to round"
  doc := "for every pair of finite binary64 s > 1, q > 0, mathri_zeta_pN(s, q) is within 2^N ulp of the
   Hurwitz zeta function zeta(s, q), the sum of (n + q)^-s over n >= 0, or +inf where a value within
   2^N ulp of it exceeds the largest finite one. s = 1, the pole, gives +inf and s < 1 gives NaN. For
   s > 1, q = 0 and the negative integers q give +inf; any other negative q is outside the domain and
   gives NaN, also at the integers s, where the sum exists. +inf in either argument gives the limit,
   and a NaN gives NaN."

def ofZeta (c : CertifiedZeta) : Impl zeta := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Zeta
