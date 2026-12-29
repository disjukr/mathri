/-
The `cotpif` and `cotpi` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Cotpi.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Cotpi

/-- The promise of `mathri_cotpif_<acc>`. -/
def cotpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem cotpifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, cotpifPromise f a → a.le b → cotpifPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hn => (h.1 x hx hn).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cotpif : Family IR.Fn1 where
  name := "cotpif"
  progs := .f32
  promise := cotpifPromise
  weaken := cotpifPromise_weaken
  doc := "for every finite binary32 x with 2x not an integer, mathri_cotpif_pN(x) is within 2^N ulp of
   cot(pi*x), or the infinity of its sign where a value that close is beyond the largest finite one.
   The signs elsewhere are those of 1/tanpi(x): +inf at even and -inf at odd integers x >= +0, the
   opposite at -x (so +-0 give +-inf); +0 at n + 1/2 for even and -0 for odd n; +-inf and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofCotpif (c : Certified32) : Impl cotpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_cotpi_<acc>`. -/
def cotpiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem cotpiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, cotpiPromise f a → a.le b → cotpiPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hn => (h.1 x hx hn).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cotpi : Family IR.Fn1D where
  name := "cotpi"
  progs := .f64
  promise := cotpiPromise
  weaken := cotpiPromise_weaken
  doc := "for every finite binary64 x with 2x not an integer, mathri_cotpi_pN(x) is within 2^N ulp of
   cot(pi*x), or the infinity of its sign where a value that close is beyond the largest finite one.
   The signs elsewhere are those of 1/tanpi(x): +inf at even and -inf at odd integers x >= +0, the
   opposite at -x (so +-0 give +-inf); +0 at n + 1/2 for even and -0 for odd n; +-inf and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofCotpi (c : Certified64) : Impl cotpi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Cotpi
