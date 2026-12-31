/-
The `lbetaf` and `lbeta` families (`Mathri.Promise`), of the accuracies `_pNk`.
-/
module

public import Mathri.Special.Lbeta.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Lbeta

open FloatLib.Floats

/-- The promise of `mathri_lbetaf_<acc>k`. -/
def lbetafPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem lbetafPromise_weaken {f : IR.Fn2} : ∀ {a b : Acc}, lbetafPromise f a → a.le b → lbetafPromise f b
  | .p _, .p _, h, hmn => ⟨fun a b ha hb => (h.1 a b ha hb).mono (sens_nonneg _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def lbetaf : Family IR.Fn2 where
  name := "lbetaf"
  progs := .f32x2
  promise := lbetafPromise
  weaken := lbetafPromise_weaken
  doc := "for finite positive binary32 a and b, mathri_lbetaf_pNk(a, b) is within 2^N (1 + K) ulp of log B(a, b),
   B(a, b) = Gamma(a) Gamma(b)/Gamma(a + b), with K the condition number |a df/da| + |b df/db| over |f|, f = log B, which is
   large only next to the curve where log B = 0, or -inf where a value that near is beyond the largest finite binary32; a zero gives
   +inf with a zero or a finite positive argument, +inf gives -inf with +inf or a finite positive argument, a
   zero with +inf, a negative argument and NaN give NaN."
  noCR := some "log B is 0 on a curve, and no lower bound of it at the binary32 pairs next to that is known"

def ofLbetaf (c : Certified32) : Impl lbetaf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_lbeta_<acc>k`. -/
def lbetaPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem lbetaPromise_weaken {f : IR.Fn2D} : ∀ {a b : Acc}, lbetaPromise f a → a.le b → lbetaPromise f b
  | .p _, .p _, h, hmn => ⟨fun a b ha hb => (h.1 a b ha hb).mono (sens_nonneg _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def lbeta : Family IR.Fn2D where
  name := "lbeta"
  progs := .f64x2
  promise := lbetaPromise
  weaken := lbetaPromise_weaken
  doc := "for finite positive binary64 a and b, mathri_lbeta_pNk(a, b) is within 2^N (1 + K) ulp of log B(a, b),
   B(a, b) = Gamma(a) Gamma(b)/Gamma(a + b), with K the condition number |a df/da| + |b df/db| over |f|, f = log B, which is
   large only next to the curve where log B = 0, or -inf where a value that near is beyond the largest finite binary64; a zero gives
   +inf with a zero or a finite positive argument, +inf gives -inf with +inf or a finite positive argument, a
   zero with +inf, a negative argument and NaN give NaN."
  noCR := some "log B is 0 on a curve, and no lower bound of it at the binary64 pairs next to that is known"

def ofLbeta (c : Certified64) : Impl lbeta := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Lbeta
