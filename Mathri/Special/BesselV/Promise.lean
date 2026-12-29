/-
The `ivf` and `kvf` families (`Mathri.Promise`), of the accuracies `_pNk`.
-/
module

public import Mathri.Special.BesselV.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselV

open FloatLib.Floats

/-- The promise of `mathri_ivf_<acc>k`. -/
def ivfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => IvSpec32 f.run n

theorem sens_nonneg (f : ℝ → ℝ → ℝ) (v x : ℝ) : 0 ≤ sens f v x := (sensX_nonneg f v x).trans (sensX_le f v x)

theorem ivfPromise_weaken {f : IR.Fn2} : ∀ {a b : Acc}, ivfPromise f a → a.le b → ivfPromise f b
  | .p _, .p _, h, hmn => ⟨fun v x hv hx hd => (h.1 v x hv hx hd).mono (sens_nonneg _ _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ivf : Family IR.Fn2 where
  name := "ivf"
  progs := .f32x2
  promise := ivfPromise
  weaken := ivfPromise_weaken
  doc := "for all finite binary32 v and x, x > 0 or x < 0 and v an integer, mathri_ivf_pNk(v, x) is within 2^N (1 + K) ulp of Iv(x),
   the modified Bessel function of the first kind of the real order v, with K = (|v dI/dv| + |x dI/dx|) / |I| the condition
   number, or an infinity only where that reaches beyond the largest finite value; the order comes first.
   x = +-0 gives 1 for v = 0, +-0 for an odd v, +0 for any other v > 0 or integer v, and for the other v < 0 an infinity with
   the sign of Gamma(v + 1); x = +inf gives +inf and x = -inf (-1)^v inf for an integer v; an infinite v gives 0 for a finite
   x; x < 0 with v not an integer, both infinite, and NaN give NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros for v < 0"

def ofIvf (c : CertifiedIvf) : Impl ivf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_kvf_<acc>k`. -/
def kvfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => KvSpec32 f.run n

theorem kvfPromise_weaken {f : IR.Fn2} : ∀ {a b : Acc}, kvfPromise f a → a.le b → kvfPromise f b
  | .p _, .p _, h, hmn => ⟨fun v x hv hx hd => (h.1 v x hv hx hd).mono (sens_nonneg _ _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def kvf : Family IR.Fn2 where
  name := "kvf"
  progs := .f32x2
  promise := kvfPromise
  weaken := kvfPromise_weaken
  doc := "for all finite binary32 v and x > 0, mathri_kvf_pNk(v, x) is within 2^N (1 + K) ulp of Kv(x), the modified Bessel
   function of the second kind of the real order v, with K = (|v dK/dv| + |x dK/dx|) / |K| the condition number, or +inf
   only where that reaches beyond the largest finite value; the order comes first.
   x = +-0 gives +inf, x = +inf +0; an infinite v gives +inf for a finite x >= 0 and NaN for x = +inf; x < 0 and NaN give NaN."
  noCR := some "the hard cases of two real arguments are not known"

def ofKvf (c : CertifiedKvf) : Impl kvf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselV
