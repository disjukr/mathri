/-
The `jvf` and `yvf` families (`Mathri.Promise`), of the accuracies `_pNk`.
-/
module

public import Mathri.Special.BesselJV.Spec
public import Mathri.Special.BesselV.Promise

@[expose] public section

namespace Mathri.Special.BesselJV

open FloatLib.Floats Mathri.Special.BesselV

/-- The promise of `mathri_jvf_<acc>k`. -/
def jvfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => JvSpec32 f.run n

theorem jvfPromise_weaken {f : IR.Fn2} : ∀ {a b : Acc}, jvfPromise f a → a.le b → jvfPromise f b
  | .p _, .p _, h, hmn => ⟨fun v x hv hx hd => (h.1 v x hv hx hd).mono (sens_nonneg _ _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def jvf : Family IR.Fn2 where
  name := "jvf"
  progs := .f32x2
  promise := jvfPromise
  weaken := jvfPromise_weaken
  doc := "for all binary32 v with |v| <= 2^24 and finite x, x > 0 or x < 0 and v an integer, mathri_jvf_pNk(v, x) is within
   2^N (1 + K) ulp of Jv(x), the Bessel function of the first kind of the real order v, with K = (|v dJ/dv| + |x dJ/dx|) / |J|
   the condition number, or an infinity only where that reaches beyond the largest finite value; the order comes first.
   |v| > 2^24 is out of the domain and gives NaN.
   x = +-0 gives 1 for v = 0, +-0 for an odd v > 0, -+0 for an odd v < 0, +0 for any other v > 0 or integer v, and for the
   other v < 0 an infinity with the sign of Gamma(v + 1); an infinite x gives +0 or -0; x < 0 with v not an integer and NaN
   give NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros"

def ofJvf (c : CertifiedJvf) : Impl jvf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_yvf_<acc>k`. -/
def yvfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => YvSpec32 f.run n

theorem yvfPromise_weaken {f : IR.Fn2} : ∀ {a b : Acc}, yvfPromise f a → a.le b → yvfPromise f b
  | .p _, .p _, h, hmn => ⟨fun v x hv hx hd => (h.1 v x hv hx hd).mono (sens_nonneg _ _ _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def yvf : Family IR.Fn2 where
  name := "yvf"
  progs := .f32x2
  promise := yvfPromise
  weaken := yvfPromise_weaken
  doc := "for all binary32 v with |v| <= 2^24 and finite x > 0, mathri_yvf_pNk(v, x) is within 2^N (1 + K) ulp of Yv(x), the
   Bessel function of the second kind of the real order v, with K = (|v dY/dv| + |x dY/dx|) / |Y| the condition number, or an
   infinity only where that reaches beyond the largest finite value; the order comes first.
   |v| > 2^24 is out of the domain and gives NaN.
   x = +-0 gives -inf for v >= 0, and for v < 0 a zero if v is half an odd integer, otherwise -inf or +inf as cos(pi v) is
   positive or negative; x = +inf gives +0; x < 0 and NaN give NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros"

def ofYvf (c : CertifiedYvf) : Impl yvf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselJV
