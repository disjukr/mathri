/-
The `jnf` and `ynf` families (`Mathri.Promise`), of the accuracies `_pNk`: the integer is C's `int` and comes first.
-/
module

public import Mathri.Special.BesselN.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselN

open FloatLib.Floats

/-- The promise of `mathri_jnf_<acc>k`. -/
def jnfPromise (f : IR.Fn2N) : Acc → Prop
  | .cr => False
  | .p n => JnSpec32 f.run n

theorem jnfPromise_weaken {f : IR.Fn2N} : ∀ {a b : Acc}, jnfPromise f a → a.le b → jnfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x n hx h0 => (h.1 x n hx h0).mono (abs_nonneg _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def jnf : Family IR.Fn2N where
  name := "jnf"
  progs := .f32n
  intFirst := true
  promise := jnfPromise
  weaken := jnfPromise_weaken
  doc := "for every int n and every finite binary32 x != 0, mathri_jnf_pNk(n, x) is within 2^N (1 + K) ulp of Jn(x), the
   Bessel function of the first kind of the order n, with K = |x Jn'(x) / Jn(x)| the condition number in x;
   J(-n)(x) = (-1)^n Jn(x). +-0 give 1 for n = 0; +-0 for n != 0, and +-inf, give a zero, -0 for an odd n where
   just one of n and x has a minus sign; NaN gives NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros of every order"

def ofJnf (c : CertifiedJnf) : Impl jnf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_ynf_<acc>k`. -/
def ynfPromise (f : IR.Fn2N) : Acc → Prop
  | .cr => False
  | .p n => YnSpec32 f.run n

theorem ynfPromise_weaken {f : IR.Fn2N} : ∀ {a b : Acc}, ynfPromise f a → a.le b → ynfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x n hx h0 => (h.1 x n hx h0).mono (abs_nonneg _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ynf : Family IR.Fn2N where
  name := "ynf"
  progs := .f32n
  intFirst := true
  promise := ynfPromise
  weaken := ynfPromise_weaken
  doc := "for every int n and every finite binary32 x > 0, mathri_ynf_pNk(n, x) is within 2^N (1 + K) ulp of Yn(x), the
   Bessel function of the second kind of the order n, with K = |x Yn'(x) / Yn(x)| the condition number in x, or
   an infinity only where that reaches beyond the largest finite value; Y(-n)(x) = (-1)^n Yn(x).
   +-0 give -inf, or +inf for a negative odd n; +inf gives +0; x < 0 (where Yn is not real) and NaN give NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros of every order"

def ofYnf (c : CertifiedYnf) : Impl ynf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselN
