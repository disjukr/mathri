/-
The `jn` and `yn` families (`Mathri.Promise`), of the accuracies `_pNk`: the integer is C's `int` and comes first.
-/
module

public import Mathri.Special.BesselN.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselN.F64

open FloatLib.Floats

/-- The promise of `mathri_jn_<acc>k`. -/
def jnPromise (f : IR.Fn2ND) : Acc → Prop
  | .cr => False
  | .p n => JnSpec64 f.run n

theorem jnPromise_weaken {f : IR.Fn2ND} : ∀ {a b : Acc}, jnPromise f a → a.le b → jnPromise f b
  | .p _, .p _, h, hmn => ⟨fun x n hx h0 => (h.1 x n hx h0).mono (abs_nonneg _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def jn : Family IR.Fn2ND where
  name := "jn"
  progs := .f64n
  intFirst := true
  promise := jnPromise
  weaken := jnPromise_weaken
  doc := "for every int n and every finite binary64 x != 0, mathri_jn_pNk(n, x) is within 2^N (1 + K) ulp of Jn(x), the
   Bessel function of the first kind of the order n, with K = |x Jn'(x) / Jn(x)| the condition number in x;
   J(-n)(x) = (-1)^n Jn(x). +-0 give 1 for n = 0; +-0 for n != 0, and +-inf, give a zero, -0 for an odd n where
   just one of n and x has a minus sign; NaN gives NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros of every order"

def ofJn (c : CertifiedJn) : Impl jn := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_yn_<acc>k`. -/
def ynPromise (f : IR.Fn2ND) : Acc → Prop
  | .cr => False
  | .p n => YnSpec64 f.run n

theorem ynPromise_weaken {f : IR.Fn2ND} : ∀ {a b : Acc}, ynPromise f a → a.le b → ynPromise f b
  | .p _, .p _, h, hmn => ⟨fun x n hx h0 => (h.1 x n hx h0).mono (abs_nonneg _) le_rfl hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def yn : Family IR.Fn2ND where
  name := "yn"
  progs := .f64n
  intFirst := true
  promise := ynPromise
  weaken := ynPromise_weaken
  doc := "for every int n and every finite binary64 x > 0, mathri_yn_pNk(n, x) is within 2^N (1 + K) ulp of Yn(x), the
   Bessel function of the second kind of the order n, with K = |x Yn'(x) / Yn(x)| the condition number in x, or
   an infinity only where that reaches beyond the largest finite value; Y(-n)(x) = (-1)^n Yn(x).
   +-0 give -inf, or +inf for a negative odd n; +inf gives +0; x < 0 (where Yn is not real) and NaN give NaN."
  noCR := some "no bound is known of how near the arguments come to the zeros of every order"

def ofYn (c : CertifiedYn) : Impl yn := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselN.F64
