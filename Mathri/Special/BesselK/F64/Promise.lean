/-
The binary64 `k0`, `k1`, `k2`, `k0e` and `k1e` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselK.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselK.F64

/-- The promise of `mathri_k0_<acc>`. -/
def k0Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 (kR 0) f.run n

theorem k0Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, k0Promise f a → a.le b → k0Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k0 : Family IR.Fn1D where
  name := "k0"
  progs := .f64
  promise := k0Promise
  weaken := k0Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_k0_pN(x) is within 2^N ulp of K0(x), the modified Bessel
   function of the second kind; +-0 give +inf, +inf gives +0, x < 0 (where K0 is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of k0 was made"

def ofK0 (c : CertifiedK64 0) : Impl k0 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k1_<acc>`. -/
def k1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 (kR 1) f.run n

theorem k1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, k1Promise f a → a.le b → k1Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k1 : Family IR.Fn1D where
  name := "k1"
  progs := .f64
  promise := k1Promise
  weaken := k1Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_k1_pN(x) is within 2^N ulp of K1(x), the modified Bessel
   function of the second kind, +inf only where that reaches beyond the largest finite value;
   +-0 give +inf, +inf gives +0, x < 0 (where K1 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of k1 was made"

def ofK1 (c : CertifiedK64 1) : Impl k1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k2_<acc>`. -/
def k2Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 (kR 2) f.run n

theorem k2Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, k2Promise f a → a.le b → k2Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k2 : Family IR.Fn1D where
  name := "k2"
  progs := .f64
  promise := k2Promise
  weaken := k2Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_k2_pN(x) is within 2^N ulp of K2(x), the modified Bessel
   function of the second kind, +inf only where that reaches beyond the largest finite value;
   +-0 give +inf, +inf gives +0, x < 0 (where K2 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of k2 was made"

def ofK2 (c : CertifiedK64 2) : Impl k2 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k0e_<acc>`. -/
def k0ePromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 (keR 0) f.run n

theorem k0ePromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, k0ePromise f a → a.le b → k0ePromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k0e : Family IR.Fn1D where
  name := "k0e"
  progs := .f64
  promise := k0ePromise
  weaken := k0ePromise_weaken
  doc := "for every finite binary64 x > 0, mathri_k0e_pN(x) is within 2^N ulp of e^x K0(x), with K0 the
   modified Bessel function of the second kind; +-0 give +inf, +inf gives +0, x < 0 (where K0 is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of k0e was made"

def ofK0e (c : CertifiedKe64 0) : Impl k0e := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k1e_<acc>`. -/
def k1ePromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 (keR 1) f.run n

theorem k1ePromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, k1ePromise f a → a.le b → k1ePromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k1e : Family IR.Fn1D where
  name := "k1e"
  progs := .f64
  promise := k1ePromise
  weaken := k1ePromise_weaken
  doc := "for every finite binary64 x > 0, mathri_k1e_pN(x) is within 2^N ulp of e^x K1(x), with K1 the
   modified Bessel function of the second kind, +inf only where that reaches beyond the largest finite
   value; +-0 give +inf, +inf gives +0, x < 0 (where K1 is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of k1e was made"

def ofK1e (c : CertifiedKe64 1) : Impl k1e := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselK.F64
