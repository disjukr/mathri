/-
The binary64 `i0`, `i1`, `i2`, `i0e` and `i1e` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselIn.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselIn.F64

/-- The promise of `mathri_i0_<acc>`. -/
def i0Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => I0Spec64 f.run n

theorem i0Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, i0Promise f a → a.le b → i0Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i0 : Family IR.Fn1D where
  name := "i0"
  progs := .f64
  promise := i0Promise
  weaken := i0Promise_weaken
  doc := "for every finite binary64 x, mathri_i0_pN(x) is within 2^N ulp of I0(x), the modified Bessel function of
   the first kind, +inf only where that reaches beyond the largest finite value (|x| > 713.98...); +-inf give +inf,
   NaN gives NaN."
  noCR := some "no search of the hard cases of i0 was made"

def ofI0 (c : Certified64 I0Spec64) : Impl i0 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i1_<acc>`. -/
def i1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => I1Spec64 f.run n

theorem i1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, i1Promise f a → a.le b → i1Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i1 : Family IR.Fn1D where
  name := "i1"
  progs := .f64
  promise := i1Promise
  weaken := i1Promise_weaken
  doc := "for every finite binary64 x, mathri_i1_pN(x) is within 2^N ulp of I1(x), the modified Bessel function of
   the first kind, +-inf only where that reaches beyond the largest finite value (|x| > 713.98...); +-0 give
   +-0, +-inf give +-inf, NaN gives NaN."
  noCR := some "no search of the hard cases of i1 was made"

def ofI1 (c : Certified64 I1Spec64) : Impl i1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i2_<acc>`. -/
def i2Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => I2Spec64 f.run n

theorem i2Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, i2Promise f a → a.le b → i2Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i2 : Family IR.Fn1D where
  name := "i2"
  progs := .f64
  promise := i2Promise
  weaken := i2Promise_weaken
  doc := "for every finite binary64 x, mathri_i2_pN(x) is within 2^N ulp of I2(x), the modified Bessel function of
   the first kind, +inf only where that reaches beyond the largest finite value (|x| > 713.98...); +-inf give +inf,
   NaN gives NaN."
  noCR := some "no search of the hard cases of i2 was made"

def ofI2 (c : Certified64 I2Spec64) : Impl i2 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i0e_<acc>`. -/
def i0ePromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => I0eSpec64 f.run n

theorem i0ePromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, i0ePromise f a → a.le b → i0ePromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i0e : Family IR.Fn1D where
  name := "i0e"
  progs := .f64
  promise := i0ePromise
  weaken := i0ePromise_weaken
  doc := "for every finite binary64 x, mathri_i0e_pN(x) is within 2^N ulp of e^-|x| I0(x), with I0 the modified
   Bessel function of the first kind; +-inf give +0, NaN gives NaN."
  noCR := some "no search of the hard cases of i0e was made"

def ofI0e (c : Certified64 I0eSpec64) : Impl i0e := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i1e_<acc>`. -/
def i1ePromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => I1eSpec64 f.run n

theorem i1ePromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, i1ePromise f a → a.le b → i1ePromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i1e : Family IR.Fn1D where
  name := "i1e"
  progs := .f64
  promise := i1ePromise
  weaken := i1ePromise_weaken
  doc := "for every finite binary64 x, mathri_i1e_pN(x) is within 2^N ulp of e^-|x| I1(x), with I1 the modified
   Bessel function of the first kind; +-0 give +-0, +-inf give +-0, NaN gives NaN."
  noCR := some "no search of the hard cases of i1e was made"

def ofI1e (c : Certified64 I1eSpec64) : Impl i1e := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselIn.F64
