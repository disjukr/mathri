/-
The binary64 `j0`, `j1`, `y0` and `y1` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselJ.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselJ.F64

/-- The promise of `mathri_j0_<acc>`. -/
def j0Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => JSpec64 0 f.run n

theorem j0Promise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, j0Promise f a → a.le b → j0Promise f b
  | .p _, .p _, h, hmn => JSpec64.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def j0 : Family IR.Fn1D where
  name := "j0"
  progs := .f64
  promise := j0Promise
  weaken := j0Promise_weaken
  doc := "for every finite binary64 x, mathri_j0_pN(x) is within 2^N ulp of J0(x), the Bessel function of the
   first kind; +-0 give 1 and +-inf give +0, NaN gives NaN."
  noCR := some "no search of the hard cases of j0 was made"

def ofJ0 (c : CertifiedJ 0) : Impl j0 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_j1_<acc>`. -/
def j1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => JSpec64 1 f.run n

theorem j1Promise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, j1Promise f a → a.le b → j1Promise f b
  | .p _, .p _, h, hmn => JSpec64.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def j1 : Family IR.Fn1D where
  name := "j1"
  progs := .f64
  promise := j1Promise
  weaken := j1Promise_weaken
  doc := "for every finite binary64 x, mathri_j1_pN(x) is within 2^N ulp of J1(x), the Bessel function of the
   first kind; +-0 and +-inf give the zero of the same sign, NaN gives NaN."
  noCR := some "no search of the hard cases of j1 was made"

def ofJ1 (c : CertifiedJ 1) : Impl j1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_y0_<acc>`. -/
def y0Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => YSpec64 0 f.run n

theorem y0Promise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, y0Promise f a → a.le b → y0Promise f b
  | .p _, .p _, h, hmn => YSpec64.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def y0 : Family IR.Fn1D where
  name := "y0"
  progs := .f64
  promise := y0Promise
  weaken := y0Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_y0_pN(x) is within 2^N ulp of Y0(x), the Bessel function of
   the second kind; +-0 give -inf, +inf gives +0,
   x < 0 (where Y0 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of y0 was made"

def ofY0 (c : CertifiedY 0) : Impl y0 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_y1_<acc>`. -/
def y1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => YSpec64 1 f.run n

theorem y1Promise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, y1Promise f a → a.le b → y1Promise f b
  | .p _, .p _, h, hmn => YSpec64.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def y1 : Family IR.Fn1D where
  name := "y1"
  progs := .f64
  promise := y1Promise
  weaken := y1Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_y1_pN(x) is within 2^N ulp of Y1(x), the Bessel function of
   the second kind, -inf only where that reaches beyond the largest finite value; +-0 give -inf, +inf gives +0,
   x < 0 (where Y1 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of y1 was made"

def ofY1 (c : CertifiedY 1) : Impl y1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselJ.F64
