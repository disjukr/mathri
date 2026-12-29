/-
The `j0f`, `j1f`, `y0f` and `y1f` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselJ.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.BesselJ

open FloatLib.Floats

private theorem ulp_mono (r : ℝ) {m n : ℤ} (hmn : m ≤ n) : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
  mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (le_trans (by positivity) (F32.ulp_ge r))

private theorem c32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) : Pow.Close32 z r n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans (ulp_mono r hmn)⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [ulp_mono r hmn])⟩

theorem JSpec32.mono {k : ℕ} {f : Binary32 → Binary32} {m n : ℤ} (h : JSpec32 k f m) (hmn : m ≤ n) : JSpec32 k f n :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (ulp_mono _ hmn)⟩, h.2⟩

theorem YSpec32.mono {k : ℕ} {f : Binary32 → Binary32} {m n : ℤ} (h : YSpec32 k f m) (hmn : m ≤ n) : YSpec32 k f n :=
  ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩

/-- The promise of `mathri_j0f_<acc>`. -/
def j0fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => JSpec32 0 f.run n

theorem j0fPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, j0fPromise f a → a.le b → j0fPromise f b
  | .p _, .p _, h, hmn => JSpec32.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def j0f : Family IR.Fn1 where
  name := "j0f"
  progs := .f32
  promise := j0fPromise
  weaken := j0fPromise_weaken
  doc := "for every finite binary32 x, mathri_j0f_pN(x) is within 2^N ulp of J0(x), the Bessel function of the
   first kind; +-0 give 1 and +-inf give +0, NaN gives NaN."
  noCR := some "no search of the hard cases of j0f was made"

def ofJ0f (c : CertifiedJf 0) : Impl j0f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_j1f_<acc>`. -/
def j1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => JSpec32 1 f.run n

theorem j1fPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, j1fPromise f a → a.le b → j1fPromise f b
  | .p _, .p _, h, hmn => JSpec32.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def j1f : Family IR.Fn1 where
  name := "j1f"
  progs := .f32
  promise := j1fPromise
  weaken := j1fPromise_weaken
  doc := "for every finite binary32 x, mathri_j1f_pN(x) is within 2^N ulp of J1(x), the Bessel function of the
   first kind; +-0 and +-inf give the zero of the same sign, NaN gives NaN."
  noCR := some "no search of the hard cases of j1f was made"

def ofJ1f (c : CertifiedJf 1) : Impl j1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_y0f_<acc>`. -/
def y0fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => YSpec32 0 f.run n

theorem y0fPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, y0fPromise f a → a.le b → y0fPromise f b
  | .p _, .p _, h, hmn => YSpec32.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def y0f : Family IR.Fn1 where
  name := "y0f"
  progs := .f32
  promise := y0fPromise
  weaken := y0fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_y0f_pN(x) is within 2^N ulp of Y0(x), the Bessel function of
   the second kind; +-0 give -inf, +inf gives +0,
   x < 0 (where Y0 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of y0f was made"

def ofY0f (c : CertifiedYf 0) : Impl y0f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_y1f_<acc>`. -/
def y1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => YSpec32 1 f.run n

theorem y1fPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, y1fPromise f a → a.le b → y1fPromise f b
  | .p _, .p _, h, hmn => YSpec32.mono h hmn
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def y1f : Family IR.Fn1 where
  name := "y1f"
  progs := .f32
  promise := y1fPromise
  weaken := y1fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_y1f_pN(x) is within 2^N ulp of Y1(x), the Bessel function of
   the second kind, -inf only where that reaches beyond the largest finite value; +-0 give -inf, +inf gives +0,
   x < 0 (where Y1 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of y1f was made"

def ofY1f (c : CertifiedYf 1) : Impl y1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselJ
