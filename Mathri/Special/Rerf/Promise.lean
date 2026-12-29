/-
The `rerff` and `rerf` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Rerf.Spec
public import Mathri.Promise
import Mathri.Tgamma.F32.Close
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Rerf

/-- The promise of `mathri_rerff_<acc>`. -/
def rerffPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Spec32CR f.run
  | .p n => Spec32 f.run n

theorem rerffPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, rerffPromise f a → a.le b → rerffPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p n, h, hn => ⟨fun x hx h0 => by
      obtain ⟨h1, h2⟩ := Tgamma.isRound_close _ (h.1 x hx h0)
      refine ⟨fun hv => ⟨(h1 hv).1, (h1 hv).2.trans ?_⟩, h2⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hn)
        (le_trans (by positivity) (F32.ulp_ge _)), h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 =>
      ⟨fun hv => F32.close_mono ((h.1 x hx h0).1 hv) hmn, (h.1 x hx h0).2⟩, h.2⟩
  | .p _, .cr, _, h => h.elim

def rerff : Family IR.Fn1 where
  name := "rerff"
  progs := .f32
  promise := rerffPromise
  weaken := rerffPromise_weaken
  doc := "rerf(x) = 1/erf(x), the reciprocal of the error function: for every finite binary32 x != 0,
   mathri_rerff_pN(x) is within 2^N ulp of 1/erf(x), or +-inf or +-FLT_MAX of its sign where
   |1/erf(x)| > FLT_MAX (|x| <= 1858552*2^-149, subnormal), and mathri_rerff_cr(x) is 1/erf(x)
   correctly rounded to nearest-even; +-0 give +-inf, +-inf give +-1, NaN gives NaN."

def ofRerffCR (c : CertifiedCR) : Impl rerff :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.rerff_cell", c.sound, none⟩

/-- The interval version of `rerff`. -/
def rerffIn : InFamily IR.Fn1I where
  name := "rerff"
  progs := .f32
  promise f := Spec32In f.run
  doc := "for every finite binary32 x != 0, mathri_rerff_in(x) is [lo, hi] with lo <= 1/erf(x) <= hi and no
   finite binary32 strictly between lo and hi; where |1/erf(x)| > FLT_MAX (|x| <= 1858552*2^-149) it is
   [FLT_MAX, +inf] or [-inf, -FLT_MAX]; +-0 give [+-inf, +-inf], +-inf give [+-1, +-1], NaN gives
   [NaN, NaN]."

def ofRerffIn (c : CertifiedIn) : InImpl rerffIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.rerff_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_rerf_<acc>`. -/
def rerfPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => Spec64CR f.run
  | .p n => Spec64 f.run n

theorem rerfPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, rerfPromise f a → a.le b → rerfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 => (h.1 x hx h0).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `rerf` family (`rerf64`: `rerf` names the function). -/
def rerf64 : Family IR.Fn1D where
  name := "rerf"
  progs := .f64
  promise := rerfPromise
  weaken := rerfPromise_weaken
  doc := "rerf(x) = 1/erf(x), the reciprocal of the error function: for every finite binary64 x != 0,
   mathri_rerf_pN(x) is within 2^N ulp of 1/erf(x), or +-inf of its sign where a value within 2^N ulp
   of 1/erf(x) lies beyond the largest finite one (|x| below about 0.886*2^-1024, subnormal); +-0 give
   +-inf, +-inf give +-1, NaN gives NaN."
  noCR := some "no search of the hardest cases of 1/erf to round exists"

def ofRerf (c : Certified64) : Impl rerf64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Rerf
