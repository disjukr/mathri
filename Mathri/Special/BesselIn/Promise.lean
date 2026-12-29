/-
The `i0ef`, `i1ef` and `i2f` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselIn.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.BesselIn

open FloatLib.Floats

private theorem c32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) : Pow.Close32 z r n := by
  have h0 : 0 ≤ F32.ulp r := le_trans (by positivity) (F32.ulp_ge r)
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

/-- The promise of `mathri_i0ef_<acc>`. -/
def i0efPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => I0eSpec32 f.run n

theorem i0efPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i0efPromise f a → a.le b → i0efPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => c32_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i0ef : Family IR.Fn1 where
  name := "i0ef"
  progs := .f32
  promise := i0efPromise
  weaken := i0efPromise_weaken
  doc := "for every finite binary32 x, mathri_i0ef_pN(x) is within 2^N ulp of e^-|x| I0(x), with I0 the modified
   Bessel function of the first kind; +-inf give +0, NaN gives NaN."
  noCR := some "no search of the hard cases of i0ef was made"

def ofI0ef (c : CertifiedI0ef) : Impl i0ef := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i1ef_<acc>`. -/
def i1efPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => I1eSpec32 f.run n

theorem i1efPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i1efPromise f a → a.le b → i1efPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => c32_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i1ef : Family IR.Fn1 where
  name := "i1ef"
  progs := .f32
  promise := i1efPromise
  weaken := i1efPromise_weaken
  doc := "for every finite binary32 x, mathri_i1ef_pN(x) is within 2^N ulp of e^-|x| I1(x), with I1 the modified
   Bessel function of the first kind; +-0 give +-0, +-inf give +-0, NaN gives NaN."
  noCR := some "no search of the hard cases of i1ef was made"

def ofI1ef (c : CertifiedI1ef) : Impl i1ef := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i2f_<acc>`. -/
def i2fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => I2Spec32 f.run n

theorem i2fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i2fPromise f a → a.le b → i2fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => c32_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i2f : Family IR.Fn1 where
  name := "i2f"
  progs := .f32
  promise := i2fPromise
  weaken := i2fPromise_weaken
  doc := "for every finite binary32 x, mathri_i2f_pN(x) is within 2^N ulp of I2(x), the modified Bessel function of
   the first kind, +inf only where that reaches beyond the largest finite value; +-inf give +inf, NaN gives NaN."
  noCR := some "no search of the hard cases of i2f was made"

def ofI2f (c : CertifiedI2f) : Impl i2f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselIn
