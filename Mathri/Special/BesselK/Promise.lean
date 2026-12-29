/-
The `k0f`, `k1f`, `k2f`, `k0ef` and `k1ef` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselK.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.BesselK

open FloatLib.Floats

private theorem c32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) : Pow.Close32 z r n := by
  have h0 : 0 ≤ F32.ulp r := le_trans (by positivity) (F32.ulp_ge r)
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

/-- The promise of `mathri_k0f_<acc>`. -/
def k0fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 (kR 0) f.run n

theorem k0fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, k0fPromise f a → a.le b → k0fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k0f : Family IR.Fn1 where
  name := "k0f"
  progs := .f32
  promise := k0fPromise
  weaken := k0fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_k0f_pN(x) is within 2^N ulp of K0(x), the modified Bessel
   function of the second kind; +-0 give +inf, +inf gives +0, x < 0 (where K0 is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of k0f was made"

def ofK0f (c : CertifiedKf 0) : Impl k0f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k1f_<acc>`. -/
def k1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 (kR 1) f.run n

theorem k1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, k1fPromise f a → a.le b → k1fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k1f : Family IR.Fn1 where
  name := "k1f"
  progs := .f32
  promise := k1fPromise
  weaken := k1fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_k1f_pN(x) is within 2^N ulp of K1(x), the modified Bessel
   function of the second kind, +inf only where that reaches beyond the largest finite value;
   +-0 give +inf, +inf gives +0, x < 0 (where K1 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of k1f was made"

def ofK1f (c : CertifiedKf 1) : Impl k1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k2f_<acc>`. -/
def k2fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 (kR 2) f.run n

theorem k2fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, k2fPromise f a → a.le b → k2fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k2f : Family IR.Fn1 where
  name := "k2f"
  progs := .f32
  promise := k2fPromise
  weaken := k2fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_k2f_pN(x) is within 2^N ulp of K2(x), the modified Bessel
   function of the second kind, +inf only where that reaches beyond the largest finite value;
   +-0 give +inf, +inf gives +0, x < 0 (where K2 is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of k2f was made"

def ofK2f (c : CertifiedKf 2) : Impl k2f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k0ef_<acc>`. -/
def k0efPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 (keR 0) f.run n

theorem k0efPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, k0efPromise f a → a.le b → k0efPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k0ef : Family IR.Fn1 where
  name := "k0ef"
  progs := .f32
  promise := k0efPromise
  weaken := k0efPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_k0ef_pN(x) is within 2^N ulp of e^x K0(x), with K0 the
   modified Bessel function of the second kind; +-0 give +inf, +inf gives +0, x < 0 (where K0 is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of k0ef was made"

def ofK0ef (c : CertifiedKef 0) : Impl k0ef := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_k1ef_<acc>`. -/
def k1efPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 (keR 1) f.run n

theorem k1efPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, k1efPromise f a → a.le b → k1efPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def k1ef : Family IR.Fn1 where
  name := "k1ef"
  progs := .f32
  promise := k1efPromise
  weaken := k1efPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_k1ef_pN(x) is within 2^N ulp of e^x K1(x), with K1 the
   modified Bessel function of the second kind, +inf only where that reaches beyond the largest finite
   value; +-0 give +inf, +inf gives +0, x < 0 (where K1 is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of k1ef was made"

def ofK1ef (c : CertifiedKef 1) : Impl k1ef := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselK
