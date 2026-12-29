/-
The `cif` and `ci` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Ci.Spec
public import Mathri.Promise
import Mathri.F32.EFT
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Ci

open FloatLib.Floats

/-- The promise of `mathri_cif_<acc>`. -/
def cifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

private theorem tol32_nonneg (x : ℝ) : 0 ≤ tol32 x := by
  have h := le_trans (by positivity) (F32.ulp_ge (SinInt.ciR x))
  unfold tol32; split_ifs
  · exact h.trans (le_max_left _ _)
  · exact h

private theorem tol64_nonneg (x : ℝ) : 0 ≤ tol64 x := by
  have h := le_trans (by positivity) (F64.ulp_ge (SinInt.ciR x))
  unfold tol64; split_ifs
  · exact h.trans (le_max_left _ _)
  · exact h

private theorem mono {t : ℝ} (h : 0 ≤ t) {m n : ℤ} (hmn : m ≤ n) : (2 : ℝ) ^ m * t ≤ 2 ^ n * t :=
  mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) h

theorem cifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, cifPromise f a → a.le b → cifPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => ⟨(h.1 x hx h0).1, (h.1 x hx h0).2.trans (mono (tol32_nonneg _) hmn)⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cif : Family IR.Fn1 where
  name := "cif"
  progs := .f32
  promise := cifPromise
  weaken := cifPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_cif_pN(x) is within 2^N ulp of ci(x) = Ci(x) = gamma + log(x) +
   integral of (cos(t) - 1)/t from 0 to x; for 8 <= x < 2^120, within 2^N times the larger of an ulp of Ci(x) and
   2^-52/x, which counts only close to the zeros of Ci; +-0 give -inf, +inf gives +0, x < 0 (where Ci is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of cif was made"

def ofCif (c : Certified32) : Impl cif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_ci_<acc>`. -/
def ciPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem ciPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, ciPromise f a → a.le b → ciPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => ⟨(h.1 x hx h0).1, (h.1 x hx h0).2.trans (mono (tol64_nonneg _) hmn)⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ci : Family IR.Fn1D where
  name := "ci"
  progs := .f64
  promise := ciPromise
  weaken := ciPromise_weaken
  doc := "for every finite binary64 x > 0, mathri_ci_pN(x) is within 2^N ulp of ci(x) = Ci(x) = gamma + log(x) +
   integral of (cos(t) - 1)/t from 0 to x; for 8 <= x < 2^120, within 2^N times the larger of an ulp of Ci(x) and
   2^-55/x, which counts only close to the zeros of Ci; +-0 give -inf, +inf gives +0, x < 0 (where Ci is not real)
   and NaN give NaN."
  noCR := some "no search of the hard cases of ci was made"

def ofCi (c : Certified64) : Impl ci := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ci
