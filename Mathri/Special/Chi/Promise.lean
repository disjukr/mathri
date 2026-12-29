/-
The `chif` and `chi` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Chi.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Chi

open FloatLib.Floats

/-- The promise of `mathri_chif_<acc>`. -/
def chifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

private theorem c32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) : Pow.Close32 z r n := by
  have h0 : 0 ≤ F32.ulp r := le_trans (by positivity) (F32.ulp_ge r)
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

theorem chifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, chifPromise f a → a.le b → chifPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => c32_mono (h.1 x hx h0) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def chif : Family IR.Fn1 where
  name := "chif"
  progs := .f32
  promise := chifPromise
  weaken := chifPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_chif_pN(x) is within 2^N ulp of chi(x) = Chi(x) = gamma + log(x) +
   integral of (cosh(t) - 1)/t from 0 to x, +inf only where that reaches beyond the largest finite value
   (x > 93.94...); +-0 give -inf, +inf gives +inf, x < 0 (where Chi is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of chif was made"

def ofChif (c : Certified32) : Impl chif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_chi_<acc>`. -/
def chiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 f.run n

theorem chiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, chiPromise f a → a.le b → chiPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def chi : Family IR.Fn1D where
  name := "chi"
  progs := .f64
  promise := chiPromise
  weaken := chiPromise_weaken
  doc := "for every finite binary64 x > 0, mathri_chi_pN(x) is within 2^N ulp of chi(x) = Chi(x) = gamma + log(x) +
   integral of (cosh(t) - 1)/t from 0 to x, +inf only where that reaches beyond the largest finite value
   (x > 717.04...); +-0 give -inf, +inf gives +inf, x < 0 (where Chi is not real) and NaN give NaN."
  noCR := some "no search of the hard cases of chi was made"

def ofChi (c : Certified64) : Impl chi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Chi
