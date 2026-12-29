/-
The `dilog` family in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.Dilog.Spec64
public import Mathri.Promise
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Dilog

/-- The promise of `mathri_dilog_<acc>`: none for correct rounding, which the family does not have. -/
def dilogPromise64 (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => DilogSpec64 f.run n

theorem dilogPromise64_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, dilogPromise64 f a → a.le b → dilogPromise64 f b
  | .p _, .p _, h, hmn => ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
        ((mul_nonneg (by positivity) (abs_nonneg _)).trans (F64.ulp_ge _)))⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

/-- The binary64 `dilog` family. -/
def dilog64 : Family IR.Fn1D where
  name := "dilog"
  progs := .f64
  promise := dilogPromise64
  weaken := dilogPromise64_weaken
  doc := "for every finite binary64 x, mathri_dilog_pN(x) is finite and within 2^N ulp of
   Re Li2(x), minus the integral of log|1 - t| / t from 0 to x (the sum of x^k / k^2 for
   |x| <= 1); dilog(+-0) = +-0, dilog(+-inf) = -inf, and NaN gives NaN."
  noCR := some "no search of the hardest cases has been made"

def ofDilog64 (c : CertifiedDilog) : Impl dilog64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Dilog
