/-
The `zetaf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Zeta.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Zeta

open Mathri.Pow FloatLib.Floats

/-- The promise of `mathri_zetaf_<acc>`: no program is correctly rounded. -/
def zetafPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => ZetaSpec32 f.run n

private theorem close32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have u0 : 0 ≤ F32.ulp r := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge r)
  have k := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn) u0
  rcases h with ⟨f, h⟩ | ⟨e, h⟩
  · exact .inl ⟨f, h.trans k⟩
  · exact .inr ⟨e, h.trans_le (by linarith only [k])⟩

theorem zetafPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, zetafPromise f a → a.le b → zetafPromise f b
  | .p _, .p _, h, hmn => ⟨fun s q hs hq h1 h2 => close32_mono (h.1 s q hs hq h1 h2) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def zetaf : Family IR.Fn2 where
  name := "zetaf"
  progs := .f32x2
  promise := zetafPromise
  weaken := zetafPromise_weaken
  noCR := some "a function of two arguments has no searched hardest cases to round"
  doc := "for every pair of finite binary32 s > 1, q > 0, mathri_zetaf_pN(s, q) is within 2^N ulp of the
   Hurwitz zeta function zeta(s, q), the sum of (n + q)^-s over n >= 0, or +inf where a value within
   2^N ulp of it exceeds the largest finite one. s = 1, the pole, gives +inf and s < 1 gives NaN. For
   s > 1, q = 0 and the negative integers q give +inf; any other negative q is outside the domain and
   gives NaN, also at the integers s, where the sum exists. +inf in either argument gives the limit,
   and a NaN gives NaN."

def ofZetaf (c : CertifiedZetaf) : Impl zetaf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Zeta
