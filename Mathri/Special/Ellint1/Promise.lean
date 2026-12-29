/-
The `ellint_1f` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Ellint1.Spec
public import Mathri.Hypot.Promise
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.Ellint1

open FloatLib.Floats

/-- The promise of `mathri_ellint_1f_<acc>`. -/
def ellint1fPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

/-- `Close32` at a larger `p`. -/
theorem close32_mono {z : Binary32} {r : ℝ} {p q : ℤ} (h : Pow.Close32 z r p) (hpq : p ≤ q) : Pow.Close32 z r q := by
  have a : (2 : ℝ) ^ p * F32.ulp r ≤ 2 ^ q * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hpq) (le_trans (by positivity) (F32.ulp_ge r))
  rcases h with h | h
  · exact .inl ⟨h.1, h.2.trans a⟩
  · exact .inr ⟨h.1, h.2.trans_le (by linarith only [a])⟩

theorem ellint1fPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, ellint1fPromise f a → a.le b → ellint1fPromise f b
  | .p _, .p _, h, hmn => ⟨fun k x hk hx hd => close32_mono (h.1 k x hk hx hd) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def ellint1f : Family IR.Fn2 where
  name := "ellint_1f"
  progs := .f32x2
  promise := ellint1fPromise
  weaken := ellint1fPromise_weaken
  doc := "for binary32 k with |k| <= 1 and finite binary32 phi, mathri_ellint_1f_pN(k, phi) is within 2^N ulp of
   the integral of 1/sqrt(1 - k^2 sin(t)^2) from 0 to phi, or +-inf where it is that near to the overflow
   threshold; |k| = 1 with |phi| > pi/2 gives +-inf with the sign of phi, phi = +-0 and +-inf give phi,
   |k| > 1 and NaN give NaN."
  noCR := some "no correctly rounded program has been written"

def ofEllint1f (c : Certified32) : Impl ellint1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ellint1
