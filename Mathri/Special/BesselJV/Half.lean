/-
Below the transition `(J·Y)' ≤ 0`, that is `x·Y'/|Y| ≤ x·J'/J`, holds left of a point where it holds (`prod_anti`).
-/
module

public import Mathri.Special.BesselN.ExpJ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN

/-- With `x·f' = d` and `x·d' = R·f` for both, `f > 0 > g` and `d_f² ≥ R·f²`: `(-g·d_f - f·d_g)/f²` decreases. -/
theorem prod_anti {f df g dg R : ℝ → ℝ} {e : ℝ} (hf : ∀ t, 0 < t → t ≤ e → HasDerivAt f (df t / t) t)
    (hdf : ∀ t, 0 < t → t ≤ e → HasDerivAt df (R t * f t / t) t) (hg : ∀ t, 0 < t → t ≤ e → HasDerivAt g (dg t / t) t)
    (hdg : ∀ t, 0 < t → t ≤ e → HasDerivAt dg (R t * g t / t) t) (f0 : ∀ t, 0 < t → t ≤ e → 0 < f t) (g0 : ∀ t, 0 < t → t ≤ e → g t ≤ 0)
    (hR : ∀ t, 0 < t → t ≤ e → R t * f t ^ 2 ≤ df t ^ 2) (he : 0 ≤ -g e * df e - f e * dg e) {x : ℝ} (h1 : 0 < x) (h2 : x ≤ e) :
    0 ≤ -g x * df x - f x * dg x := by
  have m := mono_of (l := 0) (r := e) (f := fun t => (g t * df t + f t * dg t) / f t ^ 2)
    (f' := fun t => 2 * -g t * (df t ^ 2 - R t * f t ^ 2) / f t ^ 3 / t) (fun t a b => by
      have p := (f0 t a b).ne'
      have t0 := a.ne'
      refine ((((hg t a b).mul (hdf t a b)).add ((hf t a b).mul (hdg t a b))).div ((hf t a b).pow 2) (pow_ne_zero 2 p)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      push_cast; field_simp; ring)
    (fun t a b => by
      have p := f0 t a b
      have q := neg_nonneg.2 (g0 t a b)
      have s := sub_nonneg.2 (hR t a b)
      positivity) h1 h2 le_rfl
  have pe := pow_pos (f0 e (h1.trans_le h2) le_rfl) 2
  have px := pow_pos (f0 x h1 h2) 2
  have a : (g e * df e + f e * dg e) / f e ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [he]) pe.le
  have b := (div_le_iff₀ px).1 (m.trans a)
  linarith only [b]

end Mathri.Special.BesselJV
