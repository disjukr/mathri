/-
For `a > 0` and `0 < p < 1` there is one `x > 0` with `P(a, x) = p`: `P(a, ·)` rises from 0 to 1.
-/
module

public import Mathri.Special.GammaInc.Spec
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaIncInv.Low
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open FloatLib.Numerics Set Filter Topology Mathri.Special.GammaInc

theorem igamma_strict {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x < y) : igamma a x < igamma a y := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => igamma a t) (dens a t) t := fun t ht => hasDerivAt_igamma_right ha ht
  have := strictMonoOn_of_deriv_pos (convex_Icc x y) (f := fun t => igamma a t)
    (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t (hx.trans ht.1)).deriv]; exact dens_pos ha (hx.trans ht.1))
  exact this (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy

theorem lt_of_igamma {a x y : ℝ} (ha : 0 < a) (hy : 0 < y) (h : igamma a x < igamma a y) : x < y := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with k | k
  · exact absurd h (not_lt.2 (igamma_strict ha hy k).le)
  · rw [k] at h; exact lt_irrefl _ h

theorem igamma_inj {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (h : igamma a x = igamma a y) : x = y := by
  rcases lt_trichotomy x y with k | k | k
  · exact absurd h (igamma_strict ha hx k).ne
  · exact k
  · exact absurd h (igamma_strict ha hy k).ne'

theorem exists_igamma {a p : ℝ} (ha : 0 < a) (p0 : 0 < p) (p1 : p < 1) : ∃ x, 0 < x ∧ igamma a x = p := by
  obtain ⟨u, hu, hu0⟩ := (((tendsto_igamma_zero ha).eventually (gt_mem_nhds p0)).and self_mem_nhdsWithin).exists
  obtain ⟨v, hv, hv0⟩ := (((tendsto_igamma ha).eventually (lt_mem_nhds p1)).and (eventually_gt_atTop u)).exists
  have u0 : 0 < u := hu0
  have uv : u ≤ v := hv0.le
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc uv (f := fun t => igamma a t)
    (fun t ht => (hasDerivAt_igamma_right ha (u0.trans_le ht.1)).continuousAt.continuousWithinAt) ⟨hu.le, hv.le⟩
  exact ⟨x, u0.trans_le hx.1, e⟩

/-- For `P` or `Q`. -/
theorem exists_pqR (c : Bool) {a p : ℝ} (ha : 0 < a) (p0 : 0 < p) (p1 : p < 1) :
    ∃ x, 0 < x ∧ pqR c a x = p ∧ ∀ y, 0 < y → (pqR c a y = p ↔ y = x) := by
  cases c
  · obtain ⟨x, x0, e⟩ := exists_igamma ha p0 p1
    exact ⟨x, x0, e, fun y y0 => ⟨fun h => igamma_inj ha y0 x0 (h.trans e.symm), fun h => h ▸ e⟩⟩
  · obtain ⟨x, x0, e⟩ := exists_igamma ha (by linarith only [p1] : 0 < 1 - p) (by linarith only [p0])
    have k : pqR true a x = p := by change 1 - igamma a x = p; rw [e]; ring
    refine ⟨x, x0, k, fun y y0 => ⟨fun h => igamma_inj ha y0 x0 ?_, fun h => h ▸ k⟩⟩
    have h : 1 - igamma a y = p := h
    rw [e]; linarith only [h]

end Mathri.Special.GammaIncInv
