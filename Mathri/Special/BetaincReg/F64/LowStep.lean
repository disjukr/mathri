/-
`I_x(a, b)` a little beyond the mean `x = a/(a + b)`: `0 ≤ I(w) - I(0) ≤ w/√c` (`mean_step`). The computed `d ≤ 0` does not say that `D ≤ 0`,
only that `D` is tiny then.
-/
module

public import Mathri.Special.BetaincReg.Unif
import Mathri.Special.BetaincReg.F64.UniG
import Mathri.Special.BetaincReg.F64.Sdl
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Set FloatLib.Numerics Mathri.Special.BetaincReg

variable {a b w : ℝ}

private theorem g_hi (ha : 8 ≤ a) (hb : 8 ≤ b) : Real.exp (lg a b) ≤ 104 / 100 := by
  have h1 := abs_le.1 (lnG_87 ha)
  have h2 := abs_le.1 (lnG_87 hb)
  have h3 := abs_le.1 (lnG_87 (z := a + b) (by linarith only [ha, hb]))
  have l : lg a b ≤ 3 / 87 := by unfold lg; linarith only [h1.1, h2.1, h3.2]
  have k := Real.add_one_le_exp (-lg a b)
  have p := Real.exp_pos (lg a b)
  have e : Real.exp (lg a b) * Real.exp (-lg a b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have := mul_le_mul_of_nonneg_left (show 84 / 87 ≤ Real.exp (-lg a b) by linarith only [k, l]) p.le
  linarith only [this, e]

/-- Below the mean. -/
private theorem below (ha : 8 ≤ a) (hb : 8 ≤ b) (h1 : -(1 / 8) ≤ w) (h0 : w ≤ 0) :
    betainc a b (ux a b w) ≤ betainc a b (ux a b 0) ∧ betainc a b (ux a b 0) - betainc a b (ux a b w) ≤ -w / √(uc a b) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have c0 := c_pos a0 b0
  have s0 : 0 < √(uc a b) := Real.sqrt_pos.2 c0
  have H : ∀ t ∈ Icc w 0, ∃ d, HasDerivAt (fun w => betainc a b (ux a b w)) d t ∧ 0 ≤ d ∧ d ≤ 1 / √(uc a b) := fun t ht => by
    have t1 : -(1 / 8) ≤ t := h1.trans ht.1
    refine ⟨_, inc_ux a0 b0 (by linarith only [t1]) ht.2, ?_⟩
    have p : 0 < 1 - t * um a b := (by linarith only [t1] : 0 < 1 + t).trans_le (d_lo a0 b0 ht.2)
    have q : 63 / 64 ≤ 1 - t * t := by nlinarith only [t1, ht.2]
    have q0 : 0 < 1 - t * t := by linarith only [q]
    have u0 := ud_pos (w := t) a0 b0
    have e : ud a b t / ((1 - t * um a b) * (1 - t * t)) * (2 * Real.exp (lg a b) * (1 - t * um a b)) = 2 * (ud a b t * Real.exp (lg a b)) / (1 - t * t) := by
      field_simp
    rw [e]
    have G0 := Real.exp_pos (lg a b)
    refine ⟨by positivity, ?_⟩
    have E0 : 0 ≤ ue a b t := by
      have := antitoneOn_of_deriv_nonpos (convex_Icc t 0) (f := ue a b) (fun s hs => (ue_der a0 b0 (by linarith only [t1, hs.1]) hs.2).continuousAt.continuousWithinAt)
        (fun s hs => (ue_der a0 b0 (by linarith only [t1, (interior_subset hs).1]) (interior_subset hs).2).differentiableAt.differentiableWithinAt) (fun s hs => by
          have hs := interior_subset hs
          rw [(ue_der a0 b0 (by linarith only [t1, hs.1]) hs.2).deriv]
          have p : 0 < 1 - s * um a b := (by linarith only [t1, hs.1] : 0 < 1 + s).trans_le (d_lo a0 b0 hs.2)
          have q : 0 < 1 - s * s := by nlinarith only [t1, hs.1, hs.2]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2]) (by positivity)) ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
      rwa [ue_zero] at this
    have r : 5 / 2 * √(uc a b) ≤ √(2 * Real.pi * uc a b) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt c0.le]
      have := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le c0.le
      linarith only [this, c0]
    have u1 : ud a b t ≤ 2 / 5 * (1 / √(uc a b)) := by
      unfold ud
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
      have m := mul_le_mul_of_nonneg_left r (show 0 ≤ 2 / 5 * (1 / √(uc a b)) by positivity)
      rw [show 2 / 5 * (1 / √(uc a b)) * (5 / 2 * √(uc a b)) = 1 by field_simp] at m
      exact (Real.exp_le_one_iff.2 (by linarith only [E0])).trans m
    have i0 : 0 < 1 / √(uc a b) := by positivity
    have m := mul_le_mul u1 (g_hi ha hb) G0.le (by positivity)
    rw [div_le_iff₀ q0]
    have := mul_le_mul_of_nonneg_left q i0.le
    linarith only [m, this, i0]
  choose! f hf using H
  have mv := (convex_Icc w 0).image_sub_le_mul_sub_of_deriv_le (f := fun w => betainc a b (ux a b w)) (C := 1 / √(uc a b))
    (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt) (fun t ht => (hf t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t (interior_subset ht)).1.deriv]; exact (hf t (interior_subset ht)).2.2) w ⟨le_rfl, h0⟩ 0 ⟨h0, le_rfl⟩ h0
  have mo := monotoneOn_of_deriv_nonneg (convex_Icc w 0) (f := fun w => betainc a b (ux a b w))
    (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt) (fun t ht => (hf t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t (interior_subset ht)).1.deriv]; exact (hf t (interior_subset ht)).2.1) ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  refine ⟨mo, ?_⟩
  refine mv.trans (le_of_eq (by ring))

theorem mean_step (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 ≤ w) (h1 : w ≤ 1 / 8) :
    betainc a b (ux a b 0) ≤ betainc a b (ux a b w) ∧ betainc a b (ux a b w) - betainc a b (ux a b 0) ≤ w / √(uc a b) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have k := below hb ha (w := -w) (by linarith only [h1]) (by linarith only [h0])
  have sy : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 8 → betainc b a (ux b a (-t)) = 1 - betainc a b (ux a b t) := fun t t0 t1 => by
    have p : 0 < a * (1 + t) + b * (1 - t) := by
      have := mul_pos a0 (show 0 < 1 + t by linarith only [t0])
      have := mul_pos b0 (show 0 < 1 - t by linarith only [t1])
      linarith
    have e : ux b a (-t) = 1 - ux a b t := by unfold ux; rw [eq_sub_iff_add_eq, show b * (1 + -t) + a * (1 - -t) = a * (1 + t) + b * (1 - t) by ring]; field_simp; ring
    have z0 : 0 ≤ ux a b t := by unfold ux; exact div_nonneg (mul_nonneg a0.le (by linarith only [t0])) p.le
    have z1 : ux a b t ≤ 1 := by unfold ux; rw [div_le_one p]; linarith only [mul_pos b0 (show 0 < 1 - t by linarith only [t1])]
    have s := betainc_add_betainc a0 b0 z0 z1
    rw [e]; linarith only [s]
  have s0 := sy 0 le_rfl (by norm_num)
  rw [neg_zero] at s0
  rw [sy w h0 h1, s0, neg_neg, show uc b a = uc a b by unfold uc; ring] at k
  exact ⟨by linarith only [k.1], by linarith only [k.2]⟩

end Mathri.Special.BetaincReg.F64
