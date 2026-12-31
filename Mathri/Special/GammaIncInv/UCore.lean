/-
The uniform path: `Ψ` small on `|z| ≤ 33/2` puts the true `x` near `a·λ(z/√a)` (`core`), for `P` (`up = false`, `z = y`) and for `Q` (`up = true`, `z = -y`).
-/
module

public import Mathri.Special.GammaIncInv.UInv
import Mathri.Special.GammaIncInv.Low
import Mathri.Special.GammaInc.Vanish
import Mathri.Real.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Real FloatLib.Numerics Set

theorem lnG_low1 {a : ℝ} (ha : 1 ≤ a) : lnG a ≤ 1 / 11 := by
  have a0 : 0 < a := by linarith only [ha]
  have h := (abs_le.1 (abs_stirE_le a0)).2
  have hD : stirD ≤ 1 / 60 := by
    unfold stirD
    rw [div_le_iff₀ (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 8
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have p : ∀ n : ℕ, 1 ≤ a ^ n := fun n => one_le_pow₀ ha
  have h2 : stirD / (7 * a ^ 7) ≤ 1 / 400 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hD, p 7]
  have h3 : 1 / (12 * a) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith only [ha])
  have h4 : 1 / (1260 * a ^ 5) ≤ 1 / 1260 := one_div_le_one_div_of_le (by norm_num) (by linarith only [p 5])
  have h5 : 0 ≤ 1 / (1680 * a ^ 7) := by positivity
  have h6 : 0 ≤ 1 / (360 * a ^ 3) := by positivity
  unfold lnG
  unfold stirE stirCorr at h
  linarith only [h, h2, h3, h4, h5, h6]

/-- `P` or `Q`. -/
noncomputable def tl (up : Bool) (a x : ℝ) : ℝ := if up then igammac a x else igamma a x
/-- The sign of `z = sg·y`. -/
def sg (up : Bool) : ℝ := if up then -1 else 1

theorem hasDerivAt_tl (up : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : HasDerivAt (tl up a) (sg up * dens a x) x := by
  have h := hasDerivAt_igamma_right ha hx
  cases up
  · exact h.congr_deriv (by simp [sg, dens])
  · exact (h.const_sub 1).congr_deriv (by simp [sg, dens])

theorem igamma_strict {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (huv : u < v) : igamma a u < igamma a v := by
  have hd : ∀ t ∈ Icc u v, HasDerivAt (fun t => igamma a t) (dens a t) t := fun t ht => hasDerivAt_igamma_right ha (hu.trans_le ht.1)
  refine (strictMonoOn_of_deriv_pos (f := fun t => igamma a t) (convex_Icc u v) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => ?_)) (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv
  have ht := interior_subset ht
  rw [(hd t ht).deriv]; exact dens_pos ha (hu.trans_le ht.1)

/-- The tail: `y = -33/2`. -/
theorem tl_end {up : Bool} {a z l l1 : ℝ} (ha : 1 ≤ a) (hz : z ^ 2 = (33 / 2) ^ 2) (h0 : 0 < l) (h1 : 0 < l1) (hc : l ≤ 9 * l1)
    (hp : |psiU (1 / a) (z / √a) l l1| ≤ 1 / 10 ^ 9) (hs : if up then 1 < l else l < 1) : tl up a (a * l) ≤ 11 * Real.exp (-(33 / 2) ^ 2 / 2) := by
  have a0 : 0 < a := by linarith only [ha]
  have e : -(a * phi l) = -(33 / 2) ^ 2 / 2 + (psiU (1 / a) (z / √a) l l1 + lnG a + Real.log (l / l1)) := by
    unfold psiU phi
    rw [show (z / √a) ^ 2 = z ^ 2 / a by rw [div_pow, Real.sq_sqrt a0.le], one_div_one_div, hz, Real.log_div h0.ne' h1.ne']; field_simp; ring
  have k1 := lnG_low1 ha
  have k2 := (abs_le.1 hp).2
  have k3 : Real.exp (-(a * phi l)) ≤ 11 * Real.exp (-(33 / 2) ^ 2 / 2) := by
    rw [e, Real.exp_add, Real.exp_add, Real.exp_log (div_pos h0 h1), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have k4 : l / l1 ≤ 9 := by rw [div_le_iff₀ h1]; exact hc
    have k5 : Real.exp (psiU (1 / a) (z / √a) l l1 + lnG a) ≤ 11 / 9 := by
      have : Real.exp (psiU (1 / a) (z / √a) l l1 + lnG a) ≤ Real.exp (1 / 10) := Real.exp_le_exp.2 (by linarith only [k1, k2])
      refine this.trans ?_
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 10) (by norm_num)
      have := (abs_le.1 h).2
      norm_num at this ⊢
      linarith only [this]
    calc _ ≤ 11 / 9 * 9 := mul_le_mul k5 k4 (div_pos h0 h1).le (by norm_num)
      _ = 11 := by norm_num
  have W : 1 ≤ a * phi (a * l / a) := by
    rw [mul_div_cancel_left₀ _ a0.ne']
    have h5 : 11 * Real.exp (-(33 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-1) := by
      have h11 : (11 : ℝ) ≤ Real.exp 10 := by have := Real.add_one_le_exp (10 : ℝ); linarith only [this]
      refine (mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]; norm_num
    have := Real.exp_le_exp.1 (k3.trans h5)
    linarith only [this]
  refine le_trans ?_ k3
  have e2 : a * l / a = l := mul_div_cancel_left₀ _ a0.ne'
  cases up
  · have hs : l < 1 := by simpa using hs
    have := P_le_exp ha (mul_pos a0 h0) (by have := mul_lt_mul_of_pos_left hs a0; linarith only [this]) W
    rw [e2] at this; exact this
  · have hs : 1 < l := by simpa using hs
    have := Q_le_exp ha (by have := mul_lt_mul_of_pos_left hs a0; linarith only [this]) W
    rw [e2] at this; exact this

/-- `y` and the shifts of it are in the range. -/
theorem core {up : Bool} {a β : ℝ} {L L1 : ℝ → ℝ} (ha : 1 ≤ a) (hd : ∀ t, HasDerivAt L (L1 t) t)
    (h0 : ∀ y ∈ Icc (-(33 / 2) : ℝ) (1 / 40), 0 < L (sg up * y / √a) ∧ 0 < L1 (sg up * y / √a) ∧ L1 (sg up * y / √a) ≤ β * L (sg up * y / √a) ∧
      L (sg up * y / √a) ≤ 9 * L1 (sg up * y / √a) ∧ |psiU (1 / a) (sg up * y / √a) (L (sg up * y / √a)) (L1 (sg up * y / √a))| ≤ 337 / 10 ^ 12)
    (hβ : β / √a ≤ 3 / 2) (he : if up then 1 < L (33 / 2 / √a) else L (-(33 / 2) / √a) < 1)
    {y x : ℝ} (y0 : -(71 / 5) ≤ y) (y1 : y ≤ 1 / 50) (hx : 0 < x) (hp : tl up a x = ndtr y) : |x - a * L (sg up * y / √a)| ≤ 3 / 2 ^ 32 * x := by
  have a0 : 0 < a := by linarith only [ha]
  have s0 := Real.sqrt_pos.2 a0
  have ss : sg up * sg up = 1 := by cases up <;> simp [sg]
  set X : ℝ → ℝ := fun y => a * L (sg up * y / √a) with hX
  have aa : a / √a = √a := Real.div_sqrt
  have dX : ∀ y, HasDerivAt X (sg up * (√a * L1 (sg up * y / √a))) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => sg up * y / √a) (sg up / √a) y := (((hasDerivAt_id y).const_mul (sg up)).div_const _).congr_deriv (by simp)
    refine (((hd _).comp y h1).const_mul a).congr_deriv ?_
    rw [show ∀ l s : ℝ, a * (l * (s / √a)) = s * (a / √a * l) from fun l s => by ring, aa]
  have X0 : ∀ y ∈ Icc (-(33 / 2) : ℝ) (1 / 40), 0 < X y := fun y hy => mul_pos a0 (h0 y hy).1
  have G : ∀ t ∈ Icc (-(33 / 2) : ℝ) (1 / 40), |tl up a (X t) - ndtr t| ≤ 101 / 100 * (337 / 10 ^ 12) * ndtr t + 11 * Real.exp (-(33 / 2) ^ 2 / 2) := by
    intro t ht
    refine mass (G := fun y => tl up a (X y)) (g := fun y => nd y * Real.exp (psiU (1 / a) (sg up * y / √a) (L (sg up * y / √a)) (L1 (sg up * y / √a))))
      (L := -(33 / 2)) (R := 1 / 40) (fun y hy => ?_) (fun y hy => ?_) (by norm_num) ?_ ?_ ?_ ht
    · obtain ⟨l0, l1, -⟩ := h0 y hy
      have := (hasDerivAt_tl up a0 (X0 y hy)).comp y (dX y)
      refine this.congr_deriv ?_
      have k := dens_X (z := sg up * y) a0 l0 l1
      have n1 : nd (sg up * y) = nd y := by unfold nd; rw [mul_pow, show sg up ^ 2 = 1 by rw [sq, ss], one_mul]
      rw [n1] at k
      rw [← k]
      calc _ = (sg up * sg up) * (dens a (X y) * (√a * L1 (sg up * y / √a))) := by ring
        _ = _ := by rw [ss, one_mul]
    · have := abs_exp_sub_one (h0 y hy).2.2.2.2 (by norm_num)
      rw [show ∀ A B : ℝ, A * B - A = A * (B - 1) from fun A B => by ring, abs_mul, abs_of_pos (nd_pos y), mul_comm]
      exact mul_le_mul_of_nonneg_right this (nd_pos y).le
    · have := X0 (-(33 / 2)) ⟨le_rfl, by norm_num⟩
      cases up
      · exact igamma_nonneg a0 this.le
      · exact (igammac_pos a0 this.le).le
    · obtain ⟨l0, l1, -, l3, l4⟩ := h0 (-(33 / 2)) ⟨le_rfl, by norm_num⟩
      refine tl_end ha ?_ l0 l1 l3 (l4.trans (by norm_num)) ?_
      · rw [mul_pow, show sg up ^ 2 = 1 by rw [sq, ss]]; norm_num
      · cases up
        · simpa [sg] using he
        · simpa [sg] using he
    · have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have := ndtr_le_exp (x := -(33 / 2)) (by linarith only [h2])
      have e := Real.exp_pos (-(-(33 / 2) : ℝ) ^ 2 / 2)
      rw [neg_sq] at this e
      linarith only [this, e]
  -- the bound relatively
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 35 / 10 ^ 11 := ⟨_, rfl⟩
  have H : ∀ t : ℝ, -(57 / 4) ≤ t → t ≤ 1 / 40 → |tl up a (X t) - ndtr t| ≤ κ * ndtr t := fun t h1 h2 => by
    have k1 := G t ⟨by linarith only [h1], h2⟩
    have k2 := tail_small h1
    have p := ndtr_pos t
    have : (101 / 100 * (337 / 10 ^ 12) + 1 / 2 ^ 38 : ℝ) * ndtr t ≤ κ * ndtr t := mul_le_mul_of_nonneg_right (by rw [hκ]; norm_num) p.le
    linarith only [k1, k2, this]
  have κ0 : 0 < κ := by rw [hκ]; norm_num
  have κ1 : 13 / 10 * κ ≤ 1 / 1000 := by rw [hκ]; norm_num
  obtain ⟨S1, S2⟩ := shift (G := fun y => tl up a (X y)) (κ := κ) (y := y) κ0.le (by linarith only [κ1]) (H _ (by linarith only [y0, κ1]) (by linarith only [y1, κ0]))
    (H _ (by linarith only [y0, κ0]) (by linarith only [y1, κ1])) (by linarith only [y1, κ1])
  rw [← hp] at S1 S2
  set h := 13 / 10 * κ with hh
  clear_value h
  have h00 : 0 < h := by rw [hh]; positivity
  -- the size of `X` over a step
  have step : ∀ p q : ℝ, -(33 / 2) ≤ p → p ≤ q → q ≤ 1 / 40 → q - p ≤ h →
      X q ≤ X p * Real.exp (3 / 2 * h) ∧ X p ≤ X q * Real.exp (3 / 2 * h) := by
    intro p q h1 h2 h3 h4
    have D : ∀ t ∈ Icc p q, 0 < X t ∧ |sg up * (√a * L1 (sg up * t / √a))| ≤ 3 / 2 * X t := fun t ht => by
      have ht : t ∈ Icc (-(33 / 2) : ℝ) (1 / 40) := ⟨h1.trans ht.1, ht.2.trans h3⟩
      obtain ⟨l0, l1, l2, -⟩ := h0 t ht
      refine ⟨X0 t ht, ?_⟩
      have s1 : |sg up| = 1 := by cases up <;> simp [sg]
      rw [abs_mul, s1, one_mul, abs_of_pos (mul_pos s0 l1)]
      calc √a * L1 (sg up * t / √a) ≤ √a * (β * L (sg up * t / √a)) := mul_le_mul_of_nonneg_left l2 s0.le
        _ = β / √a * X t := by rw [hX]; simp only; nth_rw 1 [← aa]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hβ (X0 t ht).le
    have E : Real.exp (3 / 2 * (q - p)) ≤ Real.exp (3 / 2 * h) := Real.exp_le_exp.2 (by linarith only [h4])
    constructor
    · have := exp_step h2 (fun t _ => dX t) (fun t ht => (le_abs_self _).trans (D t ht).2)
      exact this.trans (mul_le_mul_of_nonneg_left E (D p (left_mem_Icc.2 h2)).1.le)
    · have := exp_step (f := fun t => X (-t)) (β := 3 / 2) (p := -q) (q := -p) (by linarith only [h2])
        (fun t _ => ((dX (-t)).comp t (hasDerivAt_neg t))) (fun t ht => by
          have := D (-t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
          have := (neg_abs_le _).trans' (neg_le_neg this.2)
          linarith only [this])
      simp only [neg_neg] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (D q (right_mem_Icc.2 h2)).1.le)
      rw [show -p - -q = q - p by ring]; exact E
  have yl : -(33 / 2) ≤ y - h := by linarith only [y0, κ1]
  have yr : y + h ≤ 1 / 40 := by linarith only [y1, κ1]
  obtain ⟨A1, A2⟩ := step (y - h) y yl (by linarith only [h00]) (by linarith only [yr, h00]) (by linarith only [])
  obtain ⟨B1, B2⟩ := step y (y + h) (by linarith only [yl, h00]) (by linarith only [h00]) yr (by linarith only [])
  have Xl := X0 (y - h) ⟨yl, by linarith only [yr, h00]⟩
  have Xr := X0 (y + h) ⟨by linarith only [yl, h00], yr⟩
  have Xy := X0 y ⟨by linarith only [yl, h00], by linarith only [yr, h00]⟩
  set E := Real.exp (3 / 2 * h) with hE
  clear_value E
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  -- `x` between the two
  have T : X y ≤ x * E ∧ x ≤ X y * E := by
    cases up
    · simp only [tl, Bool.false_eq_true, ite_false] at S1 S2
      have r1 : X (y - h) ≤ x := by
        by_contra hc; exact absurd (igamma_strict a0 hx (not_le.1 hc)) (not_lt.2 S1)
      have r2 : x ≤ X (y + h) := by
        by_contra hc; exact absurd (igamma_strict a0 Xr (not_le.1 hc)) (not_lt.2 S2)
      exact ⟨A1.trans (mul_le_mul_of_nonneg_right r1 E0.le), r2.trans B1⟩
    · simp only [tl, ite_true, igammac] at S1 S2
      have r1 : x ≤ X (y - h) := by
        by_contra hc; have := igamma_strict a0 Xl (not_le.1 hc); linarith only [this, S1]
      have r2 : X (y + h) ≤ x := by
        by_contra hc; have := igamma_strict a0 hx (not_le.1 hc); linarith only [this, S2]
      exact ⟨B2.trans (mul_le_mul_of_nonneg_right r2 E0.le), r1.trans A2⟩
  have E1 : E ≤ 1 + 3 / 2 ^ 32 := by
    have := abs_exp_sub_one (y := 3 / 2 * h) (e := 3 / 2 * h) (by rw [abs_of_pos (by positivity)]) (by linarith only [κ1])
    have := (abs_le.1 this).2
    rw [← hE] at this
    have k : 101 / 100 * (3 / 2 * h) ≤ 3 / 2 ^ 32 := by rw [hh, hκ]; norm_num
    linarith only [this, k]
  have E2 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  change |x - X y| ≤ _
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left E1 hx.le
    linarith only [this, T.1]
  · rcases le_total x (X y) with k | k
    · have : 0 ≤ 3 / 2 ^ 32 * x := by positivity
      linarith only [k, this]
    · have := mul_le_mul k E1 E0.le hx.le
      have k2 := mul_le_mul_of_nonneg_right k (by linarith only [E2] : 0 ≤ E - 1)
      have k3 := mul_le_mul_of_nonneg_left E1 hx.le
      linarith only [T.2, k2, k3]

end Mathri.Special.GammaIncInv
