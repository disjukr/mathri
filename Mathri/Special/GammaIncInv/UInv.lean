/-
From `Ψ` small to `x` near the spline. `G` is `P(a, X(y))`, or `Q(a, X(-y))`: its derivative is close to the normal density, so `G` is close to `Φ`
relatively (`mass`); then `G(y - h) ≤ Φ(y) ≤ G(y + h)` for a small `h` (`shift`), and the true `x` lies between `X(y - h)` and `X(y + h)`. The density
of `P` near `X` is not needed, which would change fast where `a` is large.
-/
module

public import Mathri.Special.GammaIncInv.UReal
import Mathri.Special.GammaIncInv.Low
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
public import FloatLib.Numerics.SpecialFunctions.Ndtri

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set

private theorem sqrt2pi : √(2 * Real.pi) ≤ 25067 / 10000 ∧ 5 / 2 ≤ √(2 * Real.pi) := by
  constructor
  · rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [Real.pi_lt_d4]⟩
  · exact Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d2])

/-- `Φ ≤ 1.28·φ` up to a little above `0`. -/
theorem ndtr_le_nd {t : ℝ} (ht : t ≤ 1 / 40) : ndtr t ≤ 128 / 100 * nd t := by
  have p0 := Real.pi_pos
  have s0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rcases le_total t (-(100 / 128)) with h | h
  · have t0 : 0 < -t := by linarith only [h]
    have r2 : 0 < √2 := Real.sqrt_pos.2 two_pos
    have rp : 0 < √Real.pi := Real.sqrt_pos.2 p0
    have k := mul_erfcx_le (x := -t / √2) (by positivity)
    rw [ndtr_eq_erfcx, nd, Real.sqrt_mul (by norm_num), show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]
    have e0 := Real.exp_pos (-(t ^ 2 / 2))
    have k2 : erfcx (-t / √2) ≤ 128 / 100 * (√2 / √Real.pi) := by
      have k3 : -t * erfcx (-t / √2) ≤ √2 / √Real.pi := by
        have := mul_le_mul_of_nonneg_left k r2.le
        calc _ = √2 * (-t / √2 * erfcx (-t / √2)) := by field_simp
          _ ≤ _ := this
          _ = _ := by ring
      have k4 := mul_le_mul_of_nonneg_right (by linarith only [h] : 100 / 128 ≤ -t) (erfcx_pos (-t / √2)).le
      linarith only [k3, k4]
    have k5 := mul_le_mul_of_nonneg_left k2 e0.le
    have e : √2 / √Real.pi / 2 = 1 / (√2 * √Real.pi) := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      field_simp; linarith only [this]
    calc _ ≤ Real.exp (-(t ^ 2 / 2)) * (128 / 100 * (√2 / √Real.pi)) / 2 := by linarith only [k5]
      _ = 128 / 100 * Real.exp (-(t ^ 2 / 2)) * (√2 / √Real.pi / 2) := by ring
      _ = _ := by rw [e]; ring
  · have dn : ∀ u, HasDerivAt nd (-u * nd u) u := fun u => by
      have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-u) u := by
        have := ((hasDerivAt_pow 2 u).neg).div_const 2
        exact this.congr_deriv (by simp; ring)
      exact (h1.exp.div_const (√(2 * Real.pi))).congr_deriv (by unfold nd; ring)
    have key : AntitoneOn (fun u => 128 / 100 * nd u - ndtr u) (Icc (-(100 / 128)) (1 / 40)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun u _ => (((dn u).const_mul _).sub (hasDerivAt_ndtr u)).continuousAt.continuousWithinAt)
        (fun u _ => (((dn u).const_mul _).sub (hasDerivAt_ndtr u)).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
      rw [interior_Icc] at hu
      have h1 := ((dn u).const_mul (128 / 100)).sub (hasDerivAt_ndtr u)
      have h2 : deriv (fun u => 128 / 100 * nd u - ndtr u) u = 128 / 100 * (-u * nd u) - nd u := h1.deriv
      rw [h2]
      have := mul_nonneg (by linarith only [hu.1] : 0 ≤ 1 + 128 / 100 * u) (nd_pos u).le
      linarith only [this]
    have k := key ⟨h, ht⟩ ⟨by norm_num, le_rfl⟩ ht
    have e1 : ndtr (1 / 40) ≤ 1 / 2 + 1 / √(2 * Real.pi) * (1 / 40) := by
      have := (abs_le.1 (abs_ndtr_sub_ndtr_le (1 / 40) 0)).2
      rw [ndtr_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)] at this
      linarith only [this]
    have e2 : 3199 / 3200 / √(2 * Real.pi) ≤ nd (1 / 40) := by
      refine div_le_div_of_nonneg_right ?_ s0.le
      have := Real.add_one_le_exp (-(1 / 40 : ℝ) ^ 2 / 2)
      linarith only [this]
    have e4 : ndtr (1 / 40) ≤ 128 / 100 * nd (1 / 40) := by
      refine e1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e2 (by norm_num)))
      have e3 : (√(2 * Real.pi) / 2 + 1 / 40) / √(2 * Real.pi) ≤ 128 / 100 * (3199 / 3200) / √(2 * Real.pi) :=
        div_le_div_of_nonneg_right (by linarith only [sqrt2pi.1]) s0.le
      calc _ = (√(2 * Real.pi) / 2 + 1 / 40) / √(2 * Real.pi) := by field_simp
        _ ≤ _ := e3
        _ = _ := by ring
    simp only at k
    linarith only [k, e4]

/-- `Φ` grows by a factor over a step. -/
theorem ndtr_grow {t h : ℝ} (h0 : 0 ≤ h) (ht : t + h ≤ 1 / 40) : ndtr t * (1 + h * (100 / 128)) ≤ ndtr (t + h) := by
  have k := (convex_Icc t (t + h)).mul_sub_le_image_sub_of_le_deriv (f := ndtr) (C := ndtr t * (100 / 128)) (fun u _ => (hasDerivAt_ndtr u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_ndtr u).differentiableAt.differentiableWithinAt) (fun u hu => ?_) t (left_mem_Icc.2 (by linarith only [h0])) (t + h)
    (right_mem_Icc.2 (by linarith only [h0])) (by linarith only [h0])
  · linarith only [k]
  · rw [interior_Icc] at hu
    rw [(hasDerivAt_ndtr u).deriv]
    have h1 : ndtr u ≤ 128 / 100 * nd u := ndtr_le_nd (by linarith only [hu.2, ht])
    have h2 := strictMono_ndtr.monotone hu.1.le
    change _ ≤ nd u
    linarith only [h1, h2]

/-- **`G` near `Φ`, shifted.** -/
theorem shift {G : ℝ → ℝ} {κ y : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 100) (h1 : |G (y - 13 / 10 * κ) - ndtr (y - 13 / 10 * κ)| ≤ κ * ndtr (y - 13 / 10 * κ))
    (h2 : |G (y + 13 / 10 * κ) - ndtr (y + 13 / 10 * κ)| ≤ κ * ndtr (y + 13 / 10 * κ)) (hy : y + 13 / 10 * κ ≤ 1 / 40) :
    G (y - 13 / 10 * κ) ≤ ndtr y ∧ ndtr y ≤ G (y + 13 / 10 * κ) := by
  constructor
  · have g := ndtr_grow (t := y - 13 / 10 * κ) (h := 13 / 10 * κ) (by positivity) (by linarith only [hy, κ0])
    rw [sub_add_cancel] at g
    have k := (abs_le.1 h1).2
    have := mul_nonneg κ0 (ndtr_pos (y - 13 / 10 * κ)).le
    linarith only [g, k, this]
  · have g := ndtr_grow (t := y) (h := 13 / 10 * κ) (by positivity) hy
    have k := (abs_le.1 h2).1
    have g1 := mul_le_mul_of_nonneg_right g (by linarith only [κ1] : 0 ≤ 1 - κ)
    have p := ndtr_pos y
    have : 0 ≤ ndtr y * (κ * (1 / 64 - 65 / 64 * κ)) := mul_nonneg p.le (mul_nonneg κ0 (by linarith only [κ1]))
    linarith only [g1, k, this]

/-- `G` near `Φ` from its derivative and its value in the tail. -/
theorem mass {G g : ℝ → ℝ} {κ τ L R : ℝ} (hd : ∀ y ∈ Icc L R, HasDerivAt G (g y) y) (hb : ∀ y ∈ Icc L R, |g y - nd y| ≤ κ * nd y) (κ0 : 0 ≤ κ)
    (G0 : 0 ≤ G L) (G1 : G L ≤ τ) (L1 : ndtr L ≤ τ) {y : ℝ} (hy : y ∈ Icc L R) : |G y - ndtr y| ≤ κ * ndtr y + τ := by
  have k := sub_le_of_deriv (f := fun y => G y - ndtr y) (g := fun y => κ * ndtr y) (f' := fun y => g y - nd y) (g' := fun y => κ * nd y)
    (fun u hu => ((hd u hu).sub (hasDerivAt_ndtr u)).continuousAt.continuousWithinAt)
    (fun u _ => ((hasDerivAt_ndtr u).const_mul κ).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).sub (hasDerivAt_ndtr u)) (fun u _ => (hasDerivAt_ndtr u).const_mul κ)
    (fun u hu => hb u (Ioo_subset_Icc_self hu)) hy
  have k2 := abs_sub_abs_le_abs_sub (G y - ndtr y) (G L - ndtr L)
  have p := ndtr_pos L
  have k3 : |G L - ndtr L| ≤ τ := by rw [abs_le]; constructor <;> linarith only [G0, G1, L1, p]
  have := mul_nonneg κ0 p.le
  linarith only [k, k2, k3, this]

/-- The tail beyond `33/2` against `Φ` at `-57/4`. -/
theorem tail_small {y : ℝ} (hy : -(57 / 4) ≤ y) : 11 * Real.exp (-(33 / 2) ^ 2 / 2) ≤ 1 / 2 ^ 38 * ndtr y := by
  have s0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have h1 := (convex_Icc (-(229 / 16) : ℝ) (-(57 / 4))).mul_sub_le_image_sub_of_le_deriv (f := ndtr) (C := nd (-(229 / 16)))
    (fun u _ => (hasDerivAt_ndtr u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_ndtr u).differentiableAt.differentiableWithinAt) (fun u hu => ?_) _ (left_mem_Icc.2 (by norm_num)) _
    (right_mem_Icc.2 (by norm_num)) (by norm_num)
  · have h2 := strictMono_ndtr.monotone hy
    have h3 := ndtr_pos (-(229 / 16))
    have h4 : 1 / 16 * nd (-(229 / 16)) ≤ ndtr y := by linarith only [h1, h2, h3]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h5 : Real.exp (-(229 / 16 : ℝ) ^ 2 / 2) / (25067 / 10000) ≤ nd (-(229 / 16)) := by
      unfold nd
      rw [neg_sq]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le s0 sqrt2pi.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by norm_num)) (by positivity))
    have h6 : Real.exp (-(33 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-(229 / 16 : ℝ) ^ 2 / 2) * Real.exp (-33) := by
      rw [← Real.exp_add, Real.exp_le_exp]; norm_num
    have h7 : Real.exp (-33) ≤ 1 / 2 ^ 47 := by
      have : (2.7182818283 : ℝ) ^ 33 ≤ Real.exp 33 := by
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 33
        rwa [← Real.exp_nat_mul, show ((33 : ℕ) : ℝ) * 1 = 33 by norm_num] at this
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ this)
      norm_num
    have e0 := Real.exp_pos (-(229 / 16 : ℝ) ^ 2 / 2)
    have h8 := mul_le_mul_of_nonneg_left h7 e0.le
    refine (mul_le_mul_of_nonneg_left (h6.trans h8) (by norm_num)).trans ?_
    generalize Real.exp (-(229 / 16 : ℝ) ^ 2 / 2) = E at e0
    have : E * (11 / 2 ^ 47) ≤ E * (1 / 2 ^ 38 * (1 / 16 * (10000 / 25067))) := mul_le_mul_of_nonneg_left (by norm_num) e0.le
    calc _ = E * (11 / 2 ^ 47) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · rw [interior_Icc] at hu
    rw [(hasDerivAt_ndtr u).deriv]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) s0.le
    have := mul_self_le_mul_self (by linarith only [hu.2] : 0 ≤ -u) (by linarith only [hu.1] : -u ≤ 229 / 16)
    linarith only [this]

/-- A function with `f' ≤ β·f` over a step. -/
theorem exp_step {f f' : ℝ → ℝ} {β p q : ℝ} (hpq : p ≤ q) (hd : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc p q, f' t ≤ β * f t) :
    f q ≤ f p * Real.exp (β * (q - p)) := by
  have d : ∀ t ∈ Icc p q, HasDerivAt (fun t => f t * Real.exp (-(β * t))) ((f' t - β * f t) * Real.exp (-(β * t))) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => -(β * t)) (-β) t := ((hasDerivAt_id t).const_mul β).neg.congr_deriv (by simp)
    exact ((hd t ht).mul h1.exp).congr_deriv (by ring)
  have key : AntitoneOn (fun t => f t * Real.exp (-(β * t))) (Icc p q) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d u (interior_subset hu)).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [(d u (interior_subset hu)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hb u (interior_subset hu)]) (Real.exp_pos _).le
  have k := key (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  simp only at k
  have k2 := mul_le_mul_of_nonneg_right k (Real.exp_pos (β * q)).le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at k2
  rwa [mul_sub, sub_eq_neg_add]

end Mathri.Special.GammaIncInv
