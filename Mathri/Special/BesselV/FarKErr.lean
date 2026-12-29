/-
The error of `kT M v x/T(0, 0)` against `K_v x`, from the residual polynomial: if `N·|kL M| ≤ kW M` at the points of `y ≥ x₀`, where
`x₀ ≥ 2` or `v ≥ 4`, the relative error at `x` is at most `(h+s)/(N - (h₀+s₀))` (`kT_err`). The barrier is `w = c·(h + s(1-s)c) = -x·(h+s)'`,
which needs `2√(x²+v²) ≥ R + 2p²` (`root_ge`) and `-x·K_v'/K_v ≥ √(x²+v²)`.
-/
module

public import Mathri.Special.BesselV.FarKFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Set Filter Topology

variable {v x : ℝ}

private theorem ineq2 {R p : ℝ} (h2 : 2 ≤ R) (h : (R * p) ^ 2 ≤ R ^ 2 - 4) : (R + 2 * p ^ 2) ^ 2 ≤ 4 * (R ^ 2 - p * R) := by
  have hR : 0 < R := by linarith only [h2]
  have a : p ^ 2 ≤ 1 := by nlinarith only [h, hR]
  have b : p ≤ (1 + p ^ 2) / 2 := by linarith only [sq_nonneg (p - 1)]
  have c1 : R * p ^ 2 ≤ R - 4 / R := by rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hR]; field_simp; linarith only [h]
  have c2 := mul_le_mul_of_nonneg_left b hR.le
  have d : p ^ 2 * p ^ 2 ≤ 1 := by rw [← sq]; exact pow_le_one₀ (sq_nonneg p) a
  have e : 0 ≤ 3 * R ^ 2 - 8 * R + 24 / R - 4 := by
    have : 3 * R ^ 2 - 8 * R + 24 / R - 4 = ((R - 2) * (3 * (R * (R - 2)) + 4 * (R - 2)) + 8) / R := by field_simp; ring
    rw [this]
    have := sub_nonneg.2 h2
    positivity
  have f : 24 / R = 6 * (4 / R) := by ring
  rw [f] at e
  linarith only [c1, c2, d, e]

private theorem ineq4 {R p : ℝ} (h2 : 9 / 2 ≤ R) (h0 : 0 ≤ p) (h : p ≤ 1) : (R + 2 * p ^ 2) ^ 2 ≤ 4 * (R ^ 2 - p * R) := by
  have hR : 0 < R := by linarith only [h2]
  have a : p ^ 2 ≤ 1 := pow_le_one₀ h0 h
  have b := mul_le_mul_of_nonneg_left a hR.le
  have c := mul_le_mul_of_nonneg_left h hR.le
  have d : p ^ 2 * p ^ 2 ≤ 1 := by rw [← sq]; exact pow_le_one₀ (sq_nonneg p) a
  have e := mul_le_mul_of_nonneg_left h2 hR.le
  linarith only [b, c, d, e, h2]

theorem root_ge (hv : 0 ≤ v) (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) : aR v x + 2 * aP v x ^ 2 ≤ 2 * √(x ^ 2 + v ^ 2) := by
  have hR := aR_pos v hx
  have hP := aP_pos hv hx
  have hs := aR_sq v x
  have hb := v_eq v hx
  have k : (aR v x + 2 * aP v x ^ 2) ^ 2 ≤ 4 * (aR v x ^ 2 - aP v x * aR v x) := by
    rcases h with h | h
    · refine ineq2 (h.trans (x_le_aR v x)) ?_
      rw [show aR v x * aP v x = v + 1 / 2 by linarith only [hb]]
      have := mul_self_le_mul_self two_pos.le h
      linarith only [this, hs]
    · exact ineq4 (by linarith only [b_lt_aR v hx, h]) hP.le (aP_lt v hx).le
  have k2 := Real.le_sqrt_of_sq_le k
  have e : 4 * (aR v x ^ 2 - aP v x * aR v x) ≤ 2 ^ 2 * (x ^ 2 + v ^ 2) := by linarith only [hs, hb]
  have k3 := Real.sqrt_le_sqrt e
  rw [Real.sqrt_mul (x := 2 ^ 2) (by norm_num), Real.sqrt_sq two_pos.le] at k3
  exact k2.trans k3

/-- `h + s(1-s)c`. -/
noncomputable def kM (v x : ℝ) : ℝ := aH v x + aS v x * (1 - aS v x) * aC v x

theorem kM_pos (hv : 0 ≤ v) (hx : 0 < x) : 0 < kM v x :=
  add_pos_of_pos_of_nonneg (aH_pos hv hx) (mul_nonneg (mul_nonneg (aS_pos v hx).le (sub_pos.2 (aS_lt v hx)).le) (aC_pos v hx).le)

private theorem hs_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x => aH v x + aS v x) (-(aC v x * kM v x / x)) x :=
  ((aH_has v hx).add (aS_has v hx)).congr_deriv (by rw [kM]; ring)

private theorem w_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x => aC v x * kM v x)
    (aC v x * (aP v x ^ 2 * kM v x - aH v x * aC v x - aS v x * (1 - aS v x) * (1 - 2 * aS v x) * aC v x ^ 3
      + aS v x * (1 - aS v x) * aC v x * aP v x ^ 2) / x) x := by
  refine ((aC_has v hx).mul ((aH_has v hx).add (((aS_has v hx).mul ((aS_has v hx).const_sub 1)).mul (aC_has v hx)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, kM]; ring

/-- **The error of the approximation of `K_v`.** -/
theorem kT_err {M : List (List ℤ)} {N x₀ : ℝ} (hv : 0 ≤ v) (h0 : 0 < x₀) (hr : 2 ≤ x₀ ∨ 4 ≤ v) (hs : ∀ y, x₀ ≤ y → aS v y ≤ 1 / 2)
    (hD : 0 < ev2 0 0 M) (hN : aH v x₀ + aS v x₀ < N)
    (hC : ∀ y, x₀ ≤ y → |N * ev2 (3 * aS v y) (aH v y) (kL M)| ≤ ev2 (3 * aS v y) (aH v y) (kW M)) (hx : x₀ ≤ x) :
    |kT M v x / ev2 0 0 M - kV v x| ≤ (aH v x + aS v x) / (N - (aH v x₀ + aS v x₀)) * kV v x := by
  set D := ev2 0 0 M with hDD
  have pos : ∀ {y}, x₀ ≤ y → 0 < y := fun h => h0.trans_le h
  have N0 : 0 < N := (add_pos (aH_pos hv h0) (aS_pos v h0)).trans hN
  have aH0 : ∀ y, x₀ ≤ y → 0 ≤ aH v y + aS v y := fun y hy => (add_pos (aH_pos hv (pos hy)) (aS_pos v (pos hy))).le
  -- `T ≥ 0`
  have T0 : ∀ y, x₀ ≤ y → 0 ≤ kP M v y := fun y hy => by
    have hy0 := pos hy
    have h1 := (abs_nonneg _).trans (hC y hy)
    rw [kW_ev (s := aS v y) rfl (aC_eq v hy0) M] at h1
    have h2 := kM_pos hv hy0
    have h3 := sub_pos.2 (aS_lt v hy0)
    rw [kM] at h2
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 (by positivity)) (mul_pos h3 h2)
  have z0 : ∀ y, x₀ ≤ y → 0 ≤ kT M v y := fun y hy => mul_nonneg (kF_pos v (pos hy)).le (T0 y hy)
  -- the residual
  have rho : ∀ y, x₀ ≤ y → |kF v y * aC v y * (ev2 (3 * aS v y) (aH v y) (kL M) / (27 * (1 + aH v y ^ 2) ^ 3 * aS v y))| ≤
      kT M v y * y * kM v y / N := fun y hy => by
    have hy0 := pos hy
    have h1 := hC y hy
    rw [kW_ev (s := aS v y) rfl (aC_eq v hy0) M, abs_mul, abs_of_pos N0] at h1
    have f0 := kF_pos v hy0
    have c0 := aC_pos v hy0
    have s0 := aS_pos v hy0
    have hu : 0 < 27 * (1 + aH v y ^ 2) ^ 3 := by positivity
    rw [abs_mul, abs_of_pos (mul_pos f0 c0), abs_div, abs_of_pos (mul_pos hu s0), le_div_iff₀ N0]
    have e : kT M v y * y * kM v y = kF v y * aC v y * (27 * (1 + aH v y ^ 2) ^ 3 * ((1 - aS v y) * kM v y * kP M v y) /
        (27 * (1 + aH v y ^ 2) ^ 3 * aS v y)) := by
      have a1 : kT M v y * y * kM v y = kF v y * kP M v y * (aC v y * aR v y) * kM v y := by rw [← x_eq v hy0, kT]
      rw [a1, ← aS_mul v hy0]; field_simp
    rw [e, mul_assoc (kF v y * aC v y)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos f0 c0).le
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hu s0).le
    rw [kM, kP]; linarith only [h1]
  have qd : ∀ y ∈ Ici x₀, HasDerivAt (fun x => kT M v x / D / kV v x) ((kTD M v y * kV v y - kT M v y * kD v y) / D / (y * kV v y ^ 2)) y :=
    fun y hy => by
      have hy0 := pos hy
      have k0 := (kV_pos v hy0).ne'
      refine (((kT_has M hv hy0).div_const D).div (kV_hasD v hy0) k0).congr_deriv ?_
      field_simp
  have lq : Tendsto (fun x => kT M v x / D / kV v x) atTop (𝓝 1) := by
    have p0 := (Real.sqrt_pos.2 (half_pos Real.pi_pos)).ne'
    have := ((kF_inf v).mul ((kP_inf M v).div_const D)).div (kV_inf v) p0
    rw [div_self hD.ne', mul_one, div_self p0] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := Real.sqrt_pos.2 hx
    have := Real.exp_pos x
    have := kV_pos v hx
    simp only [Pi.div_apply, kT]
    field_simp
  have key := near_one (S := Ici x₀) (fun x hx y hy => le_trans hx hy) (q := fun x => kT M v x / D / kV v x) (H := fun x => aH v x + aS v x)
    (w := fun x => aC v x * kM v x / x) (ε := 1 / N) (M := aH v x₀ + aS v x₀) (by positivity) qd (fun y hy => hs_has v (pos hy)) lq
    (by simpa using (aH_inf v).add (aS_inf v)) (fun y hy => ?_) aH0 (by rw [one_div_mul_eq_div]; exact (div_lt_one N0).2 hN)
    (bdd_Ici (fun y hy => (qd y hy).continuousAt.continuousWithinAt) lq) (fun Q Q0 hQ y hy => ?_) hx
  · have hx0 := pos hx
    have k0 := kV_pos v hx0
    have hm : 0 < N - (aH v x₀ + aS v x₀) := sub_pos.2 hN
    have e : 1 / N * (aH v x + aS v x) / (1 - 1 / N * (aH v x₀ + aS v x₀)) = (aH v x + aS v x) / (N - (aH v x₀ + aS v x₀)) := by
      field_simp
    rw [e] at key
    have h := mul_le_mul_of_nonneg_right key k0.le
    have e2 : kT M v x / D - kV v x = (kT M v x / D / kV v x - 1) * kV v x := by field_simp
    rwa [e2, abs_mul, abs_of_pos k0]
  · have a : AntitoneOn (fun x => aH v x + aS v x) (Ici x₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀) (fun z hz => (hs_has v (pos hz)).continuousAt.continuousWithinAt)
        (fun z hz => (hs_has v (pos (interior_subset hz))).hasDerivWithinAt) fun z hz => by
          have hz0 := pos (interior_subset hz)
          exact neg_nonpos.2 (div_nonneg (mul_pos (aC_pos v hz0) (kM_pos hv hz0)).le hz0.le)
    exact a self_mem_Ici hy hy
  · have hy0 := pos hy
    have k0 := kV_pos v hy0
    have b := barI (x₀ := y) (P := fun x => (kTD M v x * kV v x - kT M v x * kD v x) / D) (W := fun x => Q / N * (aC v x * kM v x * kV v x ^ 2))
      (fun t ht => ((((kTD_has M hv (pos (le_trans hy ht))).mul (kV_hasD v (pos (le_trans hy ht)))).sub
        ((kT_has M hv (pos (le_trans hy ht))).mul (kD_has v (pos (le_trans hy ht))))).div_const D))
      (fun t ht => ((w_has v (pos (le_trans hy ht))).mul ((kV_hasD v (pos (le_trans hy ht))).pow 2)).const_mul (Q / N)) (fun t ht => ?_) ?_ ?_ le_rfl
    · rw [abs_div, abs_of_pos (mul_pos hy0 (pow_pos k0 2)), div_le_iff₀ (mul_pos hy0 (pow_pos k0 2))]
      refine b.trans (le_of_eq ?_)
      field_simp
    · have ht' : x₀ ≤ t := le_trans hy ht
      have t0 := pos ht'
      have kt := kV_pos v t0
      have r := rho t ht'
      have hq := hQ t ht'
      have m0 := kM_pos hv t0
      have c0 := aC_pos v t0
      have s0 := aS_pos v t0
      have s1 := hs t ht'
      have h1 := aH_pos hv t0
      have rt := root_ge hv t0 (hr.imp (fun h => h.trans ht') id)
      have kd := kD_le hv t0
      have xe := x_eq v t0
      have hss : 0 ≤ aS v t * (1 - aS v t) := mul_nonneg s0.le (by linarith only [s1])
      set X := aP v t ^ 2 * kM v t - aH v t * aC v t - aS v t * (1 - aS v t) * (1 - 2 * aS v t) * aC v t ^ 3
        + aS v t * (1 - aS v t) * aC v t * aP v t ^ 2 with hX
      have hX2 : X ≤ 2 * aP v t ^ 2 * kM v t := by
        have a1 := mul_nonneg h1.le c0.le
        have a2 : 0 ≤ aS v t * (1 - aS v t) * (1 - 2 * aS v t) * aC v t ^ 3 := mul_nonneg (mul_nonneg hss (by linarith only [s1])) (pow_pos c0 3).le
        have a3 := mul_nonneg h1.le (sq_nonneg (aP v t))
        have a4 : 2 * aP v t ^ 2 * kM v t = aP v t ^ 2 * kM v t + aH v t * aP v t ^ 2 + aS v t * (1 - aS v t) * aC v t * aP v t ^ 2 := by
          rw [kM]; ring
        linarith only [a1, a2, a3, a4, hX]
      have goal : t * kM v t * kV v t ^ 2 ≤ -(aC v t * X * kV v t ^ 2 + 2 * (aC v t * kM v t) * kV v t * kD v t) := by
        have b1 := mul_le_mul_of_nonneg_left kd (mul_pos (mul_pos c0 m0) kt).le
        have b2 := mul_le_mul_of_nonneg_left rt (mul_pos (mul_pos c0 m0) (pow_pos kt 2)).le
        have b3 := mul_le_mul_of_nonneg_left hX2 (mul_pos c0 (pow_pos kt 2)).le
        have b4 : t * kM v t * kV v t ^ 2 = aC v t * kM v t * kV v t ^ 2 * aR v t := by
          calc _ = aC v t * aR v t * kM v t * kV v t ^ 2 := by rw [← xe]
            _ = _ := by ring
        linarith only [b1, b2, b3, b4]
      have hz : kT M v t / D ≤ Q * kV v t := (div_le_iff₀ kt).1 hq
      have e1 : ((t ^ 2 + v ^ 2) / t * kT M v t
          + kF v t * aC v t * (ev2 (3 * aS v t) (aH v t) (kL M) / (27 * (1 + aH v t ^ 2) ^ 3 * aS v t)) / t) * kV v t
          + kTD M v t * (kD v t / t) - (kTD M v t / t * kD v t + kT M v t * ((t ^ 2 + v ^ 2) / t * kV v t)) =
          kF v t * aC v t * (ev2 (3 * aS v t) (aH v t) (kL M) / (27 * (1 + aH v t ^ 2) ^ 3 * aS v t)) * (kV v t / t) := by ring
      rw [e1, abs_div, abs_of_pos hD, abs_mul, abs_of_pos (div_pos kt t0)]
      calc _ ≤ kT M v t * t * kM v t / N * (kV v t / t) / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r (div_pos kt t0).le) hD.le
        _ = kT M v t / D * (kM v t * kV v t / N) := by field_simp
        _ ≤ Q * kV v t * (kM v t * kV v t / N) := mul_le_mul_of_nonneg_right hz (by positivity)
        _ = Q / N / t * (t * kM v t * kV v t ^ 2) := by field_simp
        _ ≤ Q / N / t * -(aC v t * X * kV v t ^ 2 + 2 * (aC v t * kM v t) * kV v t * kD v t) :=
            mul_le_mul_of_nonneg_left goal (by positivity)
        _ = _ := by simp only [Pi.pow_apply]; push_cast; ring
    · simpa using (kWr_inf M v).div_const D
    · have k1 := kV_zero v 0
      simp only [pow_zero, one_mul] at k1
      have := (((aC_inf v).mul ((aH_inf v).add (((aS_inf v).mul ((aS_inf v).const_sub 1)).mul (aC_inf v)))).mul (k1.pow 2)).const_mul (Q / N)
      simpa [kM] using this

end Mathri.Special.BesselV
