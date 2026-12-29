/-
`K_v` from `x = 2` on for small `v`, without a transcendental function of `v`: `√(π/2)·e^(-x)/√x·T(2/x, 4v²)` (`mT`). Bessel's equation is
`4z²·T_zz + (8z + 16)·T_z - (ω - 1)·T = 0` in `z = 2/x`, `ω = 4v²` (`mL`). If that is `ε` in place of 0, `T(0, ·) = 1` and `T ≥ 9/10`,
the relative error at `x` is at most `ε/(6x)` (`mid_err`).
-/
module

public import Mathri.Special.BesselV.Wron
public import Mathri.Special.BesselV.Dv
import Mathri.Special.BesselV.Barrier
import Mathri.Special.BesselV.Lim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Set Filter Topology

/-- `4z²·T_zz + (8z + 16)·T_z - (ω - 1)·T`. -/
def mL (M : List (List ℤ)) : List (List ℤ) :=
  force2 (dA M) fun D => add2 (mul2 [[], [], [4]] (dA D)) (add2 (mul2 [[16], [8]] D) (mul2 [[1, -1]] M))

variable {v x : ℝ}

/-- `√(π/2)·e^(-x)/√x`. -/
noncomputable def gK (x : ℝ) : ℝ := √(Real.pi / 2) * (Real.exp (-x) / √x)

theorem gK_pos (hx : 0 < x) : 0 < gK x :=
  mul_pos (Real.sqrt_pos.2 (half_pos Real.pi_pos)) (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 hx))

private theorem gK_has (hx : 0 < x) : HasDerivAt gK (gK x * (-(x + 1 / 2) / x)) x := by
  have h1 := Real.sqrt_pos.2 hx
  have h2 := Real.mul_self_sqrt hx.le
  refine (((hasDerivAt_id x).neg.exp.div ((hasDerivAt_id x).sqrt hx.ne') h1.ne').const_mul (√(Real.pi / 2))).congr_deriv ?_
  rw [gK]
  simp only [Pi.neg_apply, id]
  rw [Real.sq_sqrt hx.le]
  generalize √x = r at *
  rw [← h2]
  field_simp
  ring

/-- `√(π/2)·e^(-x)/√x·T(2/x, 4v²)`. -/
noncomputable def mT (M : List (List ℤ)) (v x : ℝ) : ℝ := gK x * ev2 (2 / x) (4 * v ^ 2) M

private noncomputable def mD (M : List (List ℤ)) (v x : ℝ) : ℝ :=
  gK x * (-(x + 1 / 2) * ev2 (2 / x) (4 * v ^ 2) M - 2 / x * ev2 (2 / x) (4 * v ^ 2) (dA M))

private theorem z_has (hx : 0 < x) : HasDerivAt (fun x : ℝ => 2 / x) (-(2 / x ^ 2)) x :=
  ((hasDerivAt_inv hx.ne').const_mul 2).congr_deriv (by ring) |>.congr_of_eventuallyEq (.of_forall fun y => div_eq_mul_inv 2 y)

private theorem ev_has (M : List (List ℤ)) (v : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x => ev2 (2 / x) (4 * v ^ 2) M) (ev2 (2 / x) (4 * v ^ 2) (dA M) * -(2 / x ^ 2)) x :=
  (dA_has (2 / x) (4 * v ^ 2) M).comp x (z_has hx)

private theorem mT_has (M : List (List ℤ)) (v : ℝ) (hx : 0 < x) : HasDerivAt (mT M v) (mD M v x / x) x := by
  refine ((gK_has hx).mul (ev_has M v hx)).congr_deriv ?_
  rw [mD]; field_simp; ring

private theorem mD_has (M : List (List ℤ)) (v : ℝ) (hx : 0 < x) : HasDerivAt (mD M v)
    ((x ^ 2 + v ^ 2) / x * mT M v x + gK x * ev2 (2 / x) (4 * v ^ 2) (mL M) / (4 * x)) x := by
  have a := ((((hasDerivAt_id x).add_const (1 / 2)).neg).mul (ev_has M v hx)).sub ((z_has hx).mul (ev_has (dA M) v hx))
  refine ((gK_has hx).mul a).congr_deriv ?_
  simp only [mL, force2_eq, add2_ev, mul2_ev, mT, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, id]
  simp only [ev2, ev1]
  push_cast
  generalize ev2 (2 / x) (4 * v ^ 2) (dA (dA M)) = T₂
  generalize ev2 (2 / x) (4 * v ^ 2) (dA M) = T₁
  generalize ev2 (2 / x) (4 * v ^ 2) M = T₀
  field_simp
  ring

private theorem gK_zero : Tendsto gK atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop Real.tendsto_sqrt_atTop).const_mul √(Real.pi / 2)
  rwa [mul_zero] at h

private theorem z_inf : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id

private theorem T_inf (M : List (List ℤ)) (v : ℝ) : Tendsto (fun x => ev2 (2 / x) (4 * v ^ 2) M) atTop (𝓝 (ev2 0 (4 * v ^ 2) M)) :=
  ev2_lim z_inf tendsto_const_nhds M

private theorem wr_inf (M : List (List ℤ)) (v : ℝ) : Tendsto (fun x => mD M v x * kV v x - mT M v x * kD v x) atTop (𝓝 0) := by
  have k0 := kV_zero v 0
  have k1 := kV_zero v 1
  have k2 := kV_zero (v + 1) 1
  simp only [pow_zero, pow_one, one_mul] at k0 k1 k2
  have T := T_inf M v
  have a := (((k1.add (k0.const_mul (1 / 2))).neg.mul T).sub ((z_inf.mul (T_inf (dA M) v)).mul k0)).sub (T.mul ((k0.const_mul v).sub k2))
  have h := gK_zero.mul a
  rw [zero_mul] at h
  exact h.congr fun x => by rw [mD, mT, kD]; ring

/-- **The error from `x = 2` on.** -/
theorem mid_err {M : List (List ℤ)} {S ε : ℝ} (hv : 0 ≤ v) (S0 : 0 < S) (ε1 : ε ≤ 1) (h0 : ev2 0 (4 * v ^ 2) M = S)
    (hC : ∀ z, 0 ≤ z → z ≤ 1 → |ev2 z (4 * v ^ 2) (mL M)| ≤ ε * S) (hT : ∀ z, 0 ≤ z → z ≤ 1 → 9 / 10 * S ≤ ev2 z (4 * v ^ 2) M)
    (hx : 2 ≤ x) : |mT M v x / S - kV v x| ≤ ε / (6 * x) * kV v x := by
  have pos : ∀ {y : ℝ}, 2 ≤ y → 0 < y := fun h => two_pos.trans_le h
  have zz : ∀ {y : ℝ}, 2 ≤ y → 0 ≤ 2 / y ∧ 2 / y ≤ 1 := fun h => ⟨(div_pos two_pos (pos h)).le, (div_le_one (pos h)).2 h⟩
  have ε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0 le_rfl zero_le_one)) S0
  have qd : ∀ y ∈ Ici (2 : ℝ), HasDerivAt (fun x => mT M v x / S / kV v x) ((mD M v y * kV v y - mT M v y * kD v y) / S / (y * kV v y ^ 2)) y :=
    fun y hy => by
      have hy0 := pos hy
      have k0 := (kV_pos v hy0).ne'
      refine (((mT_has M v hy0).div_const S).div (kV_hasD v hy0) k0).congr_deriv ?_
      field_simp
  have lq : Tendsto (fun x => mT M v x / S / kV v x) atTop (𝓝 1) := by
    have p0 := (Real.sqrt_pos.2 (half_pos Real.pi_pos)).ne'
    have := (((T_inf M v).div_const S).const_mul √(Real.pi / 2)).div (kV_inf v) p0
    rw [h0, div_self S0.ne', mul_one, div_self p0] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h1 := Real.sqrt_pos.2 hx
    have := Real.exp_pos x
    have := kV_pos v hx
    simp only [Pi.div_apply, mT, gK, Real.exp_neg]
    field_simp
  have key := near_one (S := Ici 2) (fun x hx y hy => le_trans hx hy) (q := fun x => mT M v x / S / kV v x) (H := fun x => 1 / x)
    (w := fun x => 1 / x ^ 2) (ε := ε / (36 / 5)) (M := 1 / 2) (by positivity) qd (fun y hy => by
      simpa [one_div] using hasDerivAt_inv (pos hy).ne') lq (tendsto_const_nhds.div_atTop tendsto_id)
    (fun y hy => one_div_le_one_div_of_le two_pos hy) (fun y hy => (one_div_pos.2 (pos hy)).le) (by linarith only [ε1])
    (bdd_Ici (fun y hy => (qd y hy).continuousAt.continuousWithinAt) lq) (fun Q Q0 hQ y hy => ?_) hx
  · have hx0 := pos hx
    have k0 := kV_pos v hx0
    have h := mul_le_mul_of_nonneg_right key k0.le
    have e2 : mT M v x / S - kV v x = (mT M v x / S / kV v x - 1) * kV v x := by field_simp
    rw [e2, abs_mul, abs_of_pos k0]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ k0.le)
    rw [div_le_iff₀ (by linarith only [ε1])]
    have h3 : ε / (6 * x) * (1 - ε / (36 / 5) * (1 / 2)) - ε / (36 / 5) * (1 / x) = ε / x * (1 / 36 - ε / (432 / 5)) := by field_simp; ring
    have h4 : 0 ≤ ε / x * (1 / 36 - ε / (432 / 5)) := mul_nonneg (div_nonneg ε0 hx0.le) (by linarith only [ε1])
    linarith only [h3, h4]
  · have hy0 := pos hy
    have k0 := kV_pos v hy0
    have b := barI (x₀ := y) (P := fun x => (mD M v x * kV v x - mT M v x * kD v x) / S) (W := fun x => Q * (ε / (36 / 5)) * (kV v x ^ 2 * (1 / x)))
      (fun t ht => ((((mD_has M v (pos (le_trans hy ht))).mul (kV_hasD v (pos (le_trans hy ht)))).sub
        ((mT_has M v (pos (le_trans hy ht))).mul (kD_has v (pos (le_trans hy ht))))).div_const S))
      (fun t ht => (((kV_hasD v (pos (le_trans hy ht))).pow 2).mul (by
        simpa [one_div] using hasDerivAt_inv (pos (le_trans hy ht)).ne' : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t)).const_mul _)
      (fun t ht => ?_) (by simpa using (wr_inf M v).div_const S) ?_ le_rfl
    · rw [abs_div, abs_of_pos (mul_pos hy0 (pow_pos k0 2)), div_le_iff₀ (mul_pos hy0 (pow_pos k0 2))]
      refine b.trans (le_of_eq ?_)
      field_simp
    · have ht' : 2 ≤ t := le_trans hy ht
      have t0 := pos ht'
      have kt := kV_pos v t0
      have g0 := gK_pos t0
      have hq := (div_le_iff₀ kt).1 (hQ t ht')
      have c1 := hC _ (zz ht').1 (zz ht').2
      have c2 := hT _ (zz ht').1 (zz ht').2
      have kd := kD_le hv t0
      have rt : t ≤ √(t ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg v))
      have g1 : gK t ≤ 10 / 9 * (Q * kV v t) := by
        have : gK t * (9 / 10) ≤ mT M v t / S := by
          rw [mT, le_div_iff₀ S0]; linarith only [mul_le_mul_of_nonneg_left c2 g0.le]
        linarith only [this, hq]
      have e1 : ((t ^ 2 + v ^ 2) / t * mT M v t + gK t * ev2 (2 / t) (4 * v ^ 2) (mL M) / (4 * t)) * kV v t + mD M v t * (kD v t / t) -
          (mD M v t / t * kD v t + mT M v t * ((t ^ 2 + v ^ 2) / t * kV v t)) =
          gK t * (kV v t / (4 * t)) * ev2 (2 / t) (4 * v ^ 2) (mL M) := by ring
      rw [e1, abs_div, abs_of_pos S0, abs_mul, abs_of_pos (by positivity : 0 < gK t * (kV v t / (4 * t)))]
      have h1 : gK t * (kV v t / (4 * t)) * |ev2 (2 / t) (4 * v ^ 2) (mL M)| / S ≤ 10 / 9 * (Q * kV v t) * (kV v t / (4 * t)) * ε := by
        rw [div_le_iff₀ S0]
        calc _ ≤ gK t * (kV v t / (4 * t)) * (ε * S) := mul_le_mul_of_nonneg_left c1 (by positivity)
          _ ≤ 10 / 9 * (Q * kV v t) * (kV v t / (4 * t)) * (ε * S) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g1 (by positivity)) (by positivity)
          _ = _ := by ring
      refine h1.trans ?_
      have h2 : t * kV v t ≤ -kD v t := (mul_le_mul_of_nonneg_right rt kt.le).trans (by linarith only [kd])
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Q * (ε / (36 / 5)) * (2 * kV v t / t ^ 2))
      have h4 : 0 ≤ Q * (ε / (36 / 5)) * (kV v t ^ 2 / t ^ 2) := by positivity
      have e2 : 10 / 9 * (Q * kV v t) * (kV v t / (4 * t)) * ε = Q * (ε / (36 / 5)) * (2 * kV v t / t ^ 2) * (t * kV v t) := by field_simp; ring
      rw [e2]
      refine h3.trans (le_of_sub_nonneg (h4.trans (le_of_eq ?_)))
      push_cast
      simp only [Pi.pow_apply]
      field_simp
      ring
    · have k1 := kV_zero v 0
      simp only [pow_zero, one_mul] at k1
      have := ((k1.pow 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).const_mul (Q * (ε / (36 / 5)))
      simpa using this

end Mathri.Special.BesselV
