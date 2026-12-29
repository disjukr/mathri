/-
The approximation `kT M v x = √(π/(2R))·e^(-E)·T(3s, h)` of `K_v x` by a polynomial `T = ev2 · · M`: its derivative (`kTD`), and the
residual of Bessel's equation, which is `√(π/(2R))·e^(-E)·c·kL/(27(1+h²)³s)` (`kTD_has`).
-/
module

public import Mathri.Special.BesselV.FarK
public import Mathri.Special.BesselV.Pre
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Set Filter Topology

variable {v x : ℝ}

/-- `√(π/(2R))·e^(-E)`. -/
noncomputable def kF (v x : ℝ) : ℝ := √(Real.pi / 2) * (Real.exp (-aE v x) / √(aR v x))

theorem kF_pos (v : ℝ) (hx : 0 < x) : 0 < kF v x :=
  mul_pos (Real.sqrt_pos.2 (half_pos Real.pi_pos)) (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (aR_pos v hx)))

theorem kF_has (hv : 0 ≤ v) (hx : 0 < x) :
    HasDerivAt (kF v) (kF v x * (-(aR v x - aP v x / 2) - aC v x ^ 2 / 2) / x) x := by
  have h0 := aR_pos v hx
  have h1 := Real.sqrt_pos.2 h0
  have h2 := Real.mul_self_sqrt h0.le
  refine (((aE_has hv hx).neg.exp.div ((aR_has v hx).sqrt h0.ne') h1.ne').const_mul (√(Real.pi / 2))).congr_deriv ?_
  rw [kF]
  simp only [Pi.neg_apply]
  rw [Real.sq_sqrt h0.le]
  generalize √(aR v x) = r at *
  rw [← h2]
  field_simp

/-- `T(3s, h)`. -/
noncomputable def kP (M : List (List ℤ)) (v x : ℝ) : ℝ := ev2 (3 * aS v x) (aH v x) M

/-- `D = (1-s)c·a∂T/∂a + h∂T/∂h`. -/
noncomputable def kDD (M : List (List ℤ)) (v x : ℝ) : ℝ := (1 - aS v x) * aC v x * kP (tA M) v x + kP (tB M) v x

theorem kP_has (M : List (List ℤ)) (v : ℝ) (hx : 0 < x) : HasDerivAt (kP M v) (-(aC v x * kDD M v x) / x) x := by
  have h1 : HasDerivAt (fun x => 3 * aS v x) (3 * aS v x * (-((1 - aS v x) * aC v x ^ 2) / x)) x :=
    ((aS_has v hx).const_mul 3).congr_deriv (by ring)
  refine (ev2_has h1 (aH_has v hx) M).congr_deriv ?_
  rw [kDD, kP, kP]; ring

/-- `√(π/(2R))·e^(-E)·T(3s, h)`. -/
noncomputable def kT (M : List (List ℤ)) (v x : ℝ) : ℝ := kF v x * kP M v x

/-- `x·(kT)'`. -/
noncomputable def kTD (M : List (List ℤ)) (v x : ℝ) : ℝ :=
  kF v x * ((-(aR v x - aP v x / 2) - aC v x ^ 2 / 2) * kP M v x - aC v x * kDD M v x)

theorem kT_has (M : List (List ℤ)) (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (kT M v) (kTD M v x / x) x := by
  refine ((kF_has hv hx).mul (kP_has M v hx)).congr_deriv ?_
  rw [kTD]; ring

theorem kDD_has (M : List (List ℤ)) (v : ℝ) (hx : 0 < x) : HasDerivAt (kDD M v)
    (((aS v x * (1 - aS v x) * aC v x ^ 3 + (1 - aS v x) * aC v x * aP v x ^ 2) * kP (tA M) v x
      + (1 - aS v x) * aC v x * (-aC v x * kDD (tA M) v x) + -aC v x * kDD (tB M) v x) / x) x := by
  refine ((((aS_has v hx).const_sub 1).mul (aC_has v hx)).mul (kP_has (tA M) v hx) |>.add (kP_has (tB M) v hx)).congr_deriv ?_
  simp only [Pi.mul_apply]; ring

/-- **The residual.** -/
theorem kTD_has (M : List (List ℤ)) (hv : 0 ≤ v) (hx : 0 < x) : HasDerivAt (kTD M v)
    ((x ^ 2 + v ^ 2) / x * kT M v x
      + kF v x * aC v x * (ev2 (3 * aS v x) (aH v x) (kL M) / (27 * (1 + aH v x ^ 2) ^ 3 * aS v x)) / x) x := by
  have a1 := (((aR_has v hx).sub ((aP_has v hx).div_const 2)).neg.sub (((aC_has v hx).pow 2).div_const 2)).mul (kP_has M v hx)
  have h := (kF_has hv hx).mul (a1.sub ((aC_has v hx).mul (kDD_has M v hx)))
  refine h.congr_deriv ?_
  have s0 := aS_pos v hx
  have hu : (1 + aH v x ^ 2) ≠ 0 := by positivity
  rw [kL_ev (s := aS v x) (c := aC v x) (p := aP v x) rfl (aC_eq v hx) (aP_eq v hx) M rfl rfl]
  have e := aS_mul v hx
  have hc := cp_sq v hx
  have hv2 : x ^ 2 + v ^ 2 = aR v x ^ 2 - aP v x * aR v x + 1 / 4 := by
    linear_combination -(aR_sq v x) - v_eq v hx
  have e1 : ∀ D Dt T : ℝ, -(27 * (1 + aH v x ^ 2) ^ 3) * ((aS v x * aP v x ^ 2 + 2 * (-(1 - aS v x) + aS v x * (aP v x - aC v x ^ 2) / 2)) * D
      + aS v x * Dt + aS v x * aC v x * aP v x * (1 + 5 * aP v x / 4) * T) / (27 * (1 + aH v x ^ 2) ^ 3 * aS v x) =
      -((aP v x ^ 2 - 2 * aR v x + aP v x - aC v x ^ 2) * D + Dt + aC v x * aP v x * (1 + 5 * aP v x / 4) * T) := fun D Dt T => by
    rw [div_eq_iff (by positivity)]
    linear_combination 27 * (1 + aH v x ^ 2) ^ 3 * (-2 * D) * e
  rw [e1, hv2, kT]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, kP, kDD]
  generalize ev2 (3 * aS v x) (aH v x) (tA (tA M)) = x₁
  generalize ev2 (3 * aS v x) (aH v x) (tB (tA M)) = x₂
  generalize ev2 (3 * aS v x) (aH v x) (tA (tB M)) = x₃
  generalize ev2 (3 * aS v x) (aH v x) (tB (tB M)) = x₄
  generalize ev2 (3 * aS v x) (aH v x) (tA M) = x₅
  generalize ev2 (3 * aS v x) (aH v x) (tB M) = x₆
  generalize ev2 (3 * aS v x) (aH v x) M = T
  generalize kF v x = F
  clear * - hc hx
  generalize aR v x = R at *
  generalize aS v x = s at *
  generalize aP v x = p at *
  generalize aC v x = c at *
  push_cast
  field_simp
  linear_combination 4 * F * T * (c ^ 2 + 1) * hc

/-! ## At infinity -/

theorem kP_inf (M : List (List ℤ)) (v : ℝ) : Tendsto (kP M v) atTop (𝓝 (ev2 0 0 M)) := by
  have h := (aS_inf v).const_mul 3
  rw [mul_zero] at h
  exact ev2_lim h (aH_inf v) M

theorem kF_inf (v : ℝ) : Tendsto (fun x => √x * (Real.exp x * kF v x)) atTop (𝓝 √(Real.pi / 2)) := by
  have h := (((aE_inf v).neg.rexp).mul (aC_inf v).sqrt).const_mul √(Real.pi / 2)
  rw [neg_zero, Real.exp_zero, Real.sqrt_one, one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [kF, aC, Real.sqrt_div hx.le, neg_sub, sub_eq_add_neg, Real.exp_add]; ring

theorem kF_zero (v : ℝ) : Tendsto (kF v) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => √x * Real.exp x) atTop atTop := Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ Real.tendsto_exp_atTop
  refine ((kF_inf v).div_atTop h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have := Real.sqrt_pos.2 hx
  have := Real.exp_pos x
  field_simp

/-- `x·(kT)'·K - kT·x·K'`. -/
theorem kWr_inf (M : List (List ℤ)) (v : ℝ) : Tendsto (fun x => kTD M v x * kV v x - kT M v x * kD v x) atTop (𝓝 0) := by
  have k0 := kV_zero v 0
  have k1 := kV_zero v 1
  have k2 := kV_zero (v + 1) 1
  simp only [pow_zero, pow_one, one_mul] at k0 k1 k2
  have c := aC_inf v
  have T := kP_inf M v
  have rk : Tendsto (fun x => aR v x * kV v x) atTop (𝓝 0) := by
    have := (aRx_inf v).mul k0 |>.add k1
    rw [zero_mul, add_zero] at this
    exact this.congr fun x => by ring
  have dd : Tendsto (kDD M v) atTop (𝓝 ((1 - 0) * 1 * ev2 0 0 (tA M) + ev2 0 0 (tB M))) :=
    (((aS_inf v).const_sub 1).mul c).mul (kP_inf (tA M) v) |>.add (kP_inf (tB M) v)
  have a := ((((rk.sub (((aP_inf v).div_const 2).mul k0)).neg.sub (((c.pow 2).div_const 2).mul k0)).mul T).sub ((c.mul dd).mul k0)).sub
    (T.mul ((k0.const_mul v).sub k2))
  have h := (kF_zero v).mul a
  rw [zero_mul] at h
  refine h.congr fun x => ?_
  rw [kTD, kT, kD]; ring

end Mathri.Special.BesselV
