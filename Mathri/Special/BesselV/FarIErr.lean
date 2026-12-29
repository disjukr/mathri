/-
The error of `iT v x/T(0, 0)` against `I_v x`, from the residual polynomial: if `N·|iL T| ≤ iW T` everywhere, the relative error is at most
`2(p+s)/(N - 10/3)` (`iT_err`). The Wronskian `x·((iT)'·I_v - iT·I_v')` starts from 0 at 0, and `2Q/N·w·I_v²` bounds it (`wI_ge`) when `Q`
bounds `iT/(T(0, 0)·I_v)`; that quotient goes to 1 at `∞`.
-/
module

public import Mathri.Special.BesselV.FarILim
import Mathri.Special.BesselV.FarIBar
import Mathri.Special.BesselV.Barrier
import Mathri.Special.BesselV.Lim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN Set Filter Topology

variable {v x : ℝ}

private theorem iT_nonneg {N : ℝ} (hv : 0 ≤ v) (hC : ∀ y, 0 < y → |N * iJ iL v y| ≤ iJ iW v y) (hx : 0 < x) : 0 ≤ iT v x := by
  have h1 := (abs_nonneg _).trans (hC x hx)
  rw [iJ, iW_ev (s := aS v x) rfl] at h1
  have h2 := iM_pos hv hx
  have h3 := sub_pos.2 (aS_lt v hx)
  rw [iM] at h2
  exact mul_nonneg (iF_pos v hx).le (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 (by norm_num)) (mul_pos h3 h2))

/-- The residual against the scale. -/
private theorem rho {N : ℝ} (N0 : 0 < N) (hC : |N * iJ iL v x| ≤ iJ iW v x) (hx : 0 < x) :
    |iF v x * aC v x ^ 2 * (iJ iL v x / (54 * aS v x))| ≤ aR v x * (aC v x ^ 2 * iM v x) * iT v x / N := by
  have e : iJ iW v x = 54 * ((1 - aS v x) * (aP v x + aS v x * (1 - aS v x)) * iJ id v x) := iW_ev rfl _
  rw [e, abs_mul, abs_of_pos N0] at hC
  have f0 := iF_pos v hx
  have c0 := pow_pos (aC_pos v hx) 2
  have s0 := aS_pos v hx
  rw [abs_mul, abs_of_pos (mul_pos f0 c0), abs_div, abs_of_pos (by positivity : 0 < 54 * aS v x), le_div_iff₀ N0]
  have e : aR v x * (aC v x ^ 2 * iM v x) * iT v x = iF v x * aC v x ^ 2 * (54 * ((1 - aS v x) * iM v x * iJ id v x) / (54 * aS v x)) := by
    rw [← aS_mul v hx, iT]; field_simp
  rw [e, mul_assoc (iF v x * aC v x ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos f0 c0).le
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [iM]; linarith only [hC]

private theorem w_zero (hv : 0 ≤ v) (k : ℝ) : Tendsto (fun x => k * (aC v x ^ 2 * iM v x * iV v x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, h1, -⟩ := iV_c0 hv
  have c0 := (aC_zero hv).pow 2
  rw [zero_pow two_ne_zero] at c0
  have m : ∀ x, 0 < x → x ≤ 1 → |iM v x| ≤ 2 := fun x hx _ => by
    rw [abs_of_pos (iM_pos hv hx), iM]
    have := mul_le_of_le_one_left (sub_pos.2 (aS_lt v hx)).le (aS_lt v hx).le
    linarith only [this, aP_lt v hx, aS_pos v hx]
  have := ((mul_zero_lim m c0).mul (h1.pow 2)).const_mul k
  rw [zero_mul, mul_zero] at this
  exact this.congr fun x => by ring

/-- `|x·((iT)'·I - iT·I')|/D` below the barrier. -/
private theorem wr_le {N D Q : ℝ} (hv : 0 ≤ v) (N0 : 0 < N) (D0 : 0 < D) (Q0 : 0 ≤ Q) (hC : ∀ y, 0 < y → |N * iJ iL v y| ≤ iJ iW v y)
    (hQ : ∀ y, 0 < y → iT v y / D / iV v y ≤ Q) (hx : 0 < x) :
    |(iTD v x * iV v x - iT v x * iD v x) / D| ≤ 2 * Q / N * (aC v x ^ 2 * iM v x * iV v x ^ 2) := by
  refine bar0 (P := fun x => (iTD v x * iV v x - iT v x * iD v x) / D) (W := fun x => 2 * Q / N * (aC v x ^ 2 * iM v x * iV v x ^ 2))
    (fun t t0 => ((((iTD_has hv t0).mul (iV_hasD v t0)).sub ((iT_has hv t0).mul (iD_has v t0))).div_const D))
    (fun t t0 => ((iw_has v t0).mul ((iV_hasD v t0).pow 2)).const_mul (2 * Q / N)) (fun t t0 => ?_)
    (by simpa using (iWr_zero hv).div_const D) (w_zero hv _) hx
  have kt := iV_pos (by linarith only [hv] : -1 < v) t0
  have r := rho N0 (hC t t0) t0
  have hz : iT v t / D ≤ Q * iV v t := (div_le_iff₀ kt).1 (hQ t t0)
  have goal := wI_ge hv t0
  have m0 := iM_pos hv t0
  have R0 := aR_pos v t0
  have c0 := pow_pos (aC_pos v t0) 2
  generalize iF v t * aC v t ^ 2 * (iJ iL v t / (54 * aS v t)) = ρ at *
  have e1 : ((t ^ 2 + v ^ 2) / t * iT v t + ρ / t) * iV v t + iTD v t * (iD v t / t) -
      (iTD v t / t * iD v t + iT v t * ((t ^ 2 + v ^ 2) / t * iV v t)) = ρ * (iV v t / t) := by ring
  rw [e1, abs_div, abs_of_pos D0, abs_mul, abs_of_pos (div_pos kt t0)]
  calc _ ≤ aR v t * (aC v t ^ 2 * iM v t) * iT v t / N * (iV v t / t) / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r (div_pos kt t0).le) D0.le
    _ = iT v t / D * (aR v t * (aC v t ^ 2 * iM v t) * iV v t / (N * t)) := by field_simp
    _ ≤ Q * iV v t * (aR v t * (aC v t ^ 2 * iM v t) * iV v t / (N * t)) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = Q / N / t * (aR v t * (aC v t ^ 2 * iM v t) * iV v t ^ 2) := by field_simp
    _ ≤ Q / N / t * (2 * (iW' v t * iV v t ^ 2 + 2 * (aC v t ^ 2 * iM v t) * iV v t * iD v t)) :=
        mul_le_mul_of_nonneg_left goal (by positivity)
    _ = _ := by simp only [Pi.pow_apply]; push_cast; ring

/-- **The error of the approximation of `I_v`.** -/
theorem iT_err {N : ℝ} (hv : 0 ≤ v) (hN : 10 / 3 < N) (hD : 0 < ev2 0 0 iQ0) (hC : ∀ y, 0 < y → |N * iJ iL v y| ≤ iJ iW v y) (hx : 0 < x) :
    |iT v x / ev2 0 0 iQ0 - iV v x| ≤ 2 * (aP v x + aS v x) / (N - 10 / 3) * iV v x := by
  have lq := iq_inf hv hD.ne'
  obtain ⟨B, hB⟩ := iq_bdd hv (ev2 0 0 iQ0)
  set D := ev2 0 0 iQ0 with hDD
  have N0 : 0 < N := lt_trans (by norm_num) hN
  have I0 : ∀ {y}, 0 < y → 0 < iV v y := fun h => iV_pos (by linarith only [hv]) h
  have qd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun x => iT v x / D / iV v x) ((iTD v y * iV v y - iT v y * iD v y) / D / (y * iV v y ^ 2)) y :=
    fun y hy => by
      have hy0 : 0 < y := hy
      have k0 := (I0 hy0).ne'
      refine (((iT_has hv hy0).div_const D).div (iV_hasD v hy0) k0).congr_deriv ?_
      field_simp
  obtain ⟨B', hB'⟩ := bdd_Ici (x₀ := 1) (fun y hy => (qd y (one_pos.trans_le hy)).continuousAt.continuousWithinAt) lq
  have key := near_one (S := Ioi 0) (fun x hx y hy => lt_of_lt_of_le hx hy) (q := fun x => iT v x / D / iV v x) (H := fun x => aP v x + aS v x)
    (w := fun x => aC v x ^ 2 * iM v x / x) (ε := 2 / N) (M := 5 / 3) (by positivity) qd (fun y hy => ps_has v hy) lq
    (by simpa using (aP_inf v).add (aS_inf v)) (fun y hy => ?_) (fun y hy => (add_pos (aP_pos hv hy) (aS_pos v hy)).le)
    (by rw [div_mul_eq_mul_div, div_lt_one N0]; linarith only [hN]) ⟨max B B', fun y hy => ?_⟩ (fun Q Q0 hQ y hy => ?_) hx
  · have k0 := I0 hx
    have hm : 0 < N - 10 / 3 := sub_pos.2 hN
    have e : 2 / N * (aP v x + aS v x) / (1 - 2 / N * (5 / 3)) = 2 * (aP v x + aS v x) / (N - 10 / 3) := by
      rw [show 1 - 2 / N * (5 / 3) = (N - 10 / 3) / N by field_simp; ring]
      field_simp
    rw [e] at key
    have h := mul_le_mul_of_nonneg_right key k0.le
    have e2 : iT v x / D - iV v x = (iT v x / D / iV v x - 1) * iV v x := by field_simp
    rwa [e2, abs_mul, abs_of_pos k0]
  · linarith only [aP_lt v hy, ia_le hv hy]
  · rcases le_total y 1 with h | h
    · exact (hB y hy h).trans (le_max_left _ _)
    · exact (hB' y h).trans (le_max_right _ _)
  · have hy0 : 0 < y := hy
    have k0 := I0 hy0
    have b := wr_le hv N0 hD Q0 hC hQ hy0
    rw [abs_div, abs_of_pos (mul_pos hy0 (pow_pos k0 2)), div_le_iff₀ (mul_pos hy0 (pow_pos k0 2))]
    refine b.trans (le_of_eq ?_)
    field_simp

end Mathri.Special.BesselV
