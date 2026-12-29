/-
`I_v` and `K_v` of real order together, for `x > 0` and every `v`:

* `iD`, `kD`: `x·I_v'` and `x·K_v'` (`iV_hasD`, `kV_hasD`), and **the equation** `x·(x·y')' = (x² + v²)·y` (`iD_has`,
  `kD_has`);
* `wr_ik`: **the Wronskian**, `x·(I_v·K_{v+1} + I_{v+1}·K_v) = 1`, that is `x·I_v'·K_v - I_v·x·K_v' = 1` (`wr_ikD`): constant by
  the derivatives, 1 as `x → 0` for `v ≥ -1/2`, and the same for `v` and `v + 1` by the recurrence;
* `ratio_has`: `(I_v/K_v)' = 1/(x·K_v²)`.
-/
module

public import Mathri.Special.BesselV.IReal
public import Mathri.Special.BesselV.KReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set Filter Topology

/-- `x·I_v'`. -/
noncomputable def iD (v x : ℝ) : ℝ := v * iV v x + x * iV (v + 1) x

/-- `x·K_v'`. -/
noncomputable def kD (v x : ℝ) : ℝ := v * kV v x - x * kV (v + 1) x

theorem iV_hasD (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (iV v) (iD v x / x) x :=
  (iV_has v hx).congr_deriv (by rw [iD]; field_simp)

theorem kV_hasD (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (kV v) (kD v x / x) x :=
  (kV_has v hx).congr_deriv (by rw [kD]; field_simp)

/-- **The equation of `I_v`.** -/
theorem iD_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (iD v) ((x ^ 2 + v ^ 2) / x * iV v x) x := by
  refine (((iV_has v hx).const_mul v).add ((hasDerivAt_id x).mul (iV_has' v hx))).congr_deriv ?_
  simp only [id]; field_simp; ring

/-- **The equation of `K_v`.** -/
theorem kD_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (kD v) ((x ^ 2 + v ^ 2) / x * kV v x) x := by
  refine (((kV_has v hx).const_mul v).sub ((hasDerivAt_id x).mul (kV_has' v hx))).congr_deriv ?_
  simp only [id]; field_simp; ring

/-- A function on `x > 0` with derivative 0 is its limit at 0. -/
theorem const_lim {f : ℝ → ℝ} {l : ℝ} (h : ∀ x, 0 < x → HasDerivAt f 0 x) (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) {x : ℝ}
    (hx : 0 < x) : f x = l := by
  have hc : ∀ y ∈ Ioi (0 : ℝ), f y = f x := fun y hy =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [((h z hz).hasFDerivAt.hasFDerivWithinAt).fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hz)]
        ext; simp) hy hx
  refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) hl
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hc y hy).symm

theorem gE_lim (v : ℝ) : Tendsto (fun x => gE v (x ^ 2 / 4)) (𝓝[>] 0) (𝓝 (Real.Gamma (v + 1))⁻¹) := by
  have h : Continuous fun x : ℝ => gE v (x ^ 2 / 4) := (gE_cont v).comp (by fun_prop)
  have := h.tendsto 0
  rw [show (0 : ℝ) ^ 2 / 4 = 0 by norm_num, gE_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem x_lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

private noncomputable def W (v x : ℝ) : ℝ := x * (iV v x * kV (v + 1) x + iV (v + 1) x * kV v x)

private theorem W_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (W v) 0 x := by
  refine ((hasDerivAt_id x).mul (((iV_has v hx).mul (kV_has' v hx)).add ((iV_has' v hx).mul (kV_has v hx)))).congr_deriv ?_
  simp only [id, Pi.add_apply, Pi.mul_apply]; field_simp; ring

private theorem W_succ (v : ℝ) {x : ℝ} (hx : 0 < x) : W v x = W (v + 1) x := by
  rw [W, W, iV_rec v hx, show v + 1 + 1 = v + 2 by ring, kV_rec v hx]; field_simp; ring

private theorem W_lim {v : ℝ} (hv : -1 / 2 ≤ v) : Tendsto (W v) (𝓝[>] 0) (𝓝 1) := by
  have g0 : 0 < v + 1 := by linarith only [hv]
  have k := kV_lim g0
  have a := ((gE_lim v).mul k).const_mul 2
  have b := (x_lim.mul (gE_lim (v + 1))).mul k
  rw [zero_mul, zero_mul] at b
  have hG := (Real.Gamma_pos_of_pos g0).ne'
  have e : 2 * ((Real.Gamma (v + 1))⁻¹ * (Real.Gamma (v + 1) / 2)) = 1 := by field_simp
  rw [e] at a
  have b' : Tendsto (fun x => x * (iV (v + 1) x * kV v x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_nonneg (le_of_lt hx) (mul_pos (iV_pos (by linarith only [hv]) hx) (kV_pos v hx)).le
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have h1 : kV v x ≤ kV (v + 1) x := kV_mono (by
        rw [abs_of_pos g0]; exact abs_le.2 ⟨by linarith only [hv], by linarith only⟩) hx
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hx) (iV_pos (by linarith only [hv] : -1 < v + 1) hx).le)
      rw [iV_eq] at h2 ⊢
      linarith only [h2]
  have := a.add b'
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [W, iV_eq v, Real.rpow_add_one (half_pos hx).ne']; ring

/-- **The Wronskian.** -/
theorem wr_ik (v : ℝ) {x : ℝ} (hx : 0 < x) : x * (iV v x * kV (v + 1) x + iV (v + 1) x * kV v x) = 1 := by
  have key : ∀ (n : ℕ) (v : ℝ), -1 / 2 ≤ v + n → W v x = 1 := fun n => by
    induction n with
    | zero => intro v h; rw [Nat.cast_zero, add_zero] at h; exact const_lim (fun y hy => W_has v hy) (W_lim h) hx
    | succ n ih =>
      intro v h
      rw [W_succ v hx]
      exact ih _ (by push_cast at h; linarith only [h])
  obtain ⟨n, hn⟩ := exists_nat_ge (-1 / 2 - v)
  exact key n v (by linarith only [hn])

theorem wr_ikD (v : ℝ) {x : ℝ} (hx : 0 < x) : iD v x * kV v x - iV v x * kD v x = 1 := by
  rw [← wr_ik v hx, iD, kD]; ring

/-- `(I_v/K_v)' = 1/(x·K_v²)`. -/
theorem ratio_has (v : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => iV v x / kV v x) (1 / (x * kV v x ^ 2)) x := by
  have h := (kV_pos v hx).ne'
  refine ((iV_hasD v hx).div (kV_hasD v hx) h).congr_deriv ?_
  rw [← wr_ikD v hx]; field_simp

end Mathri.Special.BesselV
