/-
The reflection formula `I_{-v} = I_v + (2/π)·sin(πv)·K_v` (`iV_neg`): `I_v/K_v` and `I_{-v}/K_v` have the same derivative
(`Mathri.Special.BesselV.Wron`), and their limits at 0 differ by the constant of `Γ(v)·Γ(1-v) = π/sin(πv)`.
-/
module

public import Mathri.Special.BesselV.Wron
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set Filter Topology

private theorem sin_Gamma (v : ℝ) (hv : 0 < v) : (Real.Gamma (-v + 1))⁻¹ / (Real.Gamma v / 2) = 2 / Real.pi * Real.sin (Real.pi * v) := by
  have h := Real.Gamma_mul_Gamma_one_sub v
  have h0 := (Real.Gamma_pos_of_pos hv).ne'
  have hp := Real.pi_ne_zero
  rw [show -v + 1 = 1 - v by ring]
  rcases eq_or_ne (Real.sin (Real.pi * v)) 0 with hs | hs
  · rw [hs, div_zero, mul_eq_zero] at h
    rw [h.resolve_left h0, hs]; simp
  · have h1 : Real.Gamma (1 - v) ≠ 0 := fun e => by
      rw [e, mul_zero] at h; exact div_ne_zero hp hs h.symm
    rw [eq_div_iff hs] at h
    field_simp
    rw [mul_comm Real.pi v] at h
    linear_combination -h

/-- **The reflection formula.** -/
theorem iV_neg (v : ℝ) {x : ℝ} (hx : 0 < x) : iV (-v) x = iV v x + 2 / Real.pi * Real.sin (Real.pi * v) * kV v x := by
  have key : ∀ v : ℝ, 0 < v → iV (-v) x = iV v x + 2 / Real.pi * Real.sin (Real.pi * v) * kV v x := fun v hv => by
    have hd : ∀ y, 0 < y → HasDerivAt (fun y => iV (-v) y / kV v y - iV v y / kV v y) 0 y := fun y hy => by
      have h := ratio_has (-v) hy
      rw [show kV (-v) = kV v from funext (kV_neg v)] at h
      exact (h.sub (ratio_has v hy)).congr_deriv (sub_self _)
    have hl : Tendsto (fun y => iV (-v) y / kV v y - iV v y / kV v y) (𝓝[>] 0) (𝓝 (2 / Real.pi * Real.sin (Real.pi * v))) := by
      have k := kV_lim hv
      have k0 : Real.Gamma v / 2 ≠ 0 := (half_pos (Real.Gamma_pos_of_pos hv)).ne'
      have hp : Tendsto (fun y : ℝ => (y / 2) ^ (2 * v)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun y : ℝ => (y / 2) ^ (2 * v) := (by fun_prop : Continuous fun y : ℝ => y / 2).rpow_const
          fun _ => .inr (by linarith only [hv])
        have := this.tendsto 0
        rw [zero_div, Real.zero_rpow (mul_pos two_pos hv).ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := ((gE_lim (-v)).div k k0).sub ((hp.mul (gE_lim v)).div k k0)
      rw [zero_mul, zero_div, sub_zero, sin_Gamma v hv] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hh := half_pos (show (0 : ℝ) < y from hy)
      have h1 := (Real.rpow_pos_of_pos hh v).ne'
      have h2 := (kV_pos v hy).ne'
      simp only [Pi.div_apply]
      rw [iV_eq, iV_eq, Real.rpow_neg hh.le, two_mul, Real.rpow_add hh]
      field_simp
    have := const_lim hd hl hx
    have h2 := (kV_pos v hx).ne'
    rw [← sub_div, div_eq_iff h2] at this
    linarith only [this]
  rcases lt_trichotomy v 0 with h | rfl | h
  · have := key (-v) (neg_pos.2 h)
    rw [neg_neg, kV_neg, mul_neg, Real.sin_neg] at this
    rw [this]; ring
  · simp
  · exact key v h

end Mathri.Special.BesselV
