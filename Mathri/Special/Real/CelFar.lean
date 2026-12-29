/-
The complete integral of the third kind for `n < 1`, `m/n < 1`, `n ≠ 0`, by the term without `m` (`compPi_far`): with `b = √(1 - m)`,
`P = √(1 - m/n)`,

    Π(n) = (π/2)/√((1 - n)(1 - m/n)) - (m/n)·cJ(1, b, P, 0, 1/P),

the limit of `Mathri.Real.incP_T` at `π/2`. It has no cancellation for `n < 0`; for `n > 0` the second term is at most the value (`Mathri.Real.parts_X`).
-/
module

public import Mathri.Special.Real.CelInt
public import Mathri.Special.Real.EllP
public import Mathri.Special.Real.EllPHalf
import Mathri.Special.Real.EllPT
import Mathri.Special.Real.EllPTau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set Filter Topology

variable {n m : ℝ}

private theorem lt_one_of {k : ℝ} (hk : k < 1) (θ : ℝ) : 0 < 1 - k * sin θ ^ 2 := by
  have a := sin_sq_le_one θ
  rcases le_total 0 k with h | h
  · have := mul_le_mul_of_nonneg_left a h; linarith only [this, hk]
  · have := mul_nonneg (neg_nonneg.2 h) (sq_nonneg (sin θ)); linarith only [this]

private theorem piI_cont (hn : n < 1) (hm : m < 1) : Continuous (piI n m) := by
  unfold piI
  exact Continuous.inv₀ (by fun_prop) fun θ => (mul_pos (lt_one_of hn θ) (Real.sqrt_pos.2 (lt_one_of hm θ))).ne'

private theorem xI_cont (hn : n < 1) (hm : m < 1) :
    Continuous fun θ : ℝ => n * sin θ ^ 2 * ((1 - n * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ :=
  Continuous.mul (by fun_prop) (piI_cont hn hm)

private theorem incP_int (hn : n < 1) (φ : ℝ) : incP n m φ = ∫ θ in (0 : ℝ)..φ, piI n m θ := by
  refine incP_reg (lt_min one_pos (by linarith only [hn] : 0 < 1 - n)) fun θ _ => ?_
  have s1 := sin_sq_le_one θ
  have s0 := sq_nonneg (sin θ)
  rcases le_total 0 n with h | h
  · have := mul_le_mul_of_nonneg_left s1 h
    exact (min_le_right _ _).trans (by linarith only [this])
  · have := mul_nonneg (neg_nonneg.2 h) s0
    exact (min_le_left _ _).trans (by linarith only [this])

/-- The integral of the part without `F`, by the arithmetic-geometric mean. -/
theorem incX_cJ (hN : n < 1) (hm : m < 1) :
    incX n m (π / 2) = n * cJ 1 (√(1 - m)) (√(1 - n)) 0 (√(1 - n))⁻¹ := by
  have p : 0 < 1 - n := by linarith only [hN]
  unfold incX cJ
  rw [← integral_const_mul]
  refine integral_congr fun θ _ => ?_
  have e : gD 1 (√(1 - m)) θ = 1 - m * sin θ ^ 2 := by
    unfold gD; rw [Real.sq_sqrt (by linarith only [hm])]; linear_combination sin_sq_add_cos_sq θ
  have e' : 1 ^ 2 * cos θ ^ 2 + √(1 - n) ^ 2 * sin θ ^ 2 = 1 - n * sin θ ^ 2 := by
    rw [Real.sq_sqrt p.le]; linear_combination sin_sq_add_cos_sq θ
  simp only [e, cR, e', inv_mul_cancel₀ (Real.sqrt_pos.2 p).ne', mul_inv]
  ring

theorem compPi_far (h0 : 0 ≤ m) (hm : m < 1) (hn : n < 1) (nz : n ≠ 0) (hN : m / n < 1) :
    incP n m (π / 2) = π / 2 / √((1 - n) * (1 - m / n)) - m / n * cJ 1 (√(1 - m)) (√(1 - m / n)) 0 (√(1 - m / n))⁻¹ := by
  rw [← incX_cJ hN hm]
  have K0 : 0 < (1 - n) * (1 - m / n) := mul_pos (by linarith only [hn]) (by linarith only [hN])
  have k0 := Real.sqrt_pos.2 K0
  have p := pi_pos
  have ha : Tendsto (incP n m) (𝓝[<] (π / 2)) (𝓝 (incP n m (π / 2))) := by
    have : Continuous (incP n m) := by
      rw [show incP n m = _ from funext (incP_int hn)]
      exact continuous_primitive (fun a b => (piI_cont hn hm).intervalIntegrable a b) 0
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  have hx : Tendsto (incX (m / n) m) (𝓝[<] (π / 2)) (𝓝 (incX (m / n) m (π / 2))) := by
    have : Continuous (incX (m / n) m) := by
      unfold incX
      exact continuous_primitive (fun a b => (xI_cont hN hm).intervalIntegrable a b) 0
    exact (this.tendsto _).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun φ => arctan (√((1 - n) * (1 - m / n)) * sin φ / (dl m φ * cos φ)) / √((1 - n) * (1 - m / n)))
      (𝓝[<] (π / 2)) (𝓝 (π / 2 / √((1 - n) * (1 - m / n)))) := by
    refine Tendsto.div_const ?_ _
    refine (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
    have hc : Tendsto (fun φ => dl m φ * cos φ) (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c : Continuous fun φ => dl m φ * cos φ := by unfold dl; fun_prop
        have := c.tendsto (π / 2)
        rw [cos_pi_div_two, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by linarith only [p] : -(π / 2) < π / 2)] with φ hφ
        exact mul_pos (Real.sqrt_pos.2 (lt_one_of hm φ)) (cos_pos_of_mem_Ioo hφ)
    have hs : Tendsto (fun φ => √((1 - n) * (1 - m / n)) * sin φ) (𝓝[<] (π / 2)) (𝓝 (√((1 - n) * (1 - m / n)) * 1)) := by
      have c : Continuous fun φ => √((1 - n) * (1 - m / n)) * sin φ := by fun_prop
      have := c.tendsto (π / 2)
      rw [sin_pi_div_two] at this
      exact this.mono_left nhdsWithin_le_nhds
    simp only [div_eq_mul_inv _ (dl _ _ * _)]
    exact hs.pos_mul_atTop (by rwa [mul_one]) hc.inv_tendsto_nhdsGT_zero
  refine tendsto_nhds_unique ha ((hu.sub hx).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (by linarith only [p] : 0 < π / 2)] with φ hφ
  have s0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith only [hφ.2, p])
  have c0 : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith only [hφ.1, p], hφ.2⟩
  have A : Ang m φ := ⟨h0, hm.le, hφ.1.le, hφ.2.le, lt_one_of hm φ⟩
  have d0 : 0 < dl m φ * cos φ := mul_pos (Real.sqrt_pos.2 (lt_one_of hm φ)) c0
  have b1 := lt_one_of hn φ
  rw [incP_T nz hN (by linarith only [b1]) A c0]
  congr 1
  have key := kA_atan (mul_pos k0 s0) s0 d0
  rw [mul_div_cancel_right₀ _ s0.ne', Real.sq_sqrt K0.le] at key
  unfold tT
  rw [show -((n - 1) * (1 - m / n)) = (1 - n) * (1 - m / n) by ring, key]
  field_simp

end Mathri.Real
