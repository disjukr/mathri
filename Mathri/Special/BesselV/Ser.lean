/-
The entire series behind the Bessel functions of real order `v`: `gE v s = Σ s^k/(k!·Γ(v+k+1))` with `1/Γ = 0` at the
poles of `Γ` (as `Real.Gamma` has it), for every real `v`. `(x/2)^v·gE v (x²/4)` is `I_v x`, `(x/2)^v·gE v (-x²/4)` is
`J_v x`.

* `gE_has`: `(gE v)' = gE (v+1)`;
* `gE_rec`: `gE v s = (v+1)·gE (v+1) s + s·gE (v+2) s`;
* `gE_zero`: `gE v 0 = 1/Γ(v+1)`; `gE_nat`: the integer orders are the series `E (ic n)` of `Mathri.Special.BesselI.Order`.
-/
module

public import Mathri.Special.BesselI.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselI

/-- The coefficients of `gE v`. -/
noncomputable def gc (v : ℝ) (k : ℕ) : ℝ := 1 / ((k.factorial : ℝ) * Real.Gamma (v + k + 1))

/-- `Σ s^k/(k!·Γ(v+k+1))`. -/
noncomputable def gE (v s : ℝ) : ℝ := ∑' k : ℕ, s ^ k / ((k.factorial : ℝ) * Real.Gamma (v + k + 1))

theorem gE_eq (v s : ℝ) : gE v s = E (gc v) s := tsum_congr fun k => by rw [gc]; ring

/-- `1/Γ(s) = s/Γ(s+1)`, at the poles too. -/
theorem inv_Gamma (s : ℝ) : (Real.Gamma s)⁻¹ = s * (Real.Gamma (s + 1))⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h
  · simp
  · rw [Real.Gamma_add_one h, mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem bounded (v : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |(Real.Gamma (v + k + 1))⁻¹| ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-v)
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), |(Real.Gamma (v + i + 1))⁻¹|, by positivity, fun k => ?_⟩
  have small : ∀ i, i ≤ N → |(Real.Gamma (v + i + 1))⁻¹| ≤ 1 + ∑ i ∈ Finset.range (N + 1), |(Real.Gamma (v + i + 1))⁻¹| := fun i hi => by
    have := Finset.single_le_sum (f := fun i : ℕ => |(Real.Gamma (v + i + 1))⁻¹|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith only [this]
  rcases le_total k N with h | h
  · exact small k h
  · induction k, h using Nat.le_induction with
    | base => exact small N le_rfl
    | succ k hk ih =>
      refine le_trans ?_ ih
      have h1 : (1 : ℝ) ≤ v + k + 1 := by
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [this, hN]
      rw [inv_Gamma (v + k + 1), abs_mul, abs_of_nonneg (by linarith only [h1] : (0 : ℝ) ≤ v + k + 1),
        show v + ((k + 1 : ℕ) : ℝ) + 1 = v + k + 1 + 1 by push_cast; ring]
      exact le_mul_of_one_le_left (abs_nonneg _) h1

private theorem small (v : ℝ) : ∃ C : ℝ, 0 < C ∧ Small fun k => gc v k / C := by
  obtain ⟨C, h0, h⟩ := bounded v
  refine ⟨C, h0, fun k => ?_⟩
  show |gc v k / C| ≤ _
  rw [gc, one_div, mul_inv, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, one_div, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h k) (by positivity)

private theorem E_div (a : ℕ → ℝ) {C : ℝ} (h : 0 < C) (s : ℝ) : E a s = C * E (fun k => a k / C) s := by
  rw [E, E, ← tsum_mul_left]
  exact tsum_congr fun k => by field_simp

theorem gc_summable (v s : ℝ) : Summable fun k => gc v k * s ^ k := by
  obtain ⟨C, h0, h⟩ := small v
  refine ((h.summable s).mul_left C).congr fun k => ?_
  field_simp

private theorem der_gc (v : ℝ) (k : ℕ) : der (gc v) k = gc (v + 1) k := by
  rw [der, gc, gc, Nat.factorial_succ, show v + ((k + 1 : ℕ) : ℝ) + 1 = v + 1 + k + 1 by push_cast; ring]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_one_div, mul_assoc, div_mul_eq_div_div, div_self h1]

/-- `(gE v)' = gE (v + 1)`. -/
theorem gE_has (v s : ℝ) : HasDerivAt (gE v) (gE (v + 1) s) s := by
  obtain ⟨C, h0, h⟩ := small v
  rw [show gE v = fun s => C * E (fun k => gc v k / C) s from funext fun s => by rw [gE_eq, E_div _ h0]]
  refine ((hasDerivAt_E h s).const_mul C).congr_deriv ?_
  rw [gE_eq, E_div (gc (v + 1)) h0]
  congr 2
  funext k
  rw [← der_gc, der, der, mul_div_assoc]

theorem gE_cont (v : ℝ) : Continuous (gE v) := continuous_iff_continuousAt.2 fun s => (gE_has v s).continuousAt

/-- **The recurrence.** -/
theorem gE_rec (v s : ℝ) : gE v s = (v + 1) * gE (v + 1) s + s * gE (v + 2) s := by
  have h1 := (gc_summable (v + 1) s).hasSum.mul_left (v + 1)
  have h2 := (gc_summable (v + 2) s).hasSum.mul_left s
  have h3 : HasSum (fun k : ℕ => (k : ℝ) * gc (v + 1) k * s ^ k) (s * E (gc (v + 2)) s) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine h2.congr_fun fun k => ?_
    have := der_gc (v + 1) k
    rw [show v + 1 + 1 = v + 2 by ring, der] at this
    rw [← this]; push_cast; ring
  rw [gE_eq, gE_eq, gE_eq]
  refine ((h1.add h3).tsum_eq ▸ tsum_congr fun k => ?_)
  have := inv_Gamma (v + k + 1)
  rw [gc, gc, one_div, one_div, mul_inv, mul_inv, this, show v + 1 + (k : ℝ) + 1 = v + k + 1 + 1 by ring]
  ring

theorem gE_zero (v : ℝ) : gE v 0 = (Real.Gamma (v + 1))⁻¹ := by
  rw [gE, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, zero_div]]
  simp

theorem gE_pos {v s : ℝ} (hv : -1 < v) (hs : 0 ≤ s) : 0 < gE v s := by
  have h0 : ∀ k : ℕ, 0 < Real.Gamma (v + k + 1) := fun k => Real.Gamma_pos_of_pos (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith only [this, hv])
  rw [gE_eq]
  refine (gc_summable v s).tsum_pos (fun k => ?_) 0 ?_
  · have := h0 k; unfold gc; positivity
  · have := h0 0; unfold gc; rw [pow_zero]; positivity

/-- **The integer orders.** -/
theorem gE_nat (n : ℕ) (s : ℝ) : gE n s = E (ic n) s := by
  rw [gE_eq]
  congr 1
  funext k
  rw [gc, ic, show (n : ℝ) + k + 1 = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

end Mathri.Special.BesselV
