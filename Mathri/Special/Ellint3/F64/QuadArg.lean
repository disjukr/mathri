/-
The angle of the first quadrant: `|sin|`, `|cos|` of a double are at least `2^-62` (`sc_lower`); the pairs of `SCOK` as those that the parts
of `Mathri.Special.Ellint3.F64.Quad` want (`sc_wp`).
-/
module

public import Mathri.Special.F64.EllStart
public import Mathri.Special.Ellint3.F64.Core
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.PHR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {r σ : ℝ} {sn cn : Pair}

theorem sc_lower {x : Binary64} {j : ℕ} (fx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ val x) (h : val x = j * Real.pi + σ * r) (hσ : σ = 1 ∨ σ = -1) (r0 : 0 < r)
    (r1 : r ≤ Real.pi / 2) : 1 / 2 ^ 62 ≤ Real.sin r ∧ 1 / 2 ^ 62 ≤ Real.cos r := by
  have ax : |val x| = val x := abs_of_pos (lt_of_lt_of_le (by positivity) h0)
  have l1 := Mathri.Sin.d1_sin_lower (onGrid_val fx) (by rw [ax]; exact h0) (Mathri.Sin.abs_val_lt_1024 fx)
  have l2 := Mathri.Cos.d1_cos_lower (onGrid_val fx) (Mathri.Sin.abs_val_lt_1024 fx)
  have s0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi r0.le (by linarith only [r1, Real.pi_pos])
  have c0 : 0 ≤ Real.cos r := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [r0, Real.pi_pos]) r1
  have e : (j : ℝ) * Real.pi + σ * r = σ * r + (j : ℤ) * Real.pi := by push_cast; ring
  have es : |Real.sin (σ * r)| = Real.sin r := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg s0]
  have ec : |Real.cos (σ * r)| = Real.cos r := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg c0]
  rw [h, e, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, es] at l1
  rw [h, e, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, ec] at l2
  exact ⟨le_trans (by norm_num) l1, le_trans (by norm_num) l2⟩

private theorem wp_of {p : Pair} {X : ℝ} (h : Prn 0 62 p (pv2 p)) (e : |pv2 p - X| ≤ 41 / 2 ^ 64 * X) (l : 1 / 2 ^ 62 ≤ X) (X1 : X ≤ 1) : Wp εa (5 / 4) 62 p X := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) l
  have a := abs_of_pos X0
  have e' := abs_le.1 e
  refine ⟨h.fh, h.fl, .inr (by rw [a]; exact l), by rw [a]; exact X1.trans (by norm_num), ?_, ?_⟩
  · rw [a]; refine h.nm.trans ?_; linarith only [e'.2, X0]
  · rw [a]; change |pv2 p - X| ≤ _; refine e.trans (le_of_eq ?_); norm_num

theorem sc_wp (h : SCOK sn cn r) (hs : 1 / 2 ^ 62 ≤ Real.sin r) (hc : 1 / 2 ^ 62 ≤ Real.cos r) :
    √(Real.sin r ^ 2) = Real.sin r ∧ √(1 - Real.sin r ^ 2) = Real.cos r ∧ Wp εa (5 / 4) 62 sn √(Real.sin r ^ 2) ∧ Wp εa (5 / 4) 62 cn √(1 - Real.sin r ^ 2) ∧
      0 < Real.sin r ^ 2 ∧ Real.sin r ^ 2 < 1 ∧ 1 / 2 ^ 124 ≤ 1 - Real.sin r ^ 2 ∧ Real.arcsin √(Real.sin r ^ 2) = r := by
  have s0 : 0 < Real.sin r := lt_of_lt_of_le (by positivity) hs
  have c0 : 0 < Real.cos r := lt_of_lt_of_le (by positivity) hc
  have e1 := Real.sqrt_sq s0.le
  have e2 : √(1 - Real.sin r ^ 2) = Real.cos r := by rw [← Real.cos_sq', Real.sqrt_sq c0.le]
  have l : 1 / 2 ^ 124 ≤ 1 - Real.sin r ^ 2 := by rw [← Real.cos_sq']; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hc 2)
  refine ⟨e1, e2, by rw [e1]; exact wp_of h.hs h.es hs (Real.sin_le_one r), by rw [e2]; exact wp_of h.hc h.ec hc (Real.cos_le_one r), by positivity,
    by linarith only [l, (by positivity : (0 : ℝ) < 1 / 2 ^ 124)], l, ?_⟩
  rw [e1, Real.arcsin_sin (by linarith only [h.r0, Real.pi_pos]) h.r1]

end Mathri.Special.Ellint3.F64
