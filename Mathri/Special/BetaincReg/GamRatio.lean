/-
`log Γ(B+a) - log Γ(B)` for `B ≥ 8`, `0 < a ≤ 1`, with an error that has the factor `a` (`ratio_near`): Stirling's formula at both ends,
the difference written without cancellation. The derivative of Stirling's formula against `ψ` gives the factor.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathri.Special.Digamma.Real
import Mathri.Special.Beta.F64.Tay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg

open Set Mathri.Special.Digamma

/-- `h_k = Σ u^i·v^(k-i)`, by which `u^(k+1) - v^(k+1)` is divided. -/
noncomputable def csR (u v : ℝ) : ℝ :=
  let h2 := u ^ 2 + v * (u + v)
  let h4 := u ^ 4 + v * (u ^ 3 + v * h2)
  let h6 := u ^ 6 + v * (u ^ 5 + v * h4)
  u * v * (h6 * (1 / 1680) - h4 * (1 / 1260) + h2 * (1 / 360) - 1 / 12)

private noncomputable def stL (z : ℝ) : ℝ :=
  (z - 1 / 2) * Real.log z - z + (1 / 12 / z - 1 / 360 / z ^ 3 + 1 / 1260 / z ^ 5 - 1 / 1680 / z ^ 7)

private theorem stL_der {z : ℝ} (h : 0 < z) : HasDerivAt stL
    (Real.log z - 1 / z / 2 - 1 / z * (1 / z) * (1 / 12 + 1 / z * (1 / z) * (-1 / 120 + 1 / z * (1 / z) * (1 / 252 + 1 / z * (1 / z) * (-1 / 240))))) z := by
  have p : ∀ (n : ℕ) (c : ℝ), HasDerivAt (fun z : ℝ => c / z ^ n) (-(c * (n * z ^ (n - 1))) / (z ^ n) ^ 2) z := fun n c => by
    have := (hasDerivAt_const z c).div (hasDerivAt_pow n z) (by positivity)
    exact this.congr_deriv (by ring)
  have p1 := p 1 (1 / 12)
  simp only [pow_one] at p1
  have d := ((((hasDerivAt_id z).sub_const (1 / 2)).mul (Real.hasDerivAt_log h.ne')).sub (hasDerivAt_id z)).add
    (((p1.sub (p 3 (1 / 360))).add (p 5 (1 / 1260))).sub (p 7 (1 / 1680)))
  refine d.congr_deriv ?_
  simp only [id]
  push_cast
  field_simp
  ring

private theorem psi_st {z : ℝ} (h : 8 ≤ z) : |psi z - (Real.log z - 1 / z / 2 -
    1 / z * (1 / z) * (1 / 12 + 1 / z * (1 / z) * (-1 / 120 + 1 / z * (1 / z) * (1 / 252 + 1 / z * (1 / z) * (-1 / 240)))))| ≤ 1 / 2 ^ 36 := by
  have z0 : 0 < z := by linarith only [h]
  have k := psi_ser z0
  have k1 : 1 / z ^ 16 ≤ 1 / 2 ^ 48 := by
    refine one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 16))
  set w := 1 / z * (1 / z) with hw
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ 1 / 64 := by
    have i : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h
    calc w ≤ 1 / 8 * (1 / 8) := mul_le_mul i i (by positivity) (by norm_num)
      _ = _ := by norm_num
  have e : w * serR w - w * (1 / 12 + w * (-1 / 120 + w * (1 / 252 + w * (-1 / 240)))) =
      w ^ 5 * (1 / 132 + w * (-691 / 32760 + w * (1 / 12 + w * (-3617 / 8160)))) := by unfold serR; ring
  have r : |1 / 132 + w * (-691 / 32760 + w * (1 / 12 + w * (-3617 / 8160)))| ≤ 1 / 128 := by
    have a1 : |-3617 / 8160 * w| ≤ 1 / 64 := by rw [abs_le]; constructor <;> linarith only [w0, w1]
    have s1 : |w * (1 / 12 + w * (-3617 / 8160))| ≤ 1 / 64 * (1 / 10) := by
      rw [abs_mul, abs_of_nonneg w0]
      refine mul_le_mul w1 ?_ (abs_nonneg _) (by norm_num)
      obtain ⟨a2, a3⟩ := abs_le.1 a1
      rw [abs_le]; constructor <;> linarith only [a2, a3]
    have s2 : 0 ≤ w * (691 / 32760 - w * (1 / 12 + w * (-3617 / 8160))) ∧ w * (691 / 32760 - w * (1 / 12 + w * (-3617 / 8160))) ≤ 1 / 64 * (1 / 40) := by
      obtain ⟨a2, a3⟩ := abs_le.1 s1
      exact ⟨mul_nonneg w0 (by linarith only [a3]), mul_le_mul w1 (by linarith only [a2]) (by linarith only [a3]) (by norm_num)⟩
    rw [abs_le]; constructor <;> linarith only [s2.1, s2.2]
  have q : |w ^ 5 * (1 / 132 + w * (-691 / 32760 + w * (1 / 12 + w * (-3617 / 8160))))| ≤ (1 / 64) ^ 5 * (1 / 128) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg w0 5)]
    exact mul_le_mul (pow_le_pow_left₀ w0 w1 5) r (abs_nonneg _) (by positivity)
  rw [← e] at q
  obtain ⟨q1, q2⟩ := abs_le.1 q
  obtain ⟨k2, k3⟩ := abs_le.1 (k.trans k1)
  norm_num at q1 q2 k2 k3 ⊢
  rw [abs_le]; constructor <;> linarith only [q1, q2, k2, k3]

/-- **The ratio.** `lam = log(1+h)/h`, `h = a/B`. -/
theorem ratio_near {a B lam : ℝ} (hB : 8 ≤ B) (ha : 0 < a) (hl : Real.log (1 + a / B) = a / B * lam) :
    |Real.log (Real.Gamma (a + B)) - Real.log (Real.Gamma B) -
      a * (Real.log B + (lam - 1) + (a - 1 / 2) * lam * (1 / B) + csR (1 / (a + B)) (1 / B))| ≤ 1 / 2 ^ 36 * a := by
  have B0 : 0 < B := by linarith only [hB]
  have hd : ∀ z ∈ Icc B (a + B), HasDerivWithinAt (fun z => Real.log (Real.Gamma z) - stL z) _ (Icc B (a + B)) z := fun z hz =>
    ((Mathri.Special.Beta.F64.hasDerivAt_lG (B0.trans_le hz.1)).sub (stL_der (B0.trans_le hz.1))).hasDerivWithinAt
  have k := (convex_Icc B (a + B)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / 2 ^ 36) hd
    (fun z hz => by rw [Real.norm_eq_abs]; exact psi_st (hB.trans hz.1)) (left_mem_Icc.2 (by linarith only [ha])) (right_mem_Icc.2 (by linarith only [ha]))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_right, abs_of_pos ha] at k
  have r0 : 0 < a + B := by positivity
  have l : Real.log (a + B) = Real.log B + a / B * lam := by
    rw [← hl, ← Real.log_mul B0.ne' (by positivity)]; congr 1; field_simp; ring
  have e : stL (a + B) - stL B = a * (Real.log B + (lam - 1) + (a - 1 / 2) * lam * (1 / B) + csR (1 / (a + B)) (1 / B)) := by
    unfold stL csR
    rw [l]
    field_simp
    ring
  rw [← e]
  refine le_trans (le_of_eq ?_) k
  congr 1; ring

end Mathri.Special.BetaincReg
