/-
`log Γ` changes by at most `5/2·|v - u|` between `u` and `v` in `[1, 11]`, from its convexity: a `Γ` of a rounded argument.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg

private theorem lg_half : -(23 / 40) ≤ Real.log (Real.Gamma (1 / 2)) * -1 ∧ Real.log (Real.Gamma (1 / 2)) ≤ 23 / 40 := by
  have h : Real.log (Real.Gamma (1 / 2)) ≤ 23 / 40 := by
    rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]
    have e : Real.log Real.pi ≤ 23 / 20 := by
      rw [Real.log_le_iff_le_exp Real.pi_pos]
      have p := Real.pi_lt_d2
      have a := Real.exp_one_gt_d9
      have b := Real.add_one_le_exp (3 / 20 : ℝ)
      rw [show (23 / 20 : ℝ) = 1 + 3 / 20 by norm_num, Real.exp_add]
      have c := Real.quadratic_le_exp_of_nonneg (x := 3 / 20) (by norm_num)
      have := mul_le_mul a.le c (by norm_num) (Real.exp_pos 1).le
      norm_num at this p; linarith only [this, p]
    linarith only [e]
  exact ⟨by linarith only [h], h⟩

private theorem step {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ 11) :
    -(5 / 2 * (v - u)) ≤ Real.log (Real.Gamma v) - Real.log (Real.Gamma u) ∧ Real.log (Real.Gamma v) - Real.log (Real.Gamma u) ≤ 5 / 2 * (v - u) := by
  have C := Real.convexOn_log_Gamma
  have d : 0 < v - u := by linarith only [huv]
  have m : ∀ {z : ℝ}, 0 < z → z ∈ Set.Ioi (0 : ℝ) := fun h => h
  constructor
  · -- the slope left of `1`
    have s := C.slope_mono_adjacent (x := 1 / 2) (y := u) (z := v) (m (by norm_num)) (m (by linarith only [hu, huv])) (by linarith only [hu]) huv
    have s1 : -(23 / 20) ≤ (Real.log (Real.Gamma u) - Real.log (Real.Gamma (1 / 2))) / (u - 1 / 2) := by
      have g1 : Real.log (Real.Gamma 1) = 0 := by rw [Real.Gamma_one, Real.log_one]
      rcases hu.lt_or_eq with h | h
      · have t := C.secant_mono (a := 1 / 2) (x := 1) (y := u) (m (by norm_num)) (m (by norm_num)) (m (by linarith only [hu])) (by norm_num)
          (by linarith only [hu]) hu
        refine le_trans ?_ t
        simp only [Function.comp]; rw [g1, le_div_iff₀ (by norm_num)]; linarith only [lg_half.2]
      · rw [← h, g1, le_div_iff₀ (by norm_num)]; linarith only [lg_half.2]
    have s2 := s1.trans s
    rw [le_div_iff₀ d] at s2
    simp only [Function.comp] at s2; linarith only [s2, d]
  · have s := C.slope_mono_adjacent (x := u) (y := v) (z := 12) (m (by linarith only [hu])) (m (by norm_num)) huv (by linarith only [hv])
    have s1 : (Real.log (Real.Gamma 12) - Real.log (Real.Gamma v)) / (12 - v) ≤ 5 / 2 := by
      have t := C.secant_mono (a := 12) (x := v) (y := 11) (m (by norm_num)) (m (by linarith only [hu, huv])) (m (by norm_num)) (by linarith only [hv])
        (by norm_num) hv
      have g : Real.log (Real.Gamma 12) = Real.log 11 + Real.log (Real.Gamma 11) := by
        rw [show (12 : ℝ) = 11 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne']
      have l : Real.log 11 ≤ 5 / 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have a := Real.exp_one_gt_d9
        have c := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
        rw [show (5 / 2 : ℝ) = 1 + (1 + 1 / 2) by norm_num, Real.exp_add, Real.exp_add]
        have k := mul_le_mul a.le a.le (by norm_num) (Real.exp_pos 1).le
        have := mul_le_mul k c (by norm_num) (by positivity)
        norm_num at this; rw [mul_assoc] at this; linarith only [this]
      simp only [Function.comp] at t
      have e : (Real.log (Real.Gamma 11) - Real.log (Real.Gamma 12)) / (11 - 12) = Real.log 11 := by rw [g]; ring
      rw [e] at t
      rw [← neg_div_neg_eq, neg_sub, neg_sub]; exact t.trans l
    have s2 := s.trans s1
    rw [div_le_iff₀ d] at s2; exact s2

/-- **`Γ` of nearby arguments.** -/
theorem gam_lip {u v : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 11) (hv : 1 ≤ v) (hv' : v ≤ 11) :
    |Real.log (Real.Gamma v) - Real.log (Real.Gamma u)| ≤ 5 / 2 * |v - u| := by
  rcases lt_trichotomy u v with h | h | h
  · obtain ⟨a, b⟩ := step hu h hv'
    rw [abs_of_pos (by linarith only [h] : 0 < v - u), abs_le]; exact ⟨a, b⟩
  · rw [h]; simp
  · obtain ⟨a, b⟩ := step hv h hu'
    rw [abs_of_neg (by linarith only [h] : v - u < 0), abs_le]; constructor <;> linarith only [a, b]

end Mathri.Special.BetaincReg
