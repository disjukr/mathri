/-
The logarithm's part of `Y_v` at small `x`: `t^{2v}·μ·cot(πμ)·Λ` is at most `Q/π`, `Q` from the cell (`qh_le`).
-/
module

public import Mathri.Special.BesselJV.SmallY
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Mathri.Special.BesselV

/-- `t^{2v}·μ·cot(πμ)·Λ`, `v = m + μ`: what multiplies `t^{-v}·J_v` in `t^v·Y_v`. -/
noncomputable def qh (m : ℕ) (μ t : ℝ) : ℝ := t ^ (m + μ) * t ^ (m + μ) * (cC μ * lam μ t)

theorem cC_le {μ : ℝ} (h : |μ| ≤ 1 / 2) : |cC μ| ≤ 1 / Real.pi := by
  have hp := Real.pi_pos
  have key : ∀ μ : ℝ, 0 < μ → μ ≤ 1 / 2 → |μ * (Real.cos (Real.pi * μ) / Real.sin (Real.pi * μ))| ≤ 1 / Real.pi := fun μ h0 h1 => by
    have p1 := mul_le_mul_of_nonneg_left h1 hp.le
    have p0 := mul_pos hp h0
    have s0 := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith only [p1, hp])
    have c0 := Real.cos_nonneg_of_mem_Icc (x := Real.pi * μ) ⟨by linarith only [p0, hp], by linarith only [p1]⟩
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_div_iff₀ s0 hp, one_mul]
    rcases c0.eq_or_lt with c | c
    · rw [← c]; linarith only [s0]
    · have l : Real.pi * μ < Real.pi / 2 := by
        rcases (by linarith only [p1] : Real.pi * μ ≤ Real.pi / 2).eq_or_lt with e | e
        · rw [e, Real.cos_pi_div_two] at c; exact absurd c (lt_irrefl _)
        · exact e
      have := Real.lt_tan p0 l
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ c] at this
      linarith only [this]
  rw [cC]
  split_ifs with e
  · rw [abs_of_pos (by positivity)]
  · rcases lt_or_gt_of_ne e with n | n
    · have := key (-μ) (neg_pos.2 n) (by rw [abs_of_neg n] at h; exact h)
      rwa [mul_neg, Real.cos_neg, Real.sin_neg, div_neg, mul_neg, neg_mul, neg_neg] at this
    · exact key μ n (by rw [abs_of_pos n] at h; exact h)

/-- `t^{2μ}·Λ` against the logarithm of `y = t²`. -/
theorem lam_le {μ t y : ℝ} (t0 : 0 < t) (hy : t ^ 2 = y) : |t ^ μ * t ^ μ * lam μ t| ≤ |Real.log y| * max 1 (y ^ μ) := by
  have y0 : 0 < y := by rw [← hy]; positivity
  have L : Real.log y = 2 * Real.log t := by rw [← hy, Real.log_pow]; norm_num
  rcases eq_or_ne μ 0 with rfl | h
  · rw [Real.rpow_zero, Real.rpow_zero, max_self, lam, neg_zero, phi, ite_eq_left rfl, L, mul_one, mul_one, one_mul]; exact le_of_eq (congrArg _ (by ring))
  have T := Real.rpow_pos_of_pos t0 μ
  have e : t ^ μ * t ^ μ = y ^ μ := by rw [← hy, sq, Real.mul_rpow t0.le t0.le]
  have e2 : t ^ μ * t ^ μ * lam μ t = (y ^ μ - 1) / μ := by
    rw [lam, phi, ite_eq_right (neg_ne_zero.2 h), show 2 * -μ = -(μ + μ) by ring, Real.rpow_neg t0.le, Real.rpow_add t0, e]
    have := (Real.rpow_pos_of_pos y0 μ).ne'
    field_simp; ring
  rw [e2]
  have w : y ^ μ = Real.exp (Real.log y * μ) := Real.rpow_def_of_pos y0 μ
  set u := Real.log y * μ with hu
  have a1 := Real.add_one_le_exp u
  have a2 := Real.add_one_le_exp (-u)
  have E0 := Real.exp_pos u
  have a3 : Real.exp u - 1 ≤ u * Real.exp u := by
    have := mul_le_mul_of_nonneg_right a2 E0.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    linarith only [this]
  have k : |y ^ μ - 1| ≤ |u| * max 1 (y ^ μ) := by
    rw [w]
    have m1 := le_max_left 1 (Real.exp u)
    have m2 := le_max_right 1 (Real.exp u)
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg (by linarith only [a1, h0]), abs_of_nonneg h0]
      exact a3.trans (mul_le_mul_of_nonneg_left m2 h0)
    · have : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 h0
      rw [abs_of_nonpos (by linarith only [this]), abs_of_nonpos h0]
      have := mul_le_mul_of_nonneg_left m1 (neg_nonneg.2 h0)
      linarith only [this, a1]
  rw [abs_div, div_le_iff₀ (abs_pos.2 h)]
  refine k.trans (le_of_eq ?_)
  rw [hu, abs_mul]; ring

/-- An upper bound of `log z`, `z ≥ 1`. -/
def lnU : ℕ → ℚ → ℚ
  | 0, z => z
  | n + 1, z => if 3 / 2 < z then 6932 / 10000 + lnU n (z / 2) else if 1 ≤ z then (z - 1 / z) / 2 else 0

theorem lnU_ge : ∀ (n : ℕ) (z : ℚ), 0 < z → Real.log z ≤ lnU n z
  | 0, z, h => by
    have : (0 : ℝ) < z := by exact_mod_cast h
    exact (Real.log_le_sub_one_of_pos this).trans (by rw [lnU]; linarith only)
  | n + 1, z, h => by
    have h' : (0 : ℝ) < z := by exact_mod_cast h
    rw [lnU]
    split_ifs with c d
    · have := lnU_ge n (z / 2) (by positivity)
      rw [show ((z / 2 : ℚ) : ℝ) = z / 2 by push_cast; ring, Real.log_div h'.ne' two_ne_zero] at this
      push_cast
      linarith only [this, Real.log_two_lt_d9]
    · have d' : (1 : ℝ) ≤ z := by exact_mod_cast d
      have k : ∀ w : ℝ, 1 ≤ w → Real.log w ≤ (w - 1 / w) / 2 := fun w hw => by
        have m : MonotoneOn (fun w : ℝ => (w - 1 / w) / 2 - Real.log w) (Set.Ici 1) := by
          have hd : ∀ w : ℝ, 0 < w → HasDerivAt (fun w : ℝ => (w - 1 / w) / 2 - Real.log w) ((1 + 1 / w ^ 2) / 2 - 1 / w) w := fun w w0 => by
            have i := ((hasDerivAt_id w).sub ((hasDerivAt_inv w0.ne'))).div_const 2
            refine ((i.sub (Real.hasDerivAt_log w0.ne')).congr_deriv (by simp)).congr_of_eventuallyEq ?_
            filter_upwards with u; simp
          refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun w hw => (hd w (lt_of_lt_of_le one_pos hw)).continuousAt.continuousWithinAt)
            (fun w hw => (hd w (lt_of_lt_of_le one_pos (interior_subset hw))).differentiableAt.differentiableWithinAt) fun w hw => ?_
          have w0 : 0 < w := lt_of_lt_of_le one_pos (interior_subset hw)
          rw [(hd w w0).deriv, show (1 + 1 / w ^ 2) / 2 - 1 / w = (1 - 1 / w) ^ 2 / 2 by ring]
          positivity
        have := m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hw) hw
        simp only [Real.log_one] at this
        norm_num at this ⊢
        linarith only [this]
      push_cast; exact k _ d'
    · rw [Rat.cast_zero]
      exact Real.log_nonpos h'.le (by exact_mod_cast (not_le.1 d).le)

/-- `Q` for `y` from `y₀` to `y₁`, `v ≥ p`, `m ≥ p`, `μ ≤ ν`. -/
def qOK (m : ℕ) (p ν y₀ y₁ Q : ℚ) : Bool :=
  decide (0 ≤ y₀ ∧ 0 < y₁ ∧ 0 ≤ p ∧ 0 ≤ ν ∧ 0 ≤ Q) && (decide (y₁ ≤ 1) || decide (ν * lnU 9 y₁ < 32 ∧ y₁ ^ m * lnU 9 y₁ * (1 / (1 - ν * lnU 9 y₁ / 32)) ^ 32 ≤ Q)) &&
    (decide (1 ≤ y₀) || (decide (0 < p) && decide (368 / 1000 / p ≤ Q)) || (decide (0 < y₀) && decide (lnU 9 (1 / y₀) ≤ Q)))

theorem exp_le32 {u : ℝ} (h1 : u < 32) : Real.exp u ≤ (1 / (1 - u / 32)) ^ 32 := by
  have d : 0 < 1 - u / 32 := by linarith only [h1]
  have a := Real.add_one_le_exp (-(u / 32))
  rw [Real.exp_neg] at a
  have : Real.exp (u / 32) ≤ 1 / (1 - u / 32) := by
    rw [le_div_iff₀ d]
    have := mul_le_mul_of_nonneg_left (by linarith only [a] : 1 - u / 32 ≤ (Real.exp (u / 32))⁻¹) (Real.exp_pos (u / 32)).le
    rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
  calc Real.exp u = Real.exp (u / 32) ^ 32 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le this 32

theorem qh_le {m : ℕ} {p ν y₀ y₁ Q : ℚ} (ok : qOK m p ν y₀ y₁ Q = true) {μ x : ℝ} (hx : 0 < x) (hμ : |μ| ≤ 1 / 2) (h1 : (p : ℝ) ≤ m) (h2 : (p : ℝ) ≤ m + μ)
    (h3 : μ ≤ ν) (hy0 : (y₀ : ℝ) ≤ x ^ 2 / 4) (hy1 : x ^ 2 / 4 ≤ y₁) : |qh m μ (x / 2)| ≤ 31831 / 100000 * Q ∧ |(x / 2) ^ (m + μ) * (x / 2) ^ (m + μ) * lam μ (x / 2)| ≤ Q := by
  simp only [qOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨-, z1, p0, n0, Q0⟩, A⟩, B⟩ := ok
  have t0 := half_pos hx
  set y := x ^ 2 / 4 with hy
  have ty : (x / 2) ^ 2 = y := by rw [hy]; ring
  have y0 : 0 < y := by positivity
  have p0 : (0 : ℝ) ≤ p := by exact_mod_cast p0
  have n0 : (0 : ℝ) ≤ ν := by exact_mod_cast n0
  have Q0 : (0 : ℝ) ≤ Q := by exact_mod_cast Q0
  have z1' : (0 : ℝ) < y₁ := by exact_mod_cast z1
  have T := Real.rpow_pos_of_pos t0 μ
  have e : qh m μ (x / 2) = cC μ * (y ^ m * ((x / 2) ^ μ * (x / 2) ^ μ * lam μ (x / 2))) := by
    rw [qh, Real.rpow_add t0, Real.rpow_natCast, ← ty, ← pow_mul, mul_comm 2 m, pow_mul]; ring
  have key : y ^ m * (|Real.log y| * max 1 (y ^ μ)) ≤ Q := by
    rcases le_total 1 y with h | h
    · have l0 := Real.log_nonneg h
      have l1 := (Real.log_le_log y0 hy1).trans (lnU_ge 9 y₁ z1)
      rcases A with A | ⟨A1, A2⟩
      · have : (y₁ : ℝ) ≤ 1 := by exact_mod_cast A
        rw [le_antisymm (hy1.trans this) h]; simpa using Q0
      have A1 : (ν : ℝ) * lnU 9 y₁ < 32 := by exact_mod_cast A1
      have A2 : (y₁ : ℝ) ^ m * lnU 9 y₁ * (1 / (1 - ν * lnU 9 y₁ / 32)) ^ 32 ≤ Q := by
        have : ((y₁ ^ m * lnU 9 y₁ * (1 / (1 - ν * lnU 9 y₁ / 32)) ^ 32 : ℚ) : ℝ) ≤ Q := by exact_mod_cast A2
        push_cast at this; exact this
      have g : max 1 (y ^ μ) ≤ (1 / (1 - ν * lnU 9 y₁ / 32)) ^ 32 := by
        refine le_trans ?_ (exp_le32 A1)
        refine max_le (Real.one_le_exp (mul_nonneg n0 (l0.trans l1))) ?_
        rw [Real.rpow_def_of_pos y0]
        refine Real.exp_le_exp.2 ?_
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right h3 l0).trans (mul_le_mul_of_nonneg_left l1 n0)
      rw [abs_of_nonneg l0, ← mul_assoc]
      refine le_trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ y0.le hy1 m) l1 l0 (by positivity)) g (by positivity) ?_) A2
      exact mul_nonneg (by positivity) (l0.trans l1)
    · have l0 := Real.log_nonpos y0.le h
      have mx : y ^ m * max 1 (y ^ μ) ≤ y ^ (p : ℝ) := by
        rw [mul_max_of_nonneg _ _ (by positivity), mul_one, ← Real.rpow_natCast, ← Real.rpow_add y0]
        exact max_le (Real.rpow_le_rpow_of_exponent_ge y0 h h1) (Real.rpow_le_rpow_of_exponent_ge y0 h h2)
      rw [show y ^ m * (|Real.log y| * max 1 (y ^ μ)) = y ^ m * max 1 (y ^ μ) * |Real.log y| by ring]
      refine (mul_le_mul_of_nonneg_right mx (abs_nonneg _)).trans ?_
      rw [abs_of_nonpos l0]
      rcases B with (B | ⟨B1, B2⟩) | ⟨B1, B2⟩
      · have : (1 : ℝ) ≤ y₀ := by exact_mod_cast B
        rw [le_antisymm h (this.trans hy0)]; simpa using Q0
      · have B1 : (0 : ℝ) < p := by exact_mod_cast B1
        have B2 : (368 / 1000 / p : ℝ) ≤ Q := by
          have : ((368 / 1000 / p : ℚ) : ℝ) ≤ Q := by exact_mod_cast B2
          push_cast at this; exact this
        refine le_trans ?_ B2
        rw [Real.rpow_def_of_pos y0, le_div_iff₀ B1]
        -- `u·e^(-u) ≤ 1/e`
        have a := Real.add_one_le_exp (-(Real.log y * p) - 1)
        have E := Real.exp_pos (Real.log y * p)
        have b := mul_le_mul_of_nonneg_left a E.le
        rw [← Real.exp_add, show Real.log y * p + (-(Real.log y * p) - 1) = -1 by ring] at b
        have e1 := Real.exp_neg_one_lt_d9
        linarith only [b, e1]
      · have B1' : (0 : ℝ) < y₀ := by exact_mod_cast B1
        have l1 := lnU_ge 9 (1 / y₀) (by positivity)
        have l2 := Real.log_le_log B1' hy0
        rw [show ((1 / y₀ : ℚ) : ℝ) = (y₀ : ℝ)⁻¹ by push_cast; ring, Real.log_inv] at l1
        have B2 : ((lnU 9 (1 / y₀) : ℚ) : ℝ) ≤ Q := by exact_mod_cast B2
        have := mul_le_mul_of_nonneg_right (Real.rpow_le_one y0.le h p0) (neg_nonneg.2 l0)
        linarith only [this, l1, l2, B2]
  have e' : (x / 2) ^ (m + μ) * (x / 2) ^ (m + μ) * lam μ (x / 2) = y ^ m * ((x / 2) ^ μ * (x / 2) ^ μ * lam μ (x / 2)) := by
    rw [Real.rpow_add t0, Real.rpow_natCast, ← ty, ← pow_mul, mul_comm 2 m, pow_mul]; ring
  rw [e, e', abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ m)]
  have c := (cC_le hμ).trans (by rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d6] : 1 / Real.pi ≤ 31831 / 100000)
  have k := (mul_le_mul_of_nonneg_left (lam_le t0 ty) (by positivity)).trans key
  exact ⟨mul_le_mul c k (by positivity) (by norm_num), k⟩

end Mathri.Special.BesselJV
