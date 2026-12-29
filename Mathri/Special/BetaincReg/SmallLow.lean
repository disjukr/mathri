/-
Around the small form (`Mathri.Special.BetaincReg.SmallErr`), for `0 < a < 1`, `x ≤ 1/2` and `x·(a+b+2) ≤ 3` with a slack: how small
`1 - I_x(a, b)` can be against the terms it is computed from (`co_T`, `co_Tb`, `co_quarter`), and `T` by `Γ` at `b + 8` (`tT_eq`,
`tT_shift`).
-/
module

public import Mathri.Special.BetaincReg.Small
import Mathri.Special.BetaincReg.Wt
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg

open Set FloatLib.Numerics

/-- `Π_{i<n} (1 + a/(b+i))`. -/
noncomputable def rhoP (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rhoP a b n * (1 + a / (b + n))

section
variable {a b x : ℝ}

theorem inc_T (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) : betainc a b x ≤ 2048 / 1023 * tT a b x := by
  have h1 : x < 1 := by linarith only [hx]
  have B0 := ProbabilityTheory.beta_pos ha hb
  have dT : ∀ t, 0 < t → HasDerivAt (fun t => tT a b t) (a / t * tT a b t) t := fun t ht => by
    unfold tT
    refine ((Real.hasDerivAt_rpow_const (p := a) (.inl ht.ne')).div_const _).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne']; field_simp
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => 2048 / 1023 * tT a b t - betainc a b t)
      (a * tT a b t / t * (2048 / 1023 - (1 - t) ^ b / (1 - t))) t := fun t ht => by
    have t1 : t < 1 := ht.2.trans h1
    refine (((dT t ht.1).const_mul (2048 / 1023)).sub (inc_der (b := b) ha ht.1 t1)).congr_deriv ?_
    have := ht.1
    have : 0 < 1 - t := by linarith only [t1]
    rw [dn_tT ha hb]
    field_simp
  have cont : ContinuousOn (fun t => 2048 / 1023 * tT a b t - betainc a b t) (Icc 0 x) := by
    refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const ?_) (inc_cont (b := b) ha h0.le h1)
    unfold tT
    exact ContinuousOn.div_const (fun t _ => (Real.continuousAt_rpow_const t a (.inr ha.le)).continuousWithinAt) _
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) cont
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      have t0 := ht.1
      have z0 : 0 < 1 - t := by linarith only [ht.2, h1]
      have T0 : 0 < tT a b t := div_pos (Real.rpow_pos_of_pos t0 a) (mul_pos ha B0)
      have k : (1 - t) ^ b ≤ 1 := Real.rpow_le_one z0.le (by linarith only [t0]) hb.le
      have : (1 - t) ^ b / (1 - t) ≤ 2048 / 1023 := by
        rw [div_le_iff₀ z0]; linarith only [k, ht.2, hx]
      exact mul_nonneg (by positivity) (by linarith only [this]))
  have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
  simp only [betainc_zero, tT, Real.zero_rpow ha.ne', zero_div, mul_zero, sub_zero] at m
  unfold tT; linarith only [m]

private theorem y_pow (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    1 / 25 ≤ (1 - x) ^ b := by
  have y0 : 0 < 1 - x := by linarith only [hx]
  have s := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos h0]; linarith only [hx]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [abs_of_pos h0] at s
  have s1 := (abs_le.1 s).1
  have q : x ^ (3 + 1) / (1 - x) ≤ 201 / 100 * x ^ 4 := by
    rw [show 3 + 1 = 4 from rfl, div_le_iff₀ y0]
    have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x ^ 4)
    linarith only [this, pow_pos h0 4]
  have bx : b * x ≤ 3075 / 1024 - 2 * x := by have := mul_pos h0 ha; linarith only [hr, this]
  have k : -(16 / 5) ≤ b * Real.log (1 - x) := by
    have l : -(x * (1 + x / 2 + x ^ 2 / 3 + 201 / 100 * x ^ 3)) ≤ Real.log (1 - x) := by norm_num at s1; linarith only [s1, q]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l hb.le)
    have p : 0 ≤ 1 + x / 2 + x ^ 2 / 3 + 201 / 100 * x ^ 3 := by positivity
    have m := mul_le_mul_of_nonneg_right bx p
    -- `(3 - 2x)·(1 + x/2 + x²/3 + 2x³) ≤ 16/5`
    have x2 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x)
    have x3 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x ^ 2)
    have e : 0 ≤ (1025 / 2048 - x) * (x - 1 / 5) ^ 2 := mul_nonneg (by linarith only [hx]) (sq_nonneg _)
    have e2 : 0 ≤ x ^ 4 := by positivity
    have e3 : 0 ≤ (x - 9 / 20) ^ 2 * x := mul_nonneg (sq_nonneg _) h0.le
    have e4 : 0 ≤ x ^ 2 * (x - 9 / 20) ^ 2 := by positivity
    nlinarith only [m, x2, x3, e, e2, e3, e4, h0, hx]
  rw [Real.rpow_def_of_pos y0]
  have e := Real.exp_le_exp.2 k
  rw [mul_comm] at e
  refine le_trans ?_ e
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have e1 := Real.exp_one_lt_d9
  have e2 : Real.exp (16 / 5) = Real.exp 1 ^ 3 * Real.exp (1 / 5) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have e3 : Real.exp (1 / 5) ≤ 100 / 81 := by
    have := Real.add_one_le_exp (-(1 / 10) : ℝ)
    rw [Real.exp_neg] at this
    have h : Real.exp (1 / 10) ≤ 10 / 9 := by
      rw [← inv_inv (Real.exp (1 / 10))]
      exact (inv_anti₀ (by norm_num) (by linarith only [this] : (9 : ℝ) / 10 ≤ _)).trans (by norm_num)
    rw [show (1 / 5 : ℝ) = 1 / 10 + 1 / 10 by norm_num, Real.exp_add]
    exact (mul_le_mul h h (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  rw [e2]
  have e4 := pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 3
  exact (mul_le_mul e4 e3 (Real.exp_pos _).le (by positivity)).trans (by norm_num)

/-- `1 - I` against `a·T`. -/
theorem co_T (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    a * tT a b x ≤ 101 * (1 - betainc a b x) := by
  have h1 : x < 1 := by linarith only [hx]
  have T0 : 0 < a * tT a b x := mul_pos ha (div_pos (Real.rpow_pos_of_pos h0 a) (mul_pos ha (ProbabilityTheory.beta_pos ha hb)))
  have k := co_low1 ha ha1.le hb h0 h1
  have p := mul_le_mul_of_nonneg_left (y_pow ha hb h0 hx hr) T0.le
  have a1 : 0 < 1 - a := by linarith only [ha1]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have dp : 0 < b * x + (1 - a) * (1 - x) := by positivity
  rw [dn_tT ha hb, div_le_iff₀ dp] at k
  have d1 : b * x + (1 - a) * (1 - x) ≤ 401 / 100 := by
    have q1 := mul_pos ha h0
    linarith only [hr, q1, ha, h0, mul_pos h0 ha]
  have J0 : 0 ≤ 1 - betainc a b x := by linarith only [betainc_le_one ha hb h0.le h1.le]
  have := mul_le_mul_of_nonneg_left d1 J0
  linarith only [k, p, this, J0]

/-- And for a small `b`. -/
theorem co_Tb (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    a * tT a b x ≤ 25 * b * (1 - betainc a b x) := by
  have h1 : x < 1 := by linarith only [hx]
  have T0 : 0 < a * tT a b x := mul_pos ha (div_pos (Real.rpow_pos_of_pos h0 a) (mul_pos ha (ProbabilityTheory.beta_pos ha hb)))
  have k := dn_le hb ha (by linarith only [h1] : 0 < 1 - x) (by linarith only [h0])
  have p := mul_le_mul_of_nonneg_left (y_pow ha hb h0 hx hr) T0.le
  have e := betainc_add_betainc ha hb h0.le h1.le
  rw [dn_symm, dn_tT ha hb, show betainc b a (1 - x) = 1 - betainc a b x by linarith only [e]] at k
  linarith only [k, p]

theorem co_quarter (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hT : tT a b x ≤ 1 / 4) : 49 / 100 ≤ 1 - betainc a b x := by
  have := inc_T ha hb h0 hx; linarith only [this, hT]

private theorem gam_pr (hz : 0 < b) : ∀ n : ℕ, 0 < Real.Gamma (b + n)
  | n => Real.Gamma_pos_of_pos (by positivity)

theorem rhoP_eq (ha : 0 < a) (hb : 0 < b) : ∀ n : ℕ,
    rhoP a b n * (Real.Gamma (a + b) / Real.Gamma b) = Real.Gamma (a + (b + n)) / Real.Gamma (b + n)
  | 0 => by simp [rhoP]
  | n + 1 => by
    have bn : 0 < b + n := by positivity
    have an : 0 < a + (b + n) := by positivity
    have g1 := Real.Gamma_pos_of_pos bn
    rw [rhoP, mul_right_comm, rhoP_eq ha hb n, Nat.cast_add_one, show a + (b + (n + 1)) = a + (b + n) + 1 by ring, show b + ((n : ℝ) + 1) = b + n + 1 by ring,
      Real.Gamma_add_one an.ne', Real.Gamma_add_one bn.ne']
    field_simp; ring

theorem rhoP_one (ha : 0 < a) (hb : 0 < b) : ∀ n : ℕ, 1 ≤ rhoP a b n
  | 0 => le_rfl
  | n + 1 => by
    have : 0 < b + n := by positivity
    exact one_le_mul_of_one_le_of_one_le (rhoP_one ha hb n) (by linarith only [div_pos ha this])

theorem rhoP_succ (ha : 0 < a) (hb : 0 < b) (n : ℕ) : rhoP a b n ≤ rhoP a b (n + 1) := by
  have : 0 < b + n := by positivity
  exact le_mul_of_one_le_right (by linarith only [rhoP_one ha hb n]) (by linarith only [div_pos ha this])

theorem rhoP_le (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) : rhoP a b 8 ≤ 1 + 8 * (a / b) + 7 * a := by
  have k : ∀ n : ℕ, rhoP a b (n + 1) ≤ (1 + a / b) * (1 + n * a) := fun n => by
    induction n with
    | zero => simp [rhoP]
    | succ n ih =>
      rw [rhoP]
      have bn : (0 : ℝ) < n + 1 := by positivity
      have i : a / (b + (n + 1 : ℕ)) ≤ a / (n + 1) := div_le_div_of_nonneg_left ha.le bn (by push_cast; linarith only [hb])
      have w : 0 < 1 + a / b := by positivity
      refine (mul_le_mul ih (add_le_add le_rfl i) (by positivity) (by positivity)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ w.le
      have aa : a * a ≤ a := mul_le_of_le_one_right ha.le ha1
      have e : (1 + (n : ℝ) * a) * (1 + a / (n + 1)) = 1 + n * a + (a + n * (a * a)) / (n + 1) := by field_simp
      have e2 : (a + n * (a * a)) / (n + 1) ≤ a := by
        rw [div_le_iff₀ bn]; have := mul_le_mul_of_nonneg_left aa (n.cast_nonneg : (0 : ℝ) ≤ n); linarith only [this]
      rw [e]; push_cast; linarith only [e2]
  have := k 7
  have p : a / b * a ≤ a / b := mul_le_of_le_one_right (by positivity) ha1
  push_cast at this; linarith only [this, p]

/-- `T` by `Γ`. -/
theorem tT_eq (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) :
    tT a b x = Real.exp (a * Real.log x + (Real.log (Real.Gamma (a + b)) - Real.log (Real.Gamma b)) - Real.log (Real.Gamma (1 + a))) := by
  have g1 := Real.Gamma_pos_of_pos ha
  have g2 := Real.Gamma_pos_of_pos hb
  have g3 := Real.Gamma_pos_of_pos (by positivity : 0 < a + b)
  have g4 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + a)
  rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log g2, Real.exp_log g3, Real.exp_log g4, mul_comm a, ← Real.rpow_def_of_pos h0]
  unfold tT ProbabilityTheory.beta
  rw [add_comm 1 a, Real.Gamma_add_one ha.ne']
  field_simp

theorem tT_shift (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (n : ℕ) : tT a b x * rhoP a b n = tT a (b + n) x := by
  have bn : 0 < b + n := by positivity
  have e := rhoP_eq ha hb n
  have g1 := Real.Gamma_pos_of_pos ha
  have g2 := Real.Gamma_pos_of_pos hb
  have g3 := Real.Gamma_pos_of_pos (by positivity : 0 < a + b)
  have g5 := Real.Gamma_pos_of_pos bn
  have g6 := Real.Gamma_pos_of_pos (by positivity : 0 < a + (b + n))
  unfold tT ProbabilityTheory.beta
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_div_assoc', div_eq_div_iff g2.ne' g5.ne'] at e
  have hx := Real.rpow_pos_of_pos h0 a
  field_simp
  linear_combination e
end

end Mathri.Special.BetaincReg
