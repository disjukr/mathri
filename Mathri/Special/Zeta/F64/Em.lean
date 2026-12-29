/-
Euler–Maclaurin's formula for `ζ(s, x)` with thirteen corrections, to `B_26` (`hz_em13`):

    ζ(s, x) ≈ x^-s·(x/(s-1) + 1/2 + a(b_1 + g_1(b_2 + g_2(… + g_12 b_13)))),   b_k = B_2k/(2k)!,

`a = s/x`, `v = 1/x`, `g_k = (a + (2k-1)v)(a + 2kv)`, and what bounds the corrections and the remainder relatively
to `ζ(s, q)` uniformly in `s` and `q`, for `x = q + N` (`rise_e`):

    (s)_m·x^(-s-m) ≤ (m/(N e))^m·q^-s.

It is the product of two bounds by logarithms, `(s)_m·s^s ≤ (s+m)^(s+m)·e^-m` (the sum of the logarithms is
below the integral) and `q^s·N^m/(s^s·m^m) ≤ (q+N)^(s+m)/(s+m)^(s+m)` (the mean).
-/
module

public import Mathri.Special.Zeta.Real
import FloatLib.Numerics.SpecialFunctions.HurwitzZeta
import FloatLib.Numerics.Enclosure.Special.Zeta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Zeta

open Finset
open scoped Nat

/-! ## The bound -/

/-- `log(t+1) - log t ≥ 1/(t+1)`. -/
private theorem log_step {t : ℝ} (ht : 0 < t) : 1 ≤ (t + 1) * (Real.log (t + 1) - Real.log t) := by
  have t1 : 0 < t + 1 := by linarith only [ht]
  have h := Real.log_le_sub_one_of_pos (show 0 < t / (t + 1) by positivity)
  rw [Real.log_div ht.ne' t1.ne'] at h
  have e : t / (t + 1) - 1 = -(1 / (t + 1)) := by field_simp; ring
  rw [e] at h
  have h2 : 1 / (t + 1) ≤ Real.log (t + 1) - Real.log t := by linarith only [h]
  rwa [div_le_iff₀ t1, mul_comm] at h2

private theorem log_rise {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Real.log (rise s m) + s * Real.log s + m ≤ (s + m) * Real.log (s + m) := by
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h0 : 0 < s + m := by linarith only [hs, m0]
    have h := log_step h0
    rw [rise_succ, Real.log_mul (rise_pos hs m).ne' h0.ne']
    push_cast
    rw [show s + ((m : ℝ) + 1) = s + m + 1 by ring]
    linarith only [h, ih]

/-- **The bound**, `x = q + N`. -/
theorem rise_e {s q N : ℝ} (hs : 0 < s) (hq : 0 < q) (hN : 0 < N) {m : ℕ} (hm : 0 < m) :
    rise s m * (q + N) ^ (-s - (m : ℝ)) ≤ ((m : ℝ) / N * Real.exp (-1)) ^ m * q ^ (-s) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = q + N := ⟨_, rfl⟩
  have x0 : 0 < x := by linarith only [hx, hq, hN]
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have r0 := rise_pos hs m
  have sm : 0 < s + m := by linarith only [hs, m0]
  rw [← hx]
  have p1 : 0 < x ^ (-s - (m : ℝ)) := Real.rpow_pos_of_pos x0 _
  have p2 : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq _
  have p3 : 0 < ((m : ℝ) / N * Real.exp (-1)) ^ m := by positivity
  rw [← Real.log_le_log_iff (mul_pos r0 p1) (mul_pos p3 p2), Real.log_mul r0.ne' p1.ne', Real.log_mul p3.ne' p2.ne',
    Real.log_rpow x0, Real.log_rpow hq, Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div m0.ne' hN.ne']
  have h1 := log_rise hs m
  have a1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < q * (s + m) / (s * x) by positivity)) hs.le
  have a2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < N * (s + m) / (m * x) by positivity)) m0.le
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq.ne' sm.ne', Real.log_mul hs.ne' x0.ne'] at a1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hN.ne' sm.ne', Real.log_mul m0.ne' x0.ne'] at a2
  have e : s * (q * (s + m) / (s * x) - 1) + m * (N * (s + m) / (m * x) - 1) = 0 := by
    field_simp; rw [hx]; ring
  linarith only [h1, a1, a2, e]

/-! ## The corrections -/

/-- `g_k`. -/
noncomputable def gk (a v : ℝ) (k : ℕ) : ℝ := (a + (2 * k - 1 : ℝ) * v) * (a + (2 * k : ℝ) * v)

/-- `b_1 + g_k(b_2 + g_(k+1)(…))`. -/
noncomputable def em (a v : ℝ) : List ℝ → ℕ → ℝ
  | [], _ => 0
  | b :: l, k => b + gk a v k * em a v l (k + 1)

/-- `B_2k/(2k)!`, `k = 1, …, 13`. -/
def bq : List ℚ := [1 / 12, -1 / 720, 1 / 30240, -1 / 1209600, 1 / 47900160, -691 / 1307674368000, 1 / 74724249600,
  -3617 / 10670622842880000, 43867 / 5109094217170944000, -174611 / 802857662698291200000,
  77683 / 14101100039391805440000, -236364091 / 1693824136731743669452800000, 657931 / 186134520519971831808000000]

/-- `Π_{i < m} (a + iv)`. -/
noncomputable def pr (a v : ℝ) (m : ℕ) : ℝ := ∏ i ∈ range m, (a + (i : ℝ) * v)

theorem pr_one (a v : ℝ) : pr a v 1 = a := by simp [pr]

theorem pr_add (a v : ℝ) (k : ℕ) : pr a v (2 * k + 1) * gk a v (k + 1) = pr a v (2 * k + 3) := by
  unfold pr gk
  rw [show 2 * k + 3 = 2 * k + 1 + 1 + 1 by ring, prod_range_succ _ (2 * k + 1 + 1), prod_range_succ _ (2 * k + 1)]
  push_cast; ring

theorem pr_rise {s x : ℝ} (hx : 0 < x) (m : ℕ) :
    rise s m * x ^ (-s - (m : ℝ)) = x ^ (-s) * pr (s / x) (1 / x) m := by
  rw [Real.rpow_sub hx, Real.rpow_natCast]
  have : rise s m = pr (s / x) (1 / x) m * x ^ m := by
    induction m with
    | zero => simp [pr, rise]
    | succ m ih =>
      rw [rise_succ, ih, pr, pr, prod_range_succ _ m, pow_succ]
      field_simp
  rw [this]; field_simp

/-- The corrections, multiplied out. -/
theorem em_sum (a v b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : ℝ) :
    a * em a v [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13] 1 =
      b1 * pr a v 1 + b2 * pr a v 3 + b3 * pr a v 5 + b4 * pr a v 7 + b5 * pr a v 9 + b6 * pr a v 11 +
        b7 * pr a v 13 + b8 * pr a v 15 + b9 * pr a v 17 + b10 * pr a v 19 + b11 * pr a v 21 + b12 * pr a v 23 +
        b13 * pr a v 25 := by
  rw [← pr_add a v 11, ← pr_add a v 10, ← pr_add a v 9, ← pr_add a v 8, ← pr_add a v 7, ← pr_add a v 6,
    ← pr_add a v 5, ← pr_add a v 4, ← pr_add a v 3, ← pr_add a v 2, ← pr_add a v 1, ← pr_add a v 0]
  simp only [em, Nat.mul_zero, Nat.zero_add, pr_one, Nat.reduceAdd]
  ring

/-! ## The formula -/

private theorem bern_val {j : ℕ} (hj : j < 27) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 27).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 27) =
    [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730, 0, 7 / 6, 0, -3617 / 510, 0,
      43867 / 798, 0, -174611 / 330, 0, 854513 / 138, 0, -236364091 / 2730, 0, 8553103 / 6] := by
  decide +kernel

/-- The coefficient `B_(j+2)/(j+2)!` of the general formula. -/
private theorem coef : ∀ j < 25, ((bernoulli (j + 2) : ℚ) / ((j + 2)! : ℚ)) =
    (if j % 2 = 0 then bq.getD (j / 2) 0 else 0) := by
  intro j hj
  have h := bern_val (j := j + 2) (by omega) (by omega)
  rw [bvals] at h
  have h' := Rat.cast_injective (α := ℝ) h
  rw [h']
  interval_cases j <;> simp [bq, Nat.factorial] <;> norm_num

/-- **Euler–Maclaurin**, as the program has it. -/
theorem hz_em13 {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    |hz s x - x ^ (-s) * (x / (s - 1) + 1 / 2 + s / x * em (s / x) (1 / x) (bq.map (fun q : ℚ => (q : ℝ))) 1)| ≤
      11 / 10 / 2 ^ 67 * (rise s 25 * x ^ (-s - ((25 : ℕ) : ℝ))) := by
  have h := FloatLib.Numerics.abs_hasSum_rpow_sub_le hs hx (k := 13) (by norm_num) (FloatLib.Numerics.hasSum_zeta hs hx)
  have e1 : ∑ j ∈ range (2 * 13 - 1), (bernoulli (j + 2) : ℝ) / ((j + 2)! : ℝ) * (∏ i ∈ range (j + 1), (s + (i : ℝ))) *
      x ^ (-s - ((j + 1 : ℕ) : ℝ)) =
      ∑ j ∈ range 25, (((if j % 2 = 0 then bq.getD (j / 2) 0 else 0 : ℚ)) : ℝ) * (x ^ (-s) * pr (s / x) (1 / x) (j + 1)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [← coef j (mem_range.1 hj), ← pr_rise hx (j + 1), rise]
    push_cast; ring
  rw [e1] at h
  have e2 : ∑ j ∈ range 25, (((if j % 2 = 0 then bq.getD (j / 2) 0 else 0 : ℚ)) : ℝ) * (x ^ (-s) * pr (s / x) (1 / x) (j + 1)) =
      x ^ (-s) * (s / x * em (s / x) (1 / x) (bq.map (fun q : ℚ => (q : ℝ))) 1) := by
    simp only [bq, List.map_cons, List.map_nil]
    rw [em_sum]
    simp only [sum_range_succ, sum_range_zero, Nat.reduceMod, Nat.reduceDiv, List.getD_cons_succ, List.getD_cons_zero,
      Nat.reduceAdd, ite_true, one_ne_zero, ite_false, Rat.cast_zero, zero_mul, add_zero, zero_add]
    push_cast
    ring
  rw [e2] at h
  have e3 : x ^ (1 - s) = x ^ (-s) * x := by
    rw [show 1 - s = -s + 1 by ring, Real.rpow_add_one hx.ne']
  rw [e3] at h
  have hpi : (4 : ℝ) / (2 * Real.pi) ^ 26 ≤ 11 / 10 / 2 ^ 67 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 26
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have T0 : 0 ≤ rise s 25 * x ^ (-s - ((25 : ℕ) : ℝ)) :=
    mul_nonneg (rise_pos (by linarith only [hs]) _).le (Real.rpow_nonneg hx.le _)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq_of_le (mul_assoc _ _ _) (mul_le_mul_of_nonneg_right hpi T0)))
  congr 1
  ring

end Mathri.Special.Zeta
