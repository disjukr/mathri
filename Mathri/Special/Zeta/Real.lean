/-
The Hurwitz zeta function `ζ(s, a) = Σ_{n ≥ 0} (n + a)^-s` for `s > 1`, `a > 0`: its Euler–Maclaurin
formula with the corrections to `B_12` (`hz_em`), and what makes the truncation error relative to the
first term uniformly in `s` and `a` (`rise_le`): with `x = a + N`,

    (s)_{2k-1}·x^(-s-2k+1) ≤ ((2k-1)/N)^(2k-1)·e^-k·a^-s.

By the mean of the factors the product is at most `((s + k - 1)/x)^(2k-1)`; with `y = N(s + k - 1)/((2k-1)x)`,
`y ≤ e^(y-1)` and `(a/x)^s = (1 - N/x)^s ≤ e^(-sN/x)`.
-/
module

public import FloatLib.Numerics.SpecialFunctions.Zeta
import FloatLib.Numerics.SpecialFunctions.HurwitzZeta
import FloatLib.Numerics.Enclosure.Special.Zeta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Zeta

open Finset
open scoped Nat

/-- `ζ(s, a)`. -/
noncomputable abbrev hz (s a : ℝ) : ℝ := FloatLib.Numerics.zeta s a

/-- `s(s+1)…(s+n-1)`. -/
noncomputable def rise (s : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (s + (i : ℝ))

theorem rise_succ (s : ℝ) (n : ℕ) : rise s (n + 1) = rise s n * (s + n) := prod_range_succ _ _

theorem rise_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < rise s n :=
  prod_pos fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith only [hs, this]

/-! ## The bound -/

/-- The mean of the factors. -/
private theorem rise_mean {s : ℝ} (hs : 0 < s) : ∀ (k : ℕ) (c : ℝ), 0 ≤ c →
    ∏ i ∈ range (2 * k + 1), (s + c + (i : ℝ)) ≤ (s + c + k) ^ (2 * k + 1)
  | 0, c, _ => by simp
  | k + 1, c, hc => by
    have ih := rise_mean hs k (c + 1) (by linarith only [hc])
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, prod_range_succ, prod_range_succ']
    have e : ∏ i ∈ range (2 * k + 1), (s + c + ((i + 1 : ℕ) : ℝ)) = ∏ i ∈ range (2 * k + 1), (s + (c + 1) + (i : ℝ)) :=
      prod_congr rfl fun i _ => by push_cast; ring
    rw [e, show s + (c + 1) + (k : ℝ) = s + c + ((k + 1 : ℕ) : ℝ) by push_cast; ring] at *
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (s + c + ((0 : ℕ) : ℝ)) * (s + c + ((2 * k + 1 + 1 : ℕ) : ℝ)) ≤ (s + c + ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      push_cast; nlinarith only [sq_nonneg ((k : ℝ) + 1)]
    have p0 : 0 ≤ ∏ i ∈ range (2 * k + 1), (s + (c + 1) + (i : ℝ)) :=
      prod_nonneg fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith only [this, hs, hc]
    have q0 : 0 ≤ (s + c + ((0 : ℕ) : ℝ)) * (s + c + ((2 * k + 1 + 1 : ℕ) : ℝ)) := by push_cast; positivity
    have := mul_le_mul ih h2 q0 (by positivity)
    calc _ = (∏ i ∈ range (2 * k + 1), (s + (c + 1) + (i : ℝ))) *
          ((s + c + ((0 : ℕ) : ℝ)) * (s + c + ((2 * k + 1 + 1 : ℕ) : ℝ))) := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- **The bound**, `x = a + N`. -/
theorem rise_le {s a N : ℝ} (hs : 0 < s) (ha : 0 < a) (hN : 0 < N) (k : ℕ) :
    rise s (2 * k + 1) * (a + N) ^ (-s - ((2 * k + 1 : ℕ) : ℝ)) ≤
      ((2 * k + 1 : ℕ) / N) ^ (2 * k + 1) * Real.exp (-((k : ℝ) + 1)) * a ^ (-s) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a + N := ⟨_, rfl⟩
  have x0 : 0 < x := by linarith only [hx, ha, hN]
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * k + 1 := ⟨_, rfl⟩
  have hnR : (n : ℝ) = 2 * k + 1 := by rw [hn]; push_cast; ring
  have n0 : (0 : ℝ) < n := by rw [hnR]; linarith only [k0]
  have m := rise_mean hs k 0 le_rfl
  simp only [add_zero] at m
  rw [← hn] at m
  rw [← hx, ← hn]
  change rise s n ≤ (s + k) ^ n at m
  -- `y ≤ e^(y-1)`, to the `n`th
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = N * (s + k) / (n * x) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have e1 : y ^ n ≤ Real.exp (n * (y - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ y0 (by have := Real.add_one_le_exp (y - 1); linarith only [this]) n
  have e2 : (s + k) ^ n = (n / N) ^ n * x ^ n * y ^ n := by
    rw [hy, ← mul_pow, ← mul_pow]; congr 1; field_simp
  -- `(a/x)^s ≤ e^(-sN/x)`
  have e3 : x ^ (-s) ≤ Real.exp (-(s * N / x)) * a ^ (-s) := by
    have h1 : a / x ≤ Real.exp (-(N / x)) := by
      have := Real.add_one_le_exp (-(N / x))
      have e : a / x = -(N / x) + 1 := by rw [hx] at x0 ⊢; field_simp; ring
      linarith only [this, e]
    have h2 : (a / x) ^ s ≤ Real.exp (-(s * N / x)) := by
      refine (Real.rpow_le_rpow (by positivity) h1 hs.le).trans (le_of_eq ?_)
      rw [← Real.exp_mul]; congr 1; ring
    have h3 : x ^ (-s) = (a / x) ^ s * a ^ (-s) := by
      rw [Real.div_rpow ha.le x0.le, Real.rpow_neg x0.le, Real.rpow_neg ha.le]
      have : a ^ s ≠ 0 := (Real.rpow_pos_of_pos ha s).ne'
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha.le _)
  have e4 : x ^ (-s - (n : ℝ)) * x ^ n = x ^ (-s) := by
    rw [Real.rpow_sub x0, Real.rpow_natCast]; field_simp
  have e5 : (n : ℝ) * (y - 1) + -(s * N / x) ≤ -((k : ℝ) + 1) := by
    have h1 : (n : ℝ) * (y - 1) + -(s * N / x) = N / x * k - n := by rw [hy]; field_simp; ring
    have h2 : N / x ≤ 1 := by rw [div_le_one x0]; linarith only [hx, ha]
    have h3 := mul_le_mul_of_nonneg_right h2 k0
    rw [h1, hnR]; linarith only [h3]
  have xp : 0 < x ^ (-s - (n : ℝ)) := Real.rpow_pos_of_pos x0 _
  have A0 : (0 : ℝ) ≤ (n / N) ^ n := by positivity
  calc rise s n * x ^ (-s - (n : ℝ)) ≤ (s + k) ^ n * x ^ (-s - (n : ℝ)) := mul_le_mul_of_nonneg_right m xp.le
    _ = (n / N) ^ n * (y ^ n * (x ^ (-s - (n : ℝ)) * x ^ n)) := by rw [e2]; ring
    _ = (n / N) ^ n * (y ^ n * x ^ (-s)) := by rw [e4]
    _ ≤ (n / N) ^ n * (Real.exp (n * (y - 1)) * (Real.exp (-(s * N / x)) * a ^ (-s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 e3 (Real.rpow_nonneg x0.le _) (Real.exp_pos _).le) A0
    _ = (n / N) ^ n * (Real.exp (n * (y - 1) + -(s * N / x)) * a ^ (-s)) := by rw [Real.exp_add]; ring
    _ ≤ (n / N) ^ n * (Real.exp (-((k : ℝ) + 1)) * a ^ (-s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 e5) (Real.rpow_nonneg ha.le _)) A0
    _ = _ := by ring

/-! ## The formula -/

private theorem bern_val {j : ℕ} (hj : j < 15) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 15).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 15) =
    [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730, 0, 7 / 6] := by
  decide +kernel

/-- The corrections: `Σ_{j ≤ 6} B_2j/(2j)!·(s)_{2j-1}·x^(-s-2j+1)`. -/
noncomputable def corr (s x : ℝ) : ℝ :=
  1 / 12 * (rise s 1 * x ^ (-s - ((1 : ℕ) : ℝ))) - 1 / 720 * (rise s 3 * x ^ (-s - ((3 : ℕ) : ℝ))) +
    1 / 30240 * (rise s 5 * x ^ (-s - ((5 : ℕ) : ℝ))) - 1 / 1209600 * (rise s 7 * x ^ (-s - ((7 : ℕ) : ℝ))) +
    1 / 47900160 * (rise s 9 * x ^ (-s - ((9 : ℕ) : ℝ))) -
    691 / 1307674368000 * (rise s 11 * x ^ (-s - ((11 : ℕ) : ℝ)))

/-- **Euler–Maclaurin**: the next correction and the remainder are at most `(4/(2π)^14 + 1/14!·7/6)` of the
next term. -/
theorem hz_em {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    |hz s x - (x ^ (1 - s) / (s - 1) + x ^ (-s) / 2 + corr s x)| ≤
      1 / 2 ^ 34 * (rise s 13 * x ^ (-s - ((13 : ℕ) : ℝ))) := by
  have h := FloatLib.Numerics.abs_hasSum_rpow_sub_le hs hx (k := 7) (by norm_num) (FloatLib.Numerics.hasSum_zeta hs hx)
  change |hz s x - _| ≤ _ * rise s 13 * x ^ (-s - ((13 : ℕ) : ℝ)) at h
  simp only [show 2 * 7 - 1 = 13 from rfl, sum_range_succ, sum_range_zero, zero_add] at h
  change |hz s x - (_ + _ + (_ * rise s 1 * _ + _ * rise s 2 * _ + _ * rise s 3 * _ + _ * rise s 4 * _ + _ * rise s 5 * _ +
    _ * rise s 6 * _ + _ * rise s 7 * _ + _ * rise s 8 * _ + _ * rise s 9 * _ + _ * rise s 10 * _ + _ * rise s 11 * _ +
    _ * rise s 12 * _ + _ * rise s 13 * _))| ≤ _ at h
  rw [bern_val (j := 2) (by norm_num) (by norm_num), bern_val (j := 1 + 2) (by norm_num) (by norm_num),
    bern_val (j := 2 + 2) (by norm_num) (by norm_num), bern_val (j := 3 + 2) (by norm_num) (by norm_num),
    bern_val (j := 4 + 2) (by norm_num) (by norm_num), bern_val (j := 5 + 2) (by norm_num) (by norm_num),
    bern_val (j := 6 + 2) (by norm_num) (by norm_num), bern_val (j := 7 + 2) (by norm_num) (by norm_num),
    bern_val (j := 8 + 2) (by norm_num) (by norm_num), bern_val (j := 9 + 2) (by norm_num) (by norm_num),
    bern_val (j := 10 + 2) (by norm_num) (by norm_num), bern_val (j := 11 + 2) (by norm_num) (by norm_num),
    bern_val (j := 12 + 2) (by norm_num) (by norm_num), bvals] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.factorial, Nat.succ_eq_add_one, Nat.reduceMul,
    Rat.cast_zero, zero_div, zero_mul, add_zero] at h
  push_cast at h
  unfold corr
  have T0 : 0 ≤ rise s 13 * x ^ (-s - ((13 : ℕ) : ℝ)) :=
    mul_nonneg (rise_pos (by linarith only [hs]) _).le (Real.rpow_nonneg hx.le _)
  have hpi : (4 : ℝ) / (2 * Real.pi) ^ 14 ≤ 1 / 2 ^ 35 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
    have := pow_le_pow_left₀ (by norm_num) h6 14
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    norm_num
  have h2 := h.trans (le_of_eq_of_le (mul_assoc _ _ _) (mul_le_mul_of_nonneg_right hpi T0))
  push_cast at h2 T0 ⊢
  simp only [mul_assoc] at h2
  generalize rise s 13 * x ^ (-s - (13 : ℝ)) = T at h2 T0 ⊢
  generalize rise s 1 * x ^ (-s - (1 : ℝ)) = T1 at h2 ⊢
  generalize rise s 3 * x ^ (-s - (3 : ℝ)) = T3 at h2 ⊢
  generalize rise s 5 * x ^ (-s - (5 : ℝ)) = T5 at h2 ⊢
  generalize rise s 7 * x ^ (-s - (7 : ℝ)) = T7 at h2 ⊢
  generalize rise s 9 * x ^ (-s - (9 : ℝ)) = T9 at h2 ⊢
  generalize rise s 11 * x ^ (-s - (11 : ℝ)) = T11 at h2 ⊢
  generalize x ^ (1 - s) / (s - 1) = M at h2 ⊢
  generalize x ^ (-s) = H at h2 ⊢
  clear h hpi
  rw [abs_le] at h2 ⊢
  constructor <;> linarith only [h2.1, h2.2, T0]

end Mathri.Special.Zeta
