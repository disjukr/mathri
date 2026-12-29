/-
The sizes of the corrections and of the remainder of Euler–Maclaurin's formula relatively to `ζ(s, q)`:

* from `x = q + 7` on, relatively to the first term `q^-s`, for all `s` and `q` (`corr_le`, `rem_le`);
* from `x = q ≥ 14` on, where `s ≤ .3752 q`, for the factor `a·em a v` of `v` (`corr_restT`, `rem_farT`).
-/
module

public import Mathri.Special.Zeta.F64.Corr
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64

private theorem ex : Real.exp (-1) ≤ 36788 / 100000 := by
  have := Real.exp_neg_one_lt_d9; linarith only [this]

/-- `rise_e` with a number. -/
private theorem num {s q c : ℝ} (hs : 0 < s) (hq : 0 < q) {m : ℕ} (hm : 0 < m) (h : ((m : ℝ) / 7 * (36788 / 100000)) ^ m ≤ c) :
    (q + 7) ^ (-s) * pr (s / (q + 7)) (1 / (q + 7)) m ≤ c * q ^ (-s) := by
  rw [← pr_rise (by linarith only [hq])]
  refine (rise_e hs hq (by norm_num : (0 : ℝ) < 7) hm).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq.le _))
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ m) h
  exact mul_le_mul_of_nonneg_left ex (by positivity)

private theorem bM_eq : bM = [1 * |(1 / 12 : ℝ)|, 10 * |(-1 / 720 : ℝ)|, 651 * |(1 / 30240 : ℝ)|, 651 * |(-1 / 1209600 : ℝ)|,
    2604 * |(1 / 47900160 : ℝ)|, 2604 * |(-691 / 1307674368000 : ℝ)|, 10416 * |(1 / 74724249600 : ℝ)|,
    10416 * |(-3617 / 10670622842880000 : ℝ)|, 41664 * |(43867 / 5109094217170944000 : ℝ)|,
    41664 * |(-174611 / 802857662698291200000 : ℝ)|, 166656 * |(77683 / 14101100039391805440000 : ℝ)|,
    166656 * |(-236364091 / 1693824136731743669452800000 : ℝ)|, 166656 * |(657931 / 186134520519971831808000000 : ℝ)|] := by
  simp only [bM, bR, bq, Bw, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right]
  push_cast; rfl

/-- **The corrections**, with their weights. -/
theorem corr_le {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    (q + 7) ^ (-s) * (s / (q + 7) * em (s / (q + 7)) (1 / (q + 7)) bM 1) ≤ 447 / 100000 * q ^ (-s) := by
  rw [bM_eq, em_sum]
  have h1 := num (c := 5257 / 100000) hs hq (m := 1) (by norm_num) (by norm_num)
  have h3 := num (c := 393 / 100000) hs hq (m := 3) (by norm_num) (by norm_num)
  have h5 := num (c := 13 / 10000) hs hq (m := 5) (by norm_num) (by norm_num)
  have h7 := num (c := 1 / 1000) hs hq (m := 7) (by norm_num) (by norm_num)
  have h9 := num (c := 1 / 100) hs hq (m := 9) (by norm_num) (by norm_num)
  have h11 := num (c := 1 / 100) hs hq (m := 11) (by norm_num) (by norm_num)
  have h13 := num (c := 1 / 100) hs hq (m := 13) (by norm_num) (by norm_num)
  have h15 := num (c := 1) hs hq (m := 15) (by norm_num) (by norm_num)
  have h17 := num (c := 1) hs hq (m := 17) (by norm_num) (by norm_num)
  have h19 := num (c := 1) hs hq (m := 19) (by norm_num) (by norm_num)
  have h21 := num (c := 100) hs hq (m := 21) (by norm_num) (by norm_num)
  have h23 := num (c := 100) hs hq (m := 23) (by norm_num) (by norm_num)
  have h25 := num (c := 1000) hs hq (m := 25) (by norm_num) (by norm_num)
  have p : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq _
  generalize (q + 7) ^ (-s) = Y at *
  generalize 1 / (q + 7) = w at *
  generalize q ^ (-s) = Z at *
  simp only [mul_add, mul_left_comm Y]
  norm_num [abs_of_pos, abs_of_neg]
  linarith only [h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, p]

/-- The first correction. -/
theorem corr_first {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    (q + 7) ^ (-s) * (s / (q + 7)) ≤ 5257 / 100000 * q ^ (-s) := by
  have h1 := num (c := 5257 / 100000) hs hq (m := 1) (by norm_num) (by norm_num)
  rwa [pr_one] at h1

/-- The others, with their weights. -/
theorem corr_rest {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    (q + 7) ^ (-s) * (s / (q + 7) * (em (s / (q + 7)) (1 / (q + 7)) bM 1 - 1 / 12)) ≤ 9 / 100000 * q ^ (-s) := by
  rw [mul_sub, bM_eq, em_sum]
  have h3 := num (c := 393 / 100000) hs hq (m := 3) (by norm_num) (by norm_num)
  have h5 := num (c := 13 / 10000) hs hq (m := 5) (by norm_num) (by norm_num)
  have h7 := num (c := 1 / 1000) hs hq (m := 7) (by norm_num) (by norm_num)
  have h9 := num (c := 1 / 100) hs hq (m := 9) (by norm_num) (by norm_num)
  have h11 := num (c := 1 / 100) hs hq (m := 11) (by norm_num) (by norm_num)
  have h13 := num (c := 1 / 100) hs hq (m := 13) (by norm_num) (by norm_num)
  have h15 := num (c := 1) hs hq (m := 15) (by norm_num) (by norm_num)
  have h17 := num (c := 1) hs hq (m := 17) (by norm_num) (by norm_num)
  have h19 := num (c := 1) hs hq (m := 19) (by norm_num) (by norm_num)
  have h21 := num (c := 100) hs hq (m := 21) (by norm_num) (by norm_num)
  have h23 := num (c := 100) hs hq (m := 23) (by norm_num) (by norm_num)
  have h25 := num (c := 1000) hs hq (m := 25) (by norm_num) (by norm_num)
  have p : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq _
  rw [pr_one]
  generalize (q + 7) ^ (-s) = Y at *
  generalize 1 / (q + 7) = w at *
  generalize s / (q + 7) = a at *
  generalize q ^ (-s) = Z at *
  simp only [mul_add, mul_sub, mul_left_comm Y]
  norm_num [abs_of_pos, abs_of_neg]
  linarith only [h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, p]

/-- The corrections of small arguments. -/
theorem corr_small {a v : ℝ} (a0 : 0 < a) (v0 : 0 < v) (a1 : a ≤ 12) (v1 : v ≤ 1 / 7) : a * em a v bM 1 ≤ 2 ^ 45 := by
  have h : ∀ m : ℕ, pr a v m ≤ ∏ i ∈ Finset.range m, (12 + (i : ℝ) / 7) := fun m => by
    unfold pr
    gcongr with i _
    have := mul_le_mul_of_nonneg_left v1 (Nat.cast_nonneg (α := ℝ) i)
    linarith only [this]
  rw [bM_eq, em_sum]
  have h1 := h 1
  have h3 := h 3
  have h5 := h 5
  have h7 := h 7
  have h9 := h 9
  have h11 := h 11
  have h13 := h 13
  have h15 := h 15
  have h17 := h 17
  have h19 := h 19
  have h21 := h 21
  have h23 := h 23
  have h25 := h 25
  norm_num [Finset.prod_range_succ] at h1 h3 h5 h7 h9 h11 h13 h15 h17 h19 h21 h23 h25
  norm_num [abs_of_pos, abs_of_neg]
  linarith only [h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25]

/-- Twenty factors more, for `a ≥ 12`. -/
private theorem num20 {s q c : ℝ} (hs : 0 < s) (hq : 0 < q) (ha : 12 ≤ s / (q + 7)) {m : ℕ}
    (h : (((m + 20 : ℕ) : ℝ) / 7 * (36788 / 100000)) ^ (m + 20) ≤ c * 12 ^ 20) :
    (q + 7) ^ (-s) * pr (s / (q + 7)) (1 / (q + 7)) m ≤ c * q ^ (-s) := by
  have n := num hs hq (m := m + 20) (by omega) h
  have x0 : 0 < q + 7 := by linarith only [hq]
  have v0 : 0 ≤ 1 / (q + 7) := by positivity
  have Y0 := Real.rpow_nonneg x0.le (-s)
  have p0 : 0 ≤ pr (s / (q + 7)) (1 / (q + 7)) m :=
    Finset.prod_nonneg fun i _ => add_nonneg (by linarith only [ha]) (mul_nonneg (Nat.cast_nonneg i) v0)
  have p1 : pr (s / (q + 7)) (1 / (q + 7)) m * 12 ^ 20 ≤ pr (s / (q + 7)) (1 / (q + 7)) (m + 20) := by
    unfold pr
    rw [Finset.prod_range_add]
    refine mul_le_mul_of_nonneg_left ?_ p0
    calc (12 : ℝ) ^ 20 = ∏ _i ∈ Finset.range 20, (12 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := by
        gcongr with i _
        exact le_add_of_le_of_nonneg ha (mul_nonneg (Nat.cast_nonneg _) v0)
  have k := mul_le_mul_of_nonneg_left p1 Y0
  have k2 : ((q + 7) ^ (-s) * pr (s / (q + 7)) (1 / (q + 7)) m) * 12 ^ 20 ≤ (c * q ^ (-s)) * 12 ^ 20 := by
    linarith only [k, n]
  exact le_of_mul_le_mul_right k2 (by positivity)

/-- The corrections of large arguments. -/
theorem corr_large {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (ha : 12 ≤ s / (q + 7)) :
    (q + 7) ^ (-s) * (s / (q + 7) * em (s / (q + 7)) (1 / (q + 7)) bM 1) ≤ 1 / 2 ^ 62 * q ^ (-s) := by
  rw [bM_eq, em_sum]
  have h1 := num20 (c := 1 / 2 ^ 68) hs hq ha (m := 1) (by norm_num)
  have h3 := num20 (c := 1 / 2 ^ 65) hs hq ha (m := 3) (by norm_num)
  have h5 := num20 (c := 1 / 2 ^ 61) hs hq ha (m := 5) (by norm_num)
  have h7 := num20 (c := 1 / 2 ^ 58) hs hq ha (m := 7) (by norm_num)
  have h9 := num20 (c := 1 / 2 ^ 54) hs hq ha (m := 9) (by norm_num)
  have h11 := num20 (c := 1 / 2 ^ 49) hs hq ha (m := 11) (by norm_num)
  have h13 := num20 (c := 1 / 2 ^ 45) hs hq ha (m := 13) (by norm_num)
  have h15 := num20 (c := 1 / 2 ^ 40) hs hq ha (m := 15) (by norm_num)
  have h17 := num20 (c := 1 / 2 ^ 36) hs hq ha (m := 17) (by norm_num)
  have h19 := num20 (c := 1 / 2 ^ 31) hs hq ha (m := 19) (by norm_num)
  have h21 := num20 (c := 1 / 2 ^ 26) hs hq ha (m := 21) (by norm_num)
  have h23 := num20 (c := 1 / 2 ^ 21) hs hq ha (m := 23) (by norm_num)
  have h25 := num20 (c := 1 / 2 ^ 15) hs hq ha (m := 25) (by norm_num)
  have p : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq _
  generalize (q + 7) ^ (-s) = Y at *
  generalize 1 / (q + 7) = w at *
  generalize s / (q + 7) = a at *
  generalize q ^ (-s) = Z at *
  simp only [mul_add, mul_left_comm Y]
  norm_num [abs_of_pos, abs_of_neg]
  norm_num at h1 h3 h5 h7 h9 h11 h13 h15 h17 h19 h21 h23 h25
  linarith only [h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, p]

/-- **The remainder.** -/
theorem rem_le {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    11 / 10 / 2 ^ 67 * (rise s 25 * (q + 7) ^ (-s - ((25 : ℕ) : ℝ))) ≤ 1 / 2 ^ 57 * q ^ (-s) := by
  rw [pr_rise (by linarith only [hq])]
  have h := num (c := 2 ^ 10 * (10 / 11)) hs hq (m := 25) (by norm_num) (by norm_num)
  linarith only [h]

/-! ## Without direct terms -/

/-- The products, for `s ≤ .3752 q`, `q ≥ 14`. -/
private theorem numU {a v : ℝ} (a0 : 0 < a) (v0 : 0 < v) (a1 : a ≤ 3752 / 10000) (v1 : v ≤ 1 / 14) (m : ℕ) :
    pr a v m ≤ ∏ i ∈ Finset.range m, (3752 / 10000 + (i : ℝ) / 14) := by
  have h : ∀ i : ℕ, 0 ≤ a + (i : ℝ) * v := fun i => add_nonneg a0.le (mul_nonneg (Nat.cast_nonneg i) v0.le)
  unfold pr
  gcongr with i _
  have := mul_le_mul_of_nonneg_left v1 (Nat.cast_nonneg (α := ℝ) i)
  linarith only [this]

/-- The corrections after the first, without direct terms. -/
theorem corr_restT {a v : ℝ} (a0 : 0 < a) (v0 : 0 < v) (a1 : a ≤ 3752 / 10000) (v1 : v ≤ 1 / 14) :
    a * em a v bM 1 - a / 12 ≤ 2 / 1000 := by
  have h : ∀ m : ℕ, pr a v m ≤ ∏ i ∈ Finset.range m, (3752 / 10000 + (i : ℝ) / 14) := numU a0 v0 a1 v1
  rw [bM_eq, em_sum, pr_one]
  have h3 := h 3
  have h5 := h 5
  have h7 := h 7
  have h9 := h 9
  have h11 := h 11
  have h13 := h 13
  have h15 := h 15
  have h17 := h 17
  have h19 := h 19
  have h21 := h 21
  have h23 := h 23
  have h25 := h 25
  clear h
  norm_num [Finset.prod_range_succ] at h3 h5 h7 h9 h11 h13 h15 h17 h19 h21 h23 h25
  norm_num [abs_of_pos, abs_of_neg]
  linarith only [h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25]

/-- The remainder, without direct terms. -/
theorem rem_farT {a v : ℝ} (a0 : 0 < a) (v0 : 0 < v) (a1 : a ≤ 3752 / 10000) (v1 : v ≤ 1 / 14) :
    11 / 10 / 2 ^ 67 * pr a v 25 ≤ 1 / 2 ^ 63 := by
  refine (mul_le_mul_of_nonneg_left (numU a0 v0 a1 v1 25) (by positivity)).trans ?_
  norm_num [Finset.prod_range_succ]

end Mathri.Special.Zeta.F64
