/-
`ψ₁` over the reals for the binary64 `trigamma`:

* `psi1_ser`: its asymptotic series in `q = 1/a`, within `15·q^17`;
* `abs_psi1_expand_le`: `ψ₁(c + h) = Σ_{j<N} (-1)^j (j + 1) ζ(j + 2, c) h^j + E` for `|h| ≤ r ≤ c/8`, with the Hurwitz zeta
  function `Mathri.Real.hz`.
-/
module

public import Mathri.Special.Trigamma.Spec
public import Mathri.Real.LogGamma
import FloatLib.Numerics.Enclosure.Special.Bernoulli
import FloatLib.Numerics.SpecialFunctions.HurwitzZeta

@[expose] public section

namespace Mathri.Special.Trigamma

open Finset Mathri.Real

theorem psi1_hz (x : ℝ) : psi1 x = hz 2 x := rfl

/-! ## Large arguments -/

private theorem bern_val {j : ℕ} (hj : j < 17) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 17).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 17) =
    [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730, 0, 7 / 6, 0, -3617 / 510] := by
  decide +kernel

/-- The series in `w = q²`, without its first factor `q³`. -/
noncomputable def serR (w : ℝ) : ℝ :=
  1 / 6 + w * (-1 / 30 + w * (1 / 42 + w * (-1 / 30 + w * (5 / 66 + w * (-691 / 2730 + w * (7 / 6 + w * (-3617 / 510)))))))

private theorem prod_two (n : ℕ) : ∏ i ∈ range n, ((2 : ℝ) + i) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ (n + 1)]; push_cast; ring

private theorem ser_eq (q : ℝ) :
    ∑ j ∈ range (2 * 8 - 1), (bernoulli (j + 2) : ℝ) * q ^ (j + 3) = q * (q * q) * serR (q * q) := by
  simp only [show 2 * 8 - 1 = 15 from rfl, sum_range_succ, sum_range_zero]
  rw [bern_val (j := 0 + 2) (by norm_num) (by norm_num), bern_val (j := 1 + 2) (by norm_num) (by norm_num),
    bern_val (j := 2 + 2) (by norm_num) (by norm_num), bern_val (j := 3 + 2) (by norm_num) (by norm_num),
    bern_val (j := 4 + 2) (by norm_num) (by norm_num), bern_val (j := 5 + 2) (by norm_num) (by norm_num),
    bern_val (j := 6 + 2) (by norm_num) (by norm_num), bern_val (j := 7 + 2) (by norm_num) (by norm_num),
    bern_val (j := 8 + 2) (by norm_num) (by norm_num), bern_val (j := 9 + 2) (by norm_num) (by norm_num),
    bern_val (j := 10 + 2) (by norm_num) (by norm_num), bern_val (j := 11 + 2) (by norm_num) (by norm_num),
    bern_val (j := 12 + 2) (by norm_num) (by norm_num), bern_val (j := 13 + 2) (by norm_num) (by norm_num),
    bern_val (j := 14 + 2) (by norm_num) (by norm_num), bvals]
  unfold serR
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
  push_cast
  ring

private theorem rpow_q {a : ℝ} (a0 : 0 < a) (n : ℕ) : a ^ (-2 - ((n : ℕ) : ℝ)) = (1 / a) ^ (n + 2) := by
  rw [show -2 - (n : ℝ) = -((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg a0.le, Real.rpow_natCast, one_div, inv_pow]

/-- **The asymptotic series**, from eight terms. -/
theorem psi1_ser {a : ℝ} (a0 : 0 < a) :
    |psi1 a - (1 / a + 1 / a * (1 / a) / 2 + 1 / a * (1 / a * (1 / a)) * serR (1 / a * (1 / a)))| ≤ 15 * (1 / a) ^ 17 := by
  have hs : HasSum (fun i : ℕ => ((i : ℝ) + a) ^ (-2 : ℝ)) (psi1 a) := by
    refine (summable_hz (le_refl 2) a0).hasSum.congr_fun ?_
    intro i
    have : (0 : ℝ) < i + a := by positivity
    rw [Real.rpow_neg this.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div, add_comm]
  have h := FloatLib.Numerics.abs_hasSum_rpow_sub_le (s := 2) (by norm_num) a0 (k := 8) (by norm_num) hs
  have e1 : ∑ j ∈ range (2 * 8 - 1), (bernoulli (j + 2) : ℝ) / ((j + 2).factorial : ℝ) *
      (∏ i ∈ range (j + 1), ((2 : ℝ) + (i : ℝ))) * a ^ (-2 - ((j + 1 : ℕ) : ℝ)) =
      ∑ j ∈ range (2 * 8 - 1), (bernoulli (j + 2) : ℝ) * (1 / a) ^ (j + 3) := by
    refine sum_congr rfl fun j _ => ?_
    rw [prod_two, rpow_q a0]
    have : ((j + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl]
    field_simp
  rw [e1, ser_eq, prod_two, rpow_q a0, show a ^ (1 - 2 : ℝ) = 1 / a by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div],
    show a ^ (-2 : ℝ) = 1 / a * (1 / a) by
      have := rpow_q a0 0; rw [Nat.cast_zero, sub_zero] at this; rw [this]; ring] at h
  rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hπ : (6283 / 1000 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
  have p1 := pow_le_pow_left₀ (by norm_num) hπ (2 * 8)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p1 (by norm_num))
  norm_num [Nat.factorial]

/-! ## The expansion around a point -/

private theorem rem_eq {a h : ℝ} (ha : a ≠ 0) (hah : a + h ≠ 0) : ∀ N : ℕ,
    1 / (a + h) ^ 2 - ∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * h ^ j * (1 / a ^ (j + 2)) =
      (-1) ^ N * h ^ N * (((N : ℝ) + 1) * a + N * h) / (a ^ (N + 1) * (a + h) ^ 2)
  | 0 => by simp; field_simp
  | N + 1 => by
    rw [sum_range_succ, ← sub_sub, rem_eq ha hah N]
    have : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by ring
    rw [this]
    push_cast
    field_simp
    ring

/-- **The expansion of `ψ₁` around `c`.** -/
theorem abs_psi1_expand_le {c h r : ℝ} (hc : 0 < c) (hr : |h| ≤ r) (hrc : 8 * r ≤ c) (N : ℕ) :
    |psi1 (c + h) - ∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * hz (j + 2) c * h ^ j| ≤
      |h| ^ N * (2 * ((N : ℝ) + 1) * hz (N + 2) c) := by
  have hh := abs_le.1 hr
  have hr0 : 0 ≤ r := (abs_nonneg h).trans hr
  have hch : 0 < c + h := by linarith only [hh.1, hrc, hc, hr0]
  have hcm : ∀ m : ℕ, 0 < c + m := fun m => by positivity
  have hle : ∀ m : ℕ, c ≤ c + m := fun m => by have := Nat.cast_nonneg (α := ℝ) m; linarith only [this]
  set B := |h| ^ N * (2 * ((N : ℝ) + 1)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hR : ∀ m : ℕ, |1 / (c + h + m) ^ 2 - ∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * h ^ j * (1 / (c + m) ^ (j + 2))| ≤
      B * (1 / (c + m) ^ (N + 2)) := by
    intro m
    set a := c + m with ha
    have a0 := hcm m
    have h8 : 8 * r ≤ a := hrc.trans (hle m)
    have hp : 7 / 8 * a ≤ a + h := by linarith only [hh.1, h8]
    have hp0 : 0 < a + h := lt_of_lt_of_le (by positivity) hp
    rw [show c + h + m = a + h by rw [ha]; ring, rem_eq a0.ne' hp0.ne' N, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_pow, abs_of_pos (show 0 < a ^ (N + 1) * (a + h) ^ 2 by positivity)]
    have n1 : |((N : ℝ) + 1) * a + N * h| ≤ ((N : ℝ) + 1) * (9 / 8 * a) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos a0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1), Nat.abs_cast]
      have h9 : |h| ≤ a / 8 := by linarith only [hr, h8]
      have := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α := ℝ) N)
      have e : (N : ℝ) * (a / 8) ≤ ((N : ℝ) + 1) * (a / 8) := mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
      linarith only [this, e]
    have d1 : 49 / 64 * a ^ 2 ≤ (a + h) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hp 2
      linarith only [this]
    calc |h| ^ N * |((N : ℝ) + 1) * a + N * h| / (a ^ (N + 1) * (a + h) ^ 2)
        ≤ |h| ^ N * (((N : ℝ) + 1) * (9 / 8 * a)) / (a ^ (N + 1) * (49 / 64 * a ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left n1 (by positivity)) (by positivity)
            (mul_le_mul_of_nonneg_left d1 (by positivity))
      _ = 72 / 49 * (|h| ^ N * ((N : ℝ) + 1)) * (1 / a ^ (N + 2)) := by field_simp; ring
      _ ≤ B * (1 / a ^ (N + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ |h| ^ N * ((N : ℝ) + 1) := by positivity
          rw [hB]; linarith only [this]
  have s0 := (summable_hz (le_refl 2) hch).hasSum
  have s1 : HasSum (fun m : ℕ => ∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * h ^ j * (1 / (c + m) ^ (j + 2)))
      (∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * h ^ j * hz (j + 2) c) :=
    hasSum_sum fun j _ => (summable_hz (by omega) hc).hasSum.mul_left _
  have s2 := (summable_hz (k := N + 2) (by omega) hc).hasSum.mul_left B
  have e : ∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * hz (j + 2) c * h ^ j =
      ∑ j ∈ range N, (-1) ^ j * ((j : ℝ) + 1) * h ^ j * hz (j + 2) c := sum_congr rfl fun j _ => by ring
  have k := tsum_of_norm_bounded s2 (fun m => by rw [Real.norm_eq_abs]; exact hR m)
  rw [(s0.sub s1).tsum_eq, Real.norm_eq_abs] at k
  rw [e]
  refine k.trans (le_of_eq ?_)
  change B * hz (N + 2) c = _
  rw [hB]; ring

end Mathri.Special.Trigamma
