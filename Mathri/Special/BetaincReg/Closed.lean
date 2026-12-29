/-
The denominators `q_n` of `Mathri.Special.BetaincReg.Frac` in closed form (`qn_eq`): with `r = a + b`,

    q_n = a·(a+2)⋯(a+2n-2)·Σ_k T(n, k)·x^k,   T(n, k) = (-1)^k·(n)_k·(r+n-1)_k/((a+2n-1)_k·k!),   (z)_k = z·(z-1)⋯(z-k+1),

a hypergeometric polynomial `₂F₁(-n, 1-r-n; 1-a-2n; x)`.
-/
module

public import Mathri.Special.BetaincReg.Frac
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Mathri.Special.BetaincReg

open Finset

/-- `z·(z-1)⋯(z-k+1)`. -/
noncomputable def ff (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ff z k * (z - k)

theorem ff_succ' (z : ℝ) : ∀ k, ff (z + 1) (k + 1) = (z + 1) * ff z k
  | 0 => by simp [ff]
  | k + 1 => by rw [ff, ff_succ' z k, ff]; push_cast; ring

theorem ff_pos {z : ℝ} : ∀ {k : ℕ}, (k : ℝ) - 1 < z → 0 < ff z k
  | 0, _ => one_pos
  | k + 1, h => by push_cast at h; exact mul_pos (ff_pos (by linarith only [h])) (by linarith only [h])

theorem ff_nat_zero : ∀ {n k : ℕ}, n < k → ff n k = 0
  | n, k + 1, h => by
    rw [ff]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · rw [ff_nat_zero h, zero_mul]
    · rw [h, sub_self, mul_zero]

/-- `k!`. -/
noncomputable def fa : ℕ → ℝ
  | 0 => 1
  | k + 1 => fa k * (k + 1)

theorem fa_pos : ∀ k, 0 < fa k
  | 0 => one_pos
  | k + 1 => mul_pos (fa_pos k) (by positivity)

/-- `T(n, k)`. -/
noncomputable def tc (a r : ℝ) (n k : ℕ) : ℝ := (-1) ^ k * ff n k * ff (r + n - 1) k / (ff (a + 2 * n - 1) k * fa k)

/-- `a·(a+2)⋯(a+2n-2)`. -/
noncomputable def ka (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ka a n * (a + 2 * n)

theorem tc_zero (a r : ℝ) (n : ℕ) : tc a r n 0 = 1 := by simp [tc, ff, fa]

theorem tc_big (a r : ℝ) {n k : ℕ} (h : n < k) : tc a r n k = 0 := by rw [tc, ff_nat_zero h]; simp

/-- The part of `β_(n+1)` in `x`. -/
private noncomputable def b1 (a b n : ℝ) : ℝ := (n + 1) * (b - (n + 1)) / (a + 2 * n + 1) - (a + n + 1) * (a + b + n + 1) / (a + 2 * n + 3)
private noncomputable def a1 (a b n : ℝ) : ℝ := (a + n) * (a + b + n) * (n + 1) * (b - (n + 1)) / (a + 2 * n + 1) ^ 2

private theorem bt_eq {a : ℝ} (ha : 0 < a) (b x : ℝ) {n : ℝ} (hn : 0 ≤ n) : bt a b x (n + 1) = (a + 2 * n + 2) + b1 a b n * x := by
  have h2 : a + 2 * n + 1 ≠ 0 := by positivity
  have h3 : a + 2 * n + 3 ≠ 0 := by positivity
  unfold bt b1
  rw [show a + 2 * (n + 1) - 1 = a + 2 * n + 1 by ring, show a + 2 * (n + 1) + 1 = a + 2 * n + 3 by ring]
  field_simp; ring

private theorem al_eq (a b x n : ℝ) : al a b x (n + 1) = a1 a b n * x ^ 2 := by
  unfold al a1; rw [show a + 2 * (n + 1) - 1 = a + 2 * n + 1 by ring]; ring

private theorem step1 {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    (a + 2 * n + 2) * tc a (a + b) (n + 2) 1 = (a + 2 * n + 2) * tc a (a + b) (n + 1) 1 + b1 a b n := by
  have h2 : a + 2 * n + 1 ≠ 0 := by positivity
  have h3 : a + 2 * n + 3 ≠ 0 := by positivity
  unfold b1
  simp only [tc, ff, fa]
  push_cast
  rw [show a + 2 * ((n : ℝ) + 2) - 1 - 0 = a + 2 * n + 3 by ring, show a + 2 * ((n : ℝ) + 1) - 1 - 0 = a + 2 * n + 1 by ring]
  field_simp; ring

private theorem step2 {a : ℝ} (ha : 0 < a) (b : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (a + 2 * n) * (a + 2 * n + 2) * tc a (a + b) (n + 2) (k + 2) = (a + 2 * n) * (a + 2 * n + 2) * tc a (a + b) (n + 1) (k + 2) +
      (a + 2 * n) * b1 a b n * tc a (a + b) (n + 1) (k + 1) + a1 a b n * tc a (a + b) n k := by
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : a + 2 * n + 1 ≠ 0 := by positivity
  have h3 : a + 2 * n + 3 ≠ 0 := by positivity
  have h2 : a + 2 * n + 2 ≠ 0 := by positivity
  have h0 : a + 2 * n ≠ 0 := by positivity
  have g0 : a + 2 * n - k ≠ 0 := by have : 0 < a + 2 * n - k := by linarith only [ha, hk', n0]
                                    exact this.ne'
  have g1 : a + 2 * n + 1 - k ≠ 0 := by have : 0 < a + 2 * n + 1 - k := by linarith only [ha, hk', n0]
                                        exact this.ne'
  have fk := (fa_pos k).ne'
  have k1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have k2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  have dc0 : ff (a + 2 * n - 1) k ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; obtain rfl : k = 0 := Nat.le_zero.1 hk; simp [ff]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact (ff_pos (by linarith only [ha, hk', this])).ne'
  -- the products by those of `n`
  have en2 : ff ((n + 2 : ℕ) : ℝ) (k + 2) = (n + 2) * ((n + 1) * ff n k) := by
    rw [show ((n + 2 : ℕ) : ℝ) = (n + 1 : ℝ) + 1 by push_cast; ring, ff_succ', ff_succ']; ring
  have en1 : ff ((n + 1 : ℕ) : ℝ) (k + 1) = (n + 1) * ff n k := by push_cast; rw [ff_succ']
  have en1' : ff ((n + 1 : ℕ) : ℝ) (k + 2) = (n + 1) * ff n k * (n - k) := by rw [ff, en1]; push_cast; ring
  have er2 : ff (a + b + ((n + 2 : ℕ) : ℝ) - 1) (k + 2) = (a + b + n + 1) * ((a + b + n) * ff (a + b + n - 1) k) := by
    rw [show a + b + ((n + 2 : ℕ) : ℝ) - 1 = (a + b + n - 1 + 1) + 1 by push_cast; ring, ff_succ', ff_succ']; ring
  have er1 : ff (a + b + ((n + 1 : ℕ) : ℝ) - 1) (k + 1) = (a + b + n) * ff (a + b + n - 1) k := by
    rw [show a + b + ((n + 1 : ℕ) : ℝ) - 1 = (a + b + n - 1) + 1 by push_cast; ring, ff_succ']; ring
  have er1' : ff (a + b + ((n + 1 : ℕ) : ℝ) - 1) (k + 2) = (a + b + n) * ff (a + b + n - 1) k * (a + b + n - 1 - k) := by
    rw [ff, er1]; push_cast; ring
  have ec1' : ff (a + 2 * ((n + 1 : ℕ) : ℝ) - 1) (k + 2) = (a + 2 * n + 1) * ((a + 2 * n) * ff (a + 2 * n - 1) k) := by
    rw [show a + 2 * ((n + 1 : ℕ) : ℝ) - 1 = (a + 2 * n - 1 + 1) + 1 by push_cast; ring, ff_succ', ff_succ']; ring
  have ec1 : ff (a + 2 * ((n + 1 : ℕ) : ℝ) - 1) (k + 1) = (a + 2 * n + 1) * ((a + 2 * n) * ff (a + 2 * n - 1) k) / (a + 2 * n - k) := by
    rw [eq_div_iff g0, ← ec1']; simp only [ff]; push_cast; ring
  have ec0 : ff (a + 2 * n + 1) k = (a + 2 * n + 1) * ((a + 2 * n) * ff (a + 2 * n - 1) k) / (a + 2 * n - k) / (a + 2 * n + 1 - k) := by
    rw [eq_div_iff g1, ← ec1, ff]; push_cast; rw [show a + 2 * ((n : ℝ) + 1) - 1 = a + 2 * n + 1 by ring]
  have ec2 : ff (a + 2 * ((n + 2 : ℕ) : ℝ) - 1) (k + 2) = (a + 2 * n + 3) * ((a + 2 * n + 2) * ff (a + 2 * n + 1) k) := by
    rw [show a + 2 * ((n + 2 : ℕ) : ℝ) - 1 = (a + 2 * n + 1 + 1) + 1 by push_cast; ring, ff_succ', ff_succ']; ring
  unfold tc b1 a1
  rw [en2, en1, en1', er2, er1, er1', ec2, ec1', ec1, ec0]
  simp only [fa]; push_cast
  generalize ff (n : ℝ) k = u
  generalize ff (a + b + n - 1) k = v
  generalize ff (a + 2 * n - 1) k = w at *
  generalize fa k = f at *
  rw [pow_succ, pow_succ]
  field_simp
  ring

/-- **The closed form.** -/
theorem qn_eq {a : ℝ} (ha : 0 < a) (b x : ℝ) : ∀ n, qn a b x n = ka a n * ∑ k ∈ range (n + 1), tc a (a + b) n k * x ^ k
  | 0 => by simp [qn_zero, ka, tc_zero]
  | 1 => by
    have h : a + 1 ≠ 0 := by positivity
    rw [qn_one, sum_range_succ, sum_range_one, tc_zero]
    simp only [ka, tc, ff, fa, bt]; push_cast
    rw [show a + 2 * 1 - 1 - 0 = a + 1 by ring, show a + 2 * 0 + 1 = a + 1 by ring]
    field_simp; ring
  | n + 2 => by
    have h0 := qn_eq ha b x n
    have h1 := qn_eq ha b x (n + 1)
    have e0 : ∑ k ∈ range (n + 3), tc a (a + b) (n + 2) k * x ^ k = 1 + tc a (a + b) (n + 2) 1 * x +
        ∑ k ∈ range (n + 1), tc a (a + b) (n + 2) (k + 2) * x ^ (k + 2) := by
      rw [sum_range_succ', sum_range_succ', tc_zero]; ring
    have e1 : ∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k = 1 + tc a (a + b) (n + 1) 1 * x +
        ∑ k ∈ range (n + 1), tc a (a + b) (n + 1) (k + 2) * x ^ (k + 2) := by
      have : ∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k = ∑ k ∈ range (n + 3), tc a (a + b) (n + 1) k * x ^ k := by
        rw [sum_range_succ _ (n + 2), tc_big a (a + b) (by omega : n + 1 < n + 2)]; ring
      rw [this, sum_range_succ', sum_range_succ', tc_zero]; ring
    have e1' : ∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k = 1 +
        ∑ k ∈ range (n + 1), tc a (a + b) (n + 1) (k + 1) * x ^ (k + 1) := by
      rw [sum_range_succ', tc_zero]; ring
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have s1 := step1 ha b n
    have s2 : (a + 2 * n) * (a + 2 * n + 2) * ∑ k ∈ range (n + 1), tc a (a + b) (n + 2) (k + 2) * x ^ (k + 2) =
        (a + 2 * n) * (a + 2 * n + 2) * ∑ k ∈ range (n + 1), tc a (a + b) (n + 1) (k + 2) * x ^ (k + 2) +
        (a + 2 * n) * b1 a b n * x * ∑ k ∈ range (n + 1), tc a (a + b) (n + 1) (k + 1) * x ^ (k + 1) +
        a1 a b n * x ^ 2 * ∑ k ∈ range (n + 1), tc a (a + b) n k * x ^ k := by
      simp only [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have := step2 ha b (Nat.lt_succ_iff.1 (mem_range.1 hk))
      linear_combination x ^ (k + 2) * this
    rw [qn_two, h0, h1, bt_eq ha b x n0, al_eq, e0]
    have ex : (a + 2 * n + 2 + b1 a b n * x) * (∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k) =
        (a + 2 * n + 2) * (∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k) +
        b1 a b n * x * (∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k) := by ring
    simp only [ka]; push_cast
    rw [show n + 1 + 1 = n + 2 from rfl]
    generalize hS0 : ∑ k ∈ range (n + 1), tc a (a + b) n k * x ^ k = S0 at *
    generalize hS1 : ∑ k ∈ range (n + 2), tc a (a + b) (n + 1) k * x ^ k = S1 at *
    generalize ∑ k ∈ range (n + 1), tc a (a + b) (n + 2) (k + 2) * x ^ (k + 2) = U2 at *
    generalize ∑ k ∈ range (n + 1), tc a (a + b) (n + 1) (k + 2) * x ^ (k + 2) = U1 at *
    generalize ∑ k ∈ range (n + 1), tc a (a + b) (n + 1) (k + 1) * x ^ (k + 1) = V1 at *
    linear_combination ka a n * (a + 2 * n) * (a + 2 * n + 2) * e1 + ka a n * (a + 2 * n) * b1 a b n * x * e1' -
      ka a n * s2 - ka a n * (a + 2 * n) * x * s1

end Mathri.Special.BetaincReg
