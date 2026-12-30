/-
The ratios `α_n/(β_(n-1)·β_n)` of the fraction for two parameters of at least 8, up to the mean and outside the region of `S` (`f2r_le`, `f2r_ge`).
-/
module

public import Mathri.Special.BetaincReg.Frac
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

/-- Where the fraction is used: `w = (b·x - a·(1-x))/(b·x + a·(1-x))`. -/
structure F2In (a b x w : ℝ) : Prop where
  a8 : 8 ≤ a
  b8 : 8 ≤ b
  x0 : 0 < x
  x1 : x < 1
  hw : b * x - a * (1 - x) = w * (b * x + a * (1 - x))
  w0 : w ≤ 0
  h : a < 32 ∨ b < 32 ∨ w ≤ -(37 / 250) ∨ 69 / 5 * (1 / a + 1 / b) ≤ 2 * w ^ 2

variable {a b x w : ℝ}

/-- `a - (a + b)·x`. -/
noncomputable def f2L (a b x : ℝ) : ℝ := a - (a + b) * x

theorem F2In.L0 (h : F2In a b x w) : 0 ≤ f2L a b x := by
  have := mul_nonneg (neg_nonneg.2 h.w0) (add_pos (mul_pos (by linarith [h.b8] : 0 < b) h.x0) (mul_pos (by linarith [h.a8] : 0 < a) (by linarith [h.x1] : 0 < 1 - x))).le
  unfold f2L; linarith [h.hw]

/-- `β_n` from below. -/
theorem f2bt_ge (h : F2In a b x w) {n : ℕ} {M : ℝ} (hM : M ≤ 2 * n + 1 + f2L a b x) : (a + n) / (a + 2 * n + 1) * M ≤ bt a b x n := by
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := h
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have d0 : 0 < a + 2 * n + 1 := by linarith
  have g0 : 0 ≤ (a + n) / (a + 2 * n + 1) := by positivity
  refine (mul_le_mul_of_nonneg_left hM g0).trans ?_
  have key : 0 ≤ n * (1 + (b - n) * x / (a + 2 * n - 1) - (a + n) / (a + 2 * n + 1) * x) := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e]; simp
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast e
    have d1 : 0 < a + 2 * n - 1 := by linarith
    refine mul_nonneg n0 ?_
    have e1 : (a + n) / (a + 2 * n + 1) * x ≤ (a + n) / (a + 2 * n - 1) * x := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by linarith) d1 (by linarith)) x0.le
    have e2 : ((a + n) - (b - n)) * x / (a + 2 * n - 1) ≤ 1 := by
      rw [div_le_one d1]
      rcases le_total 0 ((a + n) - (b - n)) with s | s
      · exact (mul_le_of_le_one_right s x1.le).trans (by linarith)
      · exact (mul_nonpos_of_nonpos_of_nonneg s x0.le).trans d1.le
    have e3 : ((a + n) - (b - n)) * x / (a + 2 * n - 1) = (a + n) / (a + 2 * n - 1) * x - (b - n) * x / (a + 2 * n - 1) := by ring
    linarith
  have e : bt a b x n = (a + n) / (a + 2 * n + 1) * (2 * n + 1 + f2L a b x) + n * (1 + (b - n) * x / (a + 2 * n - 1) - (a + n) / (a + 2 * n + 1) * x) := by
    unfold bt f2L; ring
  rw [e]; linarith

/-- The same with half of `n` more, for `x ≤ 1/2` and `n ≤ b`. -/
theorem f2bt_ge' (h : F2In a b x w) (hx : x ≤ 1 / 2) {n : ℕ} (hn : (n : ℝ) ≤ b) : (a + n) / (a + 2 * n + 1) * (2 * n + 1 + n / 2) ≤ bt a b x n := by
  have L0 := h.L0
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := h
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have d0 : 0 < a + 2 * n + 1 := by linarith
  have g0 : 0 ≤ (a + n) / (a + 2 * n + 1) := by positivity
  have g1 : (a + n) / (a + 2 * n + 1) ≤ 1 := by rw [div_le_one d0]; linarith
  have t : 0 ≤ n * (b - n) * x / (a + 2 * n - 1) := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e]; simp
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast e
    exact div_nonneg (mul_nonneg (mul_nonneg n0 (by linarith)) x0.le) (by linarith)
  have p1 := mul_nonneg g0 L0
  have p2 := mul_nonneg (mul_nonneg g0 n0) (show 0 ≤ 1 / 2 - x by linarith)
  have p3 := mul_nonneg n0 (sub_nonneg.2 g1)
  unfold bt
  unfold f2L at p1
  generalize (a + n) / (a + 2 * n + 1) = g at *
  linarith

/-- `α_n` against the two factors. -/
theorem f2al_le (h : F2In a b x w) {n : ℕ} (hn : 1 ≤ n) (hb : (n : ℝ) ≤ b) {ρ M M' : ℝ} (ρ0 : 0 ≤ ρ) (M0 : 0 ≤ M) (M0' : 0 ≤ M')
    (h1 : (a + (n - 1 : ℕ)) / (a + 2 * (n - 1 : ℕ) + 1) * M' ≤ bt a b x (n - 1 : ℕ)) (h2 : (a + n) / (a + 2 * n + 1) * M ≤ bt a b x n)
    (hM : n * ((b - n) * x * ((a + 2 * n) / (a + 2 * n - 1))) ≤ ρ * (M' * M)) : 0 ≤ al a b x n ∧ al a b x n ≤ ρ * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have L0 := h.L0
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := h
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [en] at h1 ⊢
  rw [show a + 2 * ((n : ℝ) - 1) + 1 = a + 2 * n - 1 by ring] at h1
  have d1 : 0 < a + 2 * n - 1 := by linarith
  have d2 : 0 < a + 2 * n + 1 := by linarith
  have g1 : 0 ≤ (a + (n - 1)) / (a + 2 * n - 1) := div_nonneg (by linarith) d1.le
  have g2 : 0 ≤ (a + n) / (a + 2 * n + 1) := by positivity
  have P0 : 0 ≤ (b - n) * x := mul_nonneg (by linarith) x0.le
  have N0 : 0 ≤ (a + b + (n - 1)) * x := mul_nonneg (by linarith) x0.le
  have N1 : (a + b + (n - 1)) * x ≤ a + (n - 1) := by
    have := mul_le_of_le_one_right (show 0 ≤ (n : ℝ) - 1 by linarith) x1.le
    unfold f2L at L0; linarith
  have e : al a b x n = n * ((b - n) * x) * ((a + (n - 1)) * ((a + b + (n - 1)) * x)) / (a + 2 * n - 1) ^ 2 := by unfold al; ring
  constructor
  · rw [e]; exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) P0) (mul_nonneg (by linarith) N0)) (sq_nonneg _)
  have s1 : al a b x n ≤ n * ((b - n) * x) * ((a + (n - 1)) * (a + (n - 1))) / (a + 2 * n - 1) ^ 2 := by
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left N1 (by linarith)) (mul_nonneg (by linarith) P0)) (sq_nonneg _)
  have s2 : (a + (n - 1)) * (a + (n - 1)) / (a + 2 * n - 1) ^ 2 ≤ (a + (n - 1)) / (a + 2 * n - 1) * ((a + n) / (a + 2 * n + 1)) * ((a + 2 * n) / (a + 2 * n - 1)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have q : (a + (n - 1)) * (a + 2 * n + 1) ≤ (a + n) * (a + 2 * n) := by linarith
    have := mul_le_mul_of_nonneg_left q (mul_nonneg (show 0 ≤ a + ((n : ℝ) - 1) by linarith) (pow_pos d1 2).le)
    linarith
  have s3 := mul_le_mul_of_nonneg_left s2 (mul_nonneg (show (0 : ℝ) ≤ n by linarith) P0)
  have s4 := mul_le_mul_of_nonneg_left hM (mul_nonneg g1 g2)
  have s5 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (mul_nonneg g2 M0) ((mul_nonneg g1 M0').trans h1)) ρ0
  rw [← mul_div_assoc] at s3
  refine s1.trans (s3.trans (le_trans (le_of_eq ?_) (s4.trans (le_trans (le_of_eq ?_) s5)))) <;> ring

/-- `R_(n-1)`. -/
noncomputable def f2R (n : ℕ) : ℝ := if n ≤ 7 then n * (32 - n) / ((2 * n - 1) * (2 * n + 1)) else 9 / 8

/-- What the region says of `L` where both parameters are at least 32. -/
theorem F2In.far (h : F2In a b x w) (ha : 32 ≤ a) (hb : 32 ≤ b) : 34 / 100 * (b * x) ≤ f2L a b x ∨ 24 * (b * x) ≤ f2L a b x ^ 2 := by
  have L0 := h.L0
  obtain ⟨-, -, x0, x1, hw, w0, h⟩ := h
  have p0 : 0 < b * x := mul_pos (by linarith) x0
  have q0 : 0 < a * (1 - x) := mul_pos (by linarith) (by linarith)
  have eL : f2L a b x = -(b * x - a * (1 - x)) := by unfold f2L; ring
  obtain ⟨s, hs⟩ : ∃ s, s = b * x + a * (1 - x) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = -w := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  have eL' : f2L a b x = o * s := by rw [eL, hw, ho, hs]; ring
  have ep : b * x = s * (1 - o) / 2 := by rw [ho, hs]; linarith
  have eq : a * (1 - x) = s * (1 + o) / 2 := by rw [ho, hs]; linarith
  have o0 : 0 ≤ o := by linarith
  rcases le_or_gt o (37 / 250) with c | c
  · have c' : 69 / 5 * (1 / a + 1 / b) ≤ 2 * o ^ 2 ∨ o = 37 / 250 := by
      rcases h with h | h | h | h
      · linarith
      · linarith
      · right; linarith
      · left; rw [ho, neg_sq]; exact h
    rcases c' with c' | c'
    · right
      have a0 : 0 < a := by linarith
      have b0 : 0 < b := by linarith
      have one : 1 = s * (1 - o) / 2 / b + s * (1 + o) / 2 / a := by rw [← ep, ← eq]; field_simp; ring
      have i1 : s * (1 - o) / 2 / b ≤ s * (1 + o) / 2 / b := div_le_div_of_nonneg_right (by have := mul_nonneg s0.le o0; linarith) b0.le
      have i2 : 1 ≤ s * (1 + o) / 2 * (1 / a + 1 / b) := by
        have : s * (1 + o) / 2 * (1 / a + 1 / b) = s * (1 + o) / 2 / b + s * (1 + o) / 2 / a := by ring
        linarith
      have i3 := mul_le_mul_of_nonneg_left c' (show 0 ≤ s * (1 + o) / 2 by positivity)
      have i4 : 69 / 5 ≤ s * o ^ 2 * (1 + o) := by linarith
      have so : 0 ≤ s * o ^ 2 := by positivity
      have i5 : 12 ≤ s * o ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show 1 + o ≤ 287 / 250 by linarith) so
        linarith
      rw [eL', ep]
      have := mul_le_mul_of_nonneg_left i5 s0.le
      have := mul_nonneg s0.le o0
      nlinarith
    · left; rw [eL', ep, c']; linarith
  · left; rw [eL', ep]
    have := mul_le_mul_of_nonneg_left c.le s0.le
    linarith

end Mathri.Special.BetaincReg.F64
