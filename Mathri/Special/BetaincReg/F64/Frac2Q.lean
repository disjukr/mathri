/-
The ratios `α_n/(β_(n-1)·β_n)` of the fraction for two parameters of at least 8: at most those of `a = ∞`, `b = 32` for `n ≤ 7`, small beyond (`f2r_le`,
`f2r_neg`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2R
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

variable {a b x w : ℝ}

theorem f2R_nn {n : ℕ} (hn : 1 ≤ n) : 0 ≤ f2R n := by
  unfold f2R
  split_ifs with h
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have n7 : (n : ℝ) ≤ 7 := by exact_mod_cast h
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  · norm_num

/-- `x·(a + 2n)/(a + 2n - 1) ≤ 1`. -/
private theorem xn (h : F2In a b x w) {n : ℕ} (hn : 1 ≤ n) : x * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 1 := by
  have L0 := h.L0
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := h
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have d1 : 0 < a + 2 * n - 1 := by linarith
  unfold f2L at L0
  rw [mul_div_assoc', div_le_one d1]
  have e : x * (a + 8) ≤ a := by have := mul_le_mul_of_nonneg_left b8 x0.le; linarith
  have e2 := mul_le_mul_of_nonneg_right e (show 0 ≤ a + 2 * (n : ℝ) by linarith)
  have s : 0 < a + 8 := by linarith
  refine le_of_mul_le_mul_right ?_ s
  have := mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) s.le
  linarith

/-- `b` below 32. -/
theorem f2r_b (h : F2In a b x w) (hb : b < 32) {n : ℕ} (hn : 1 ≤ n) (hb' : (n : ℝ) ≤ b) :
    0 ≤ al a b x n ∧ al a b x n ≤ n * (32 - n) / ((2 * n - 1) * (2 * n + 1)) * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have L0 := h.L0
  have q0 : 0 < (2 * (n : ℝ) - 1) * (2 * n + 1) := mul_pos (by linarith) (by linarith)
  refine f2al_le h hn hb' (M := 2 * n + 1) (M' := 2 * n - 1) (div_nonneg (mul_nonneg (by linarith) (by linarith)) q0.le) (by linarith) (by linarith)
    (f2bt_ge h (by rw [en]; linarith)) (f2bt_ge h (by linarith)) ?_
  rw [div_mul_cancel₀ _ q0.ne']
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (by linarith) (xn h hn)).trans (by linarith)

/-- `a` below 32. -/
private theorem f2r_a (h : F2In a b x w) (ha : a < 32) (hb : 32 ≤ b) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 26) :
    0 ≤ al a b x n ∧ al a b x n ≤ f2R n * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n26 : (n : ℝ) ≤ 26 := by exact_mod_cast hn'
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have L0 := h.L0
  obtain ⟨a8, b8, x0, x1, -, -, -⟩ := id h
  unfold f2L at L0
  have x2 : x ≤ 1 / 2 := by
    by_contra c
    have := mul_lt_mul_of_pos_left (not_le.1 c) (show 0 < a + b by linarith)
    linarith
  have M' := f2bt_ge' h x2 (n := n - 1) (by rw [en]; linarith)
  have M := f2bt_ge' h x2 (n := n) (by linarith)
  refine f2al_le h hn (by linarith) (f2R_nn hn) (by linarith) (by rw [en]; linarith) M' M ?_
  rw [en]
  have d1 : 0 < a + 2 * n - 1 := by linarith
  have p : (b - n) * x * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 33 := by
    have e1 : (b - n) * x ≤ a := by have := mul_nonneg (show (0 : ℝ) ≤ n by linarith) x0.le; have := mul_nonneg (show 0 ≤ a by linarith) x0.le; linarith
    have e2 : a * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 33 := by
      rw [mul_div_assoc', div_le_iff₀ d1]; nlinarith
    exact (mul_le_mul_of_nonneg_right e1 (div_nonneg (by linarith) d1.le)).trans e2
  refine (mul_le_mul_of_nonneg_left p (by linarith)).trans ?_
  unfold f2R
  split_ifs with c
  · clear * - hn c
    interval_cases n <;> norm_num
  · have n8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    nlinarith

/-- Both at least 32. -/
private theorem f2r_f (h : F2In a b x w) (ha : 32 ≤ a) (hb : 32 ≤ b) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 26) :
    0 ≤ al a b x n ∧ al a b x n ≤ f2R n * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n26 : (n : ℝ) ≤ 26 := by exact_mod_cast hn'
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have L0 := h.L0
  have far := h.far ha hb
  have x0 := h.x0
  have p0 : 0 < b * x := mul_pos (by linarith) x0
  refine f2al_le h hn (by linarith) (f2R_nn hn) (by linarith) (by linarith) (f2bt_ge h (M := 2 * n - 1 + f2L a b x) (by rw [en]; linarith)) (f2bt_ge h le_rfl) ?_
  have d1 : 0 < a + 2 * n - 1 := by linarith
  have p : (b - n) * x * ((a + 2 * n) / (a + 2 * n - 1)) ≤ 34 / 33 * (b * x) := by
    have e2 : (a + 2 * n) / (a + 2 * n - 1) ≤ 34 / 33 := by rw [div_le_iff₀ d1]; linarith
    have e1 : (b - n) * x ≤ b * x := mul_le_mul_of_nonneg_right (by linarith) x0.le
    exact (mul_le_mul e1 e2 (div_nonneg (by linarith) d1.le) p0.le).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left p (by linarith)).trans ?_
  generalize f2L a b x = L at *
  generalize b * x = P at *
  have ex : (2 * (n : ℝ) - 1 + L) * (2 * n + 1 + L) = (4 * n ^ 2 - 1) + 4 * n * L + L ^ 2 := by ring
  rw [ex]
  have nn : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ n1
  -- what the ratio has to be
  have r1 : 34 / 33 ≤ f2R n * (4 * (34 / 100)) ∧ 34 / 33 * n ≤ f2R n * 24 := by
    unfold f2R
    split_ifs with c
    · clear * - hn c
      interval_cases n <;> norm_num
    · constructor
      · norm_num
      · linarith
  have R0 := f2R_nn hn
  generalize f2R n = R at *
  have t0 : 0 ≤ R * (4 * n ^ 2 - 1) := mul_nonneg R0 (by linarith)
  have t1 : 0 ≤ R * (4 * n * L) := mul_nonneg R0 (mul_nonneg (by linarith) L0)
  have t2 : 0 ≤ R * L ^ 2 := mul_nonneg R0 (sq_nonneg L)
  rcases far with f | f
  · have s := mul_le_mul_of_nonneg_left f (mul_nonneg R0 (show (0 : ℝ) ≤ 4 * n by linarith))
    have s2 := mul_le_mul_of_nonneg_right r1.1 (mul_nonneg (show (0 : ℝ) ≤ n by linarith) p0.le)
    linarith
  · have s := mul_le_mul_of_nonneg_left f R0
    have s2 := mul_le_mul_of_nonneg_right r1.2 p0.le
    linarith

/-- **The ratios** where `α_n` is not negative. -/
theorem f2r_le (h : F2In a b x w) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 26) (hb : (n : ℝ) ≤ b) :
    0 ≤ al a b x n ∧ al a b x n ≤ f2R n * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  rcases le_or_gt 32 b with c | c
  · rcases le_or_gt 32 a with d | d
    · exact f2r_f h d c hn hn'
    · exact f2r_a h d c hn hn'
  · obtain ⟨h0, h1⟩ := f2r_b h c hn hb
    refine ⟨h0, ?_⟩
    unfold f2R
    split_ifs with e
    · exact h1
    · have n8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
      have L0 := h.L0
      have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      have a8 := h.a8
      have B1 := (mul_nonneg (div_nonneg (by rw [en]; linarith) (by rw [en]; linarith)) (by rw [en]; linarith)).trans (f2bt_ge h (n := n - 1) (M := 2 * (n - 1 : ℕ) + 1)
          (by linarith))
      have B2 := (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)).trans (f2bt_ge h (n := n) (M := 2 * n + 1) (by linarith))
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg B1 B2))
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith

/-- For `n ≥ 8` and `b < 32` less. -/
theorem f2r_b8 (h : F2In a b x w) (hb : b < 32) {n : ℕ} (hn : 8 ≤ n) (hb' : (n : ℝ) ≤ b) : al a b x n ≤ 27 / 32 * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have n8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have L0 := h.L0
  have hn1 : 1 ≤ n := by omega
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have a8 := h.a8
  have B1 := (mul_nonneg (div_nonneg (by rw [en]; linarith) (by rw [en]; linarith)) (by rw [en]; linarith)).trans (f2bt_ge h (n := n - 1) (M := 2 * (n - 1 : ℕ) + 1)
      (by linarith))
  have B2 := (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)).trans (f2bt_ge h (n := n) (M := 2 * n + 1) (by linarith))
  refine (f2r_b h hb hn1 hb').2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg B1 B2))
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith

/-- **The ratios** where `α_n` is negative. -/
theorem f2r_neg (h : F2In a b x w) {n : ℕ} (hn' : n ≤ 26) (hb : b < n) :
    al a b x n ≤ 0 ∧ -al a b x n ≤ 9 / 50 * (bt a b x (n - 1 : ℕ) * bt a b x n) := by
  have L0 := h.L0
  have a8 := h.a8
  have b8 := h.b8
  have x0 := h.x0
  have x1 := h.x1
  have n8 : (8 : ℝ) < n := by linarith
  have n26 : (n : ℝ) ≤ 26 := by exact_mod_cast hn'
  have hn : 1 ≤ n := by have : 8 < n := by exact_mod_cast n8
                        omega
  have en : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have xx := xn h hn
  have h1 := f2bt_ge h (n := n - 1) (M := 2 * n - 1) (by rw [en]; linarith)
  have h2 := f2bt_ge h (n := n) (M := 2 * n + 1) (by linarith)
  rw [en] at h1 ⊢
  rw [show a + 2 * ((n : ℝ) - 1) + 1 = a + 2 * n - 1 by ring] at h1
  have d1 : 0 < a + 2 * n - 1 := by linarith
  have d2 : 0 < a + 2 * n + 1 := by linarith
  have g1 : 0 ≤ (a + (n - 1)) / (a + 2 * n - 1) := div_nonneg (by linarith) d1.le
  have g2 : 0 ≤ (a + n) / (a + 2 * n + 1) := by positivity
  have P0 : 0 ≤ (n - b) * x := mul_nonneg (by linarith) x0.le
  have N0 : 0 ≤ (a + b + (n - 1)) * x := mul_nonneg (by linarith) x0.le
  have N1 : (a + b + (n - 1)) * x ≤ a + (n - 1) := by
    have := mul_le_of_le_one_right (show 0 ≤ (n : ℝ) - 1 by linarith) x1.le
    unfold f2L at L0; linarith
  have e : -al a b x n = n * ((n - b) * x) * ((a + (n - 1)) * ((a + b + (n - 1)) * x)) / (a + 2 * n - 1) ^ 2 := by unfold al; ring
  have e0 : 0 ≤ -al a b x n := by rw [e]; exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) P0) (mul_nonneg (by linarith) N0)) (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  have s1 : -al a b x n ≤ n * ((n - b) * x) * ((a + (n - 1)) * (a + (n - 1))) / (a + 2 * n - 1) ^ 2 := by
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left N1 (by linarith)) (mul_nonneg (by linarith) P0)) (sq_nonneg _)
  have s2 : (a + (n - 1)) * (a + (n - 1)) / (a + 2 * n - 1) ^ 2 ≤ (a + (n - 1)) / (a + 2 * n - 1) * ((a + n) / (a + 2 * n + 1)) * ((a + 2 * n) / (a + 2 * n - 1)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have q : (a + (n - 1)) * (a + 2 * n + 1) ≤ (a + n) * (a + 2 * n) := by linarith
    have := mul_le_mul_of_nonneg_left q (mul_nonneg (show 0 ≤ a + ((n : ℝ) - 1) by linarith) (pow_pos d1 2).le)
    linarith
  have s3 := mul_le_mul_of_nonneg_left s2 (mul_nonneg (show (0 : ℝ) ≤ n by linarith) P0)
  have hM : n * ((n - b) * x * ((a + 2 * n) / (a + 2 * n - 1))) ≤ 9 / 50 * ((2 * n - 1) * (2 * n + 1)) := by
    have t1 : (n - b) * x * ((a + 2 * n) / (a + 2 * n - 1)) ≤ n - 8 := by rw [mul_assoc]; exact (mul_le_of_le_one_right (by linarith) xx).trans (by linarith)
    refine (mul_le_mul_of_nonneg_left t1 (by linarith)).trans ?_
    nlinarith
  have s4 := mul_le_mul_of_nonneg_left hM (mul_nonneg g1 g2)
  have s5 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (mul_nonneg g2 (by linarith)) ((mul_nonneg g1 (by linarith)).trans h1)) (show (0 : ℝ) ≤ 9 / 50 by norm_num)
  rw [← mul_div_assoc] at s3
  refine s1.trans (s3.trans (le_trans (le_of_eq ?_) (s4.trans (le_trans (le_of_eq ?_) s5)))) <;> ring

end Mathri.Special.BetaincReg.F64
