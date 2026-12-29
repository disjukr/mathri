/-
What the numbers of `Mathri.Special.BetaincReg.Check` say of the fraction: `gr` is `q_n` (`qn_gr`), `nr` is `c_n` (`cn_nr`), so
that the inequalities at `x0` bound `|c_n|/q_n²` on all of `(0, x0]`, with the factor `(t/x0)^(2m)` (`tail_ok`).
-/
module

public import Mathri.Special.BetaincReg.Check
public import Mathri.Special.BetaincReg.Closed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

open Finset

/-! `q_n`. -/

private theorem tc_step {a : ℝ} (ha : 0 < a) (r : ℝ) {n k i : ℕ} (h : n = k + 1 + i) :
    ((n : ℝ) - i) * (a + (n + i)) * tc a r n (k + 1) = -((i + 1) * (r + i)) * tc a r n k := by
  have hn : (n : ℝ) = k + 1 + i := by exact_mod_cast h
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ff (a + 2 * n - 1) k ≠ 0 := (ff_pos (by rw [hn]; linarith only [ha, i0, k0])).ne'
  have h2 : a + 2 * n - 1 - k ≠ 0 := by
    have : 0 < a + 2 * (n : ℝ) - 1 - k := by rw [hn]; linarith only [ha, i0, k0]
    exact this.ne'
  have h3 := (fa_pos k).ne'
  have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [tc, ff, fa]
  rw [pow_succ]
  generalize ff (a + 2 * n - 1) k = w at *
  generalize ff (n : ℝ) k = p
  generalize ff (r + n - 1) k = q
  have e1 : (n : ℝ) - i = k + 1 := by rw [hn]; ring
  have e2 : a + ((n : ℝ) + i) = a + 2 * n - 1 - k := by rw [hn]; ring
  have e3 : (n : ℝ) - k = i + 1 := by rw [hn]; ring
  have e4 : r + n - 1 - k = r + i := by rw [hn]; ring
  rw [e1, e2, e3, e4]
  field_simp

private theorem gr_sum {a K : ℝ} (ha : 0 < a) (r x0 Z w : ℝ) (n : ℕ) : ∀ i ≤ n,
    dr (a * K) K Z n i * ∑ l ∈ range (i + 1), tc a r n (n - i + l) * x0 ^ l * w ^ (i - l) =
      tc a r n (n - i) * gr (a * K) K (r * K) (x0 * Z) Z w n i
  | 0, _ => by simp [dr, gr]
  | i + 1, hi => by
    have ih := gr_sum (K := K) ha r x0 Z w n i (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 + i := ⟨n - (i + 1), by omega⟩
    have e1 : n - (i + 1) = k := by omega
    have e2 : n - i = k + 1 := by omega
    have t := tc_step ha r hk
    rw [e2] at ih
    rw [e1, sum_range_succ', gr, dr]
    have e3 : ∑ l ∈ range (i + 1), tc a r n (k + (l + 1)) * x0 ^ (l + 1) * w ^ (i + 1 - (l + 1)) =
        x0 * ∑ l ∈ range (i + 1), tc a r n (k + 1 + l) * x0 ^ l * w ^ (i - l) := by
      rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
      rw [show k + (l + 1) = k + 1 + l by ring, Nat.add_sub_add_right, pow_succ]; ring
    rw [e3]
    simp only [add_zero, pow_zero, mul_one, Nat.sub_zero]
    generalize ∑ l ∈ range (i + 1), tc a r n (k + 1 + l) * x0 ^ l * w ^ (i - l) = S at *
    linear_combination (((n : ℝ) - i) * (a * K + (n + i) * K) * Z * x0) * ih +
      K * Z * x0 * gr (a * K) K (r * K) (x0 * Z) Z w n i * t

theorem dr_pos {A K Z : ℝ} (hA : 0 < A) (hK : 0 < K) (hZ : 0 < Z) (n : ℕ) : ∀ i ≤ n, 0 < dr A K Z n i
  | 0, _ => one_pos
  | i + 1, h => by
    have h1 : (0 : ℝ) < n - i := by
      have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith only [this]
    have := dr_pos hA hK hZ n i (by omega)
    rw [dr]; positivity

theorem ka_pos {a : ℝ} (ha : 0 < a) : ∀ n, 0 < ka a n
  | 0 => one_pos
  | n + 1 => by have := ka_pos ha n; rw [ka]; positivity

/-- **`q_n` at `x0/w`.** -/
theorem qn_gr {a K : ℝ} (ha : 0 < a) (b x0 Z : ℝ) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    w ^ n * dr (a * K) K Z n n * qn a b (x0 / w) n = ka a n * gr (a * K) K ((a + b) * K) (x0 * Z) Z w n n := by
  have h := gr_sum (K := K) ha (a + b) x0 Z w n n le_rfl
  rw [Nat.sub_self, tc_zero, one_mul] at h
  rw [← h, qn_eq ha]
  have e : ∑ l ∈ range (n + 1), tc a (a + b) n (0 + l) * x0 ^ l * w ^ (n - l) =
      w ^ n * ∑ k ∈ range (n + 1), tc a (a + b) n k * (x0 / w) ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hp : w ^ n = w ^ (n - k) * w ^ k := by rw [← pow_add]; congr 1; omega
    rw [zero_add, hp, div_pow]; field_simp
  rw [e]; ring

/-! `c_n`. -/

private theorem cn_pow (a b x y : ℝ) : ∀ n, cn a b (x * y) n = cn a b x n * y ^ (2 * n)
  | 0 => by simp [cn]
  | n + 1 => by rw [cn, cn, cn_pow a b x y n, al, al, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring

/-- `(a+1)·(a+3)⋯(a+2n-1)`. -/
private noncomputable def ko (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ko a n * (a + 2 * n + 1)

private noncomputable def fc (a r b x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fc a r b x n * ((r + n) * (n + 1) * (b - (n + 1)) * x ^ 2)

private theorem ko_pos {a : ℝ} (ha : 0 < a) : ∀ n, 0 < ko a n
  | 0 => one_pos
  | n + 1 => by have := ko_pos ha n; rw [ko]; positivity

private theorem cn_ko {a : ℝ} (ha : 0 < a) (b x : ℝ) : ∀ n, cn a b x n * ko a n ^ 2 = (-1) ^ n * pr a 1 0 n * fc a (a + b) b x n
  | 0 => by simp [cn, ko, pr, fc]
  | n + 1 => by
    have ih := cn_ko ha b x n
    have h : (a + 2 * (n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have e : al a b x (n + 1) * (a + 2 * n + 1) ^ 2 = (a + n) * (a + b + n) * (n + 1) * (b - (n + 1)) * x ^ 2 := by
      unfold al
      rw [show a + 2 * ((n : ℝ) + 1) - 1 = a + 2 * n + 1 by ring, div_mul_cancel₀ _ h]; ring
    simp only [cn, ko, pr, fc]
    push_cast
    linear_combination -(cn a b x n * ko a n ^ 2) * e - ((a + n) * (a + b + n) * (n + 1) * (b - (n + 1)) * x ^ 2) * ih

private theorem pr_scale (p K : ℝ) (j : ℕ) : ∀ n, pr (p * K) K j n = K ^ n * pr p 1 j n
  | 0 => by simp [pr]
  | n + 1 => by rw [pr, pr, pr_scale p K j n]; ring

theorem pr_pos {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (j : ℕ) : ∀ n, 0 < pr p K j n
  | 0 => one_pos
  | n + 1 => by have := pr_pos hp hK j n; rw [pr]; positivity

private theorem pr_add (p : ℝ) (m : ℕ) : ∀ n, pr p 1 0 (m + n) = pr p 1 0 m * pr p 1 m n
  | 0 => by simp [pr]
  | n + 1 => by rw [← add_assoc, pr, pr_add p m n, pr]; push_cast; ring

private theorem ka_ko (a : ℝ) : ∀ n, ka a n * ko a n = pr a 1 0 (2 * n)
  | 0 => by simp [ka, ko, pr]
  | n + 1 => by
    have ih := ka_ko a n
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pr, pr, ← ih, ka, ko]; push_cast; ring

/-- `Π_(i<j) (n - i)`. -/
private noncomputable def nf (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => nf n i * (n - i)

private theorem dr_nf (a K Z : ℝ) (n : ℕ) : ∀ i, dr (a * K) K Z n i = nf n i * (K * Z) ^ i * pr a 1 n i
  | 0 => by simp [dr, nf, pr]
  | i + 1 => by rw [dr, dr_nf a K Z n i, nf, pr]; ring

private theorem nr_nf (a r b K Z x : ℝ) (n : ℕ) : ∀ i, nr (b * K) K (r * K) (x * Z) n i = nf n i ^ 2 * (K * Z) ^ (2 * i) * fc a r b x i
  | 0 => by simp [nr, nf, fc]
  | i + 1 => by
    rw [nr, nr_nf a r b K Z x n i, nf, fc, show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]; ring

/-- **`c_n`.** -/
theorem cn_nr {a : ℝ} (ha : 0 < a) (b x0 K Z : ℝ) (n : ℕ) :
    cn a b x0 n * dr (a * K) K Z n n ^ 2 * pr (a * K) K 0 n =
      (-1) ^ n * ka a n ^ 2 * (nr (b * K) K ((a + b) * K) (x0 * Z) n n * K ^ n) := by
  have h1 := cn_ko ha b x0 n
  have h2 := ka_ko a n
  have p1 := (ko_pos ha n).ne'
  have p2 := (pr_pos ha zero_le_one 0 n).ne'
  rw [two_mul, pr_add] at h2
  rw [dr_nf, nr_nf a, pr_scale]
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 p1) p2) ?_
  rw [mul_comm 2 n, pow_mul]
  generalize pr a 1 n n = q at *
  generalize pr a 1 0 n = p at *
  generalize ko a n = o at *
  generalize ka a n = k at *
  generalize fc a (a + b) b x0 n = f at *
  generalize cn a b x0 n = c at *
  linear_combination nf n n ^ 2 * ((K * Z) ^ n) ^ 2 * K ^ n * (q ^ 2 * p ^ 2 * h1 - (-1) ^ n * p * f * (k * o + p * q) * h2)

/-- **The tail.** -/
theorem tail_ok {a b x0 K Z ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hZ : 0 < Z) (h0 : 0 < x0) {n m : ℕ}
    (hg : 0 < gr (a * K) K ((a + b) * K) (x0 * Z) Z 1 n n)
    (hm : ∀ s : ℝ, 0 ≤ s → (1 + s) ^ m * gr (a * K) K ((a + b) * K) (x0 * Z) Z 1 n n ≤
      gr (a * K) K ((a + b) * K) (x0 * Z) Z (1 + s) n n)
    (hc : |nr (b * K) K ((a + b) * K) (x0 * Z) n n * K ^ n| ≤
      ε * (gr (a * K) K ((a + b) * K) (x0 * Z) Z 1 n n ^ 2 * pr (a * K) K 0 n)) {t : ℝ} (ht : 0 < t) (htx : t ≤ x0) :
    0 < qn a b t n ∧ |cn a b t n| ≤ ε * (t / x0) ^ (2 * m) * qn a b t n ^ 2 := by
  have hA : 0 < a * K := mul_pos ha hK
  have hd := dr_pos hA hK hZ n n le_rfl
  have hk := ka_pos ha n
  have hp := pr_pos hA hK.le 0 n
  obtain ⟨w, hw1, rfl⟩ : ∃ w, 1 ≤ w ∧ t = x0 / w := ⟨x0 / t, (one_le_div₀ ht).2 htx, by field_simp⟩
  have hw : 0 < w := by linarith only [hw1]
  have g1 := hm (w - 1) (by linarith only [hw1])
  rw [add_sub_cancel] at g1
  have e1 := qn_gr (K := K) ha b x0 Z hw n
  have e2 := cn_nr ha b x0 K Z n
  have e3 : cn a b (x0 / w) n = cn a b x0 n * (w⁻¹) ^ (2 * n) := by rw [div_eq_mul_inv, cn_pow]
  have e4 : x0 / w / x0 = w⁻¹ := by field_simp
  rw [e4]
  set g := gr (a * K) K ((a + b) * K) (x0 * Z) Z 1 n n
  set gw := gr (a * K) K ((a + b) * K) (x0 * Z) Z w n n
  set N := nr (b * K) K ((a + b) * K) (x0 * Z) n n * K ^ n
  set d := dr (a * K) K Z n n
  set p := pr (a * K) K 0 n
  have hgw : 0 < gw := lt_of_lt_of_le (by positivity) g1
  have q1 : qn a b (x0 / w) n = ka a n * gw / (w ^ n * d) := by rw [← e1]; field_simp
  have c1 : |cn a b x0 n| = ka a n ^ 2 * |N| / (d ^ 2 * p) := by
    have := congrArg abs e2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow (-1 : ℝ) n, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp, abs_of_pos (pow_pos hd 2),
      abs_of_pos (pow_pos hk 2)] at this
    rw [← this]; field_simp
  constructor
  · rw [q1]; positivity
  · have hw' : 0 < w⁻¹ := inv_pos.2 hw
    have e0 : 0 ≤ ε * (g ^ 2 * p) := (abs_nonneg _).trans hc
    have hε : 0 ≤ ε := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) (mul_pos (pow_pos hg 2) hp)
      linarith only [this, e0]
    have s1 : g ≤ (w⁻¹) ^ m * gw := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hw m)]; linarith only [g1]
    have s2 : g ^ 2 ≤ ((w⁻¹) ^ m * gw) ^ 2 := pow_le_pow_left₀ hg.le s1 2
    rw [e3, abs_mul, abs_of_pos (pow_pos hw' _), c1, q1]
    have s3 : |N| ≤ ε * (((w⁻¹) ^ m * gw) ^ 2 * p) := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s2 hp.le) hε)
    calc ka a n ^ 2 * |N| / (d ^ 2 * p) * w⁻¹ ^ (2 * n)
        ≤ ka a n ^ 2 * (ε * (((w⁻¹) ^ m * gw) ^ 2 * p)) / (d ^ 2 * p) * w⁻¹ ^ (2 * n) := by gcongr
      _ = ε * w⁻¹ ^ (2 * m) * (ka a n * gw / (w ^ n * d)) ^ 2 := by
        simp only [inv_pow]; field_simp; ring

end Mathri.Special.BetaincReg
