/-
`Mathri.F64.Ap` for values of either sign: `Rp k n a A` is `a` finite and within `k·2^-52` relatively of `A`, which is `0` or
between `2^-n` and `2^n` in absolute value.
-/
module

public import Mathri.Special.F64.Ap
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

structure Rp (k : ℝ) (n : ℕ) (a : Binary64) (A : ℝ) : Prop where
  fin : Fin64 a
  lo : A = 0 ∨ 1 / 2 ^ n ≤ |A|
  hi : |A| ≤ 2 ^ n
  err : |val a - A| ≤ k / 2 ^ 52 * |A|

variable {k j : ℝ} {n l : ℕ} {a b : Binary64} {A B : ℝ}

theorem Ap.rp (h : Ap k n a A) : Rp k n a A :=
  ⟨h.fin, by rw [abs_of_nonneg h.nn]; exact h.lo, by rw [abs_of_nonneg h.nn]; exact h.hi, by rw [abs_of_nonneg h.nn]; exact h.err⟩

theorem Rp.ap (h : Rp k n a A) (h0 : 0 ≤ A) : Ap k n a A :=
  ⟨h.fin, h0, by have := h.lo; rwa [abs_of_nonneg h0] at this, by have := h.hi; rwa [abs_of_nonneg h0] at this,
    by have := h.err; rwa [abs_of_nonneg h0] at this⟩

theorem Rp.neg (h : Rp k n a A) : Rp k n (-a) (-A) :=
  ⟨neg_fin h.fin, by rw [abs_neg, neg_eq_zero]; exact h.lo, by rw [abs_neg]; exact h.hi, by
    rw [val_neg h.fin, abs_neg, show -val a - -A = -(val a - A) by ring, abs_neg]; exact h.err⟩

theorem Rp.mono (h : Rp k n a A) {k' : ℝ} {n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') : Rp k' n' a A := by
  have p : (2 : ℝ) ^ n ≤ 2 ^ n' := pow_le_pow_right₀ (by norm_num) hn
  exact ⟨h.fin, h.lo.imp_right fun q => le_trans (one_div_le_one_div_of_le (by positivity) p) q, h.hi.trans p,
    h.err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity)) (abs_nonneg A))⟩

/-- The absolute value, and what gives the value back. -/
private theorem Rp.split (h : Rp k n a A) : ∃ a', Ap k n a' |A| ∧ ((a' = a ∧ |A| = A) ∨ (a' = -a ∧ |A| = -A)) := by
  rcases le_total 0 A with s | s
  · exact ⟨a, by rw [abs_of_nonneg s]; exact h.ap s, .inl ⟨rfl, abs_of_nonneg s⟩⟩
  · exact ⟨-a, by rw [abs_of_nonpos s]; exact h.neg.ap (by linarith only [s]), .inr ⟨rfl, abs_of_nonpos s⟩⟩

private theorem mul_neg_left (h : Fin64 (-a * b)) (fa : Fin64 a) (fb : Fin64 b) (g : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a * b) ∧ val (a * b) = -val (-a * b) := by
  have f := mul_fin fa fb g
  exact ⟨f, by rw [mul_val f, mul_val h, val_neg fa, neg_mul, Model.roundAt_neg_nearest, neg_neg]⟩

private theorem mul_neg_right (h : Fin64 (a * -b)) (fa : Fin64 a) (fb : Fin64 b) (g : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a * b) ∧ val (a * b) = -val (a * -b) := by
  have f := mul_fin fa fb g
  exact ⟨f, by rw [mul_val f, mul_val h, val_neg fb, mul_neg, Model.roundAt_neg_nearest, neg_neg]⟩

private theorem big {a b : Binary64} {A B : ℝ} (ha : Ap k n a A) (hb : Ap j l b B) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20)
    (hn : n + l ≤ 1000) : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
  rw [abs_mul]
  refine (mul_le_mul (ha.abs_le (hk.trans (by norm_num))) (hb.abs_le (hj.trans (by norm_num))) (abs_nonneg _) (by have := ha.nn; positivity)).trans ?_
  have h := mul_le_mul ha.hi hb.hi hb.nn (by positivity)
  rw [← pow_add] at h
  have h2 : (2 : ℝ) ^ (n + l) ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
  have h3 : (4 : ℝ) * 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
  linarith only [h, h2, h3]

theorem Rp.mul (ha : Rp k n a A) (hb : Rp j l b B) (hk0 : 0 ≤ k) (hj0 : 0 ≤ j) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20) (hn : n + l ≤ 1000) :
    Rp (k + j + 2) (n + l) (a * b) (A * B) := by
  obtain ⟨a', pa, ca⟩ := ha.split
  obtain ⟨b', pb, cb⟩ := hb.split
  have p := pa.mul pb hk0 hj0 hk hj hn
  have g := big pa pb hk hj hn
  have lo : A * B = 0 ∨ 1 / 2 ^ (n + l) ≤ |A * B| := by
    rw [abs_mul]; refine p.lo.imp_left fun h => ?_
    rwa [← abs_mul, abs_eq_zero] at h
  have hi : |A * B| ≤ 2 ^ (n + l) := by rw [abs_mul]; exact p.hi
  have e : abs (val (a' * b') - |A| * |B|) ≤ (k + j + 2) / 2 ^ 52 * |A * B| := by rw [abs_mul]; exact p.err
  rcases ca with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ <;> rcases cb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩
  · exact ⟨p.fin, lo, hi, by rw [ea, eb] at e; exact e⟩
  · rw [val_neg hb.fin, mul_neg, abs_neg] at g
    obtain ⟨f, v⟩ := mul_neg_right p.fin ha.fin hb.fin g
    exact ⟨f, lo, hi, by rw [ea, eb] at e; rw [v, show -val (a' * -b) - A * B = -(val (a' * -b) - A * -B) by ring, abs_neg]; exact e⟩
  · rw [val_neg ha.fin, neg_mul, abs_neg] at g
    obtain ⟨f, v⟩ := mul_neg_left p.fin ha.fin hb.fin g
    exact ⟨f, lo, hi, by rw [ea, eb] at e; rw [v, show -val (-a * b') - A * B = -(val (-a * b') - -A * B) by ring, abs_neg]; exact e⟩
  · rw [val_neg ha.fin, val_neg hb.fin, neg_mul_neg] at g
    have f := mul_fin ha.fin hb.fin g
    refine ⟨f, lo, hi, ?_⟩
    have : val (a * b) = val (-a * -b) := by rw [mul_val f, mul_val p.fin, val_neg ha.fin, val_neg hb.fin, neg_mul_neg]
    rw [ea, eb] at e
    rw [this, show val (-a * -b) - A * B = val (-a * -b) - -A * -B by ring]; exact e

theorem Rp.range (h : Rp k n a A) (lo : A = 0 ∨ 1 / 2 ^ l ≤ |A|) (hi : |A| ≤ 2 ^ l) : Rp k l a A := ⟨h.fin, lo, hi, h.err⟩

/-- A rounded value. -/
theorem Rp.rn (f : Fin64 a) {V : ℝ} (v : val a = Model.roundAt fmt V) (l : V = 0 ∨ 1 / 2 ^ n ≤ |V|) (h : |V| ≤ 2 ^ n) (hn : n ≤ 1000) : Rp 1 n a V := by
  have b1 : (2 : ℝ) ^ n ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
  refine ⟨f, l, h, ?_⟩
  rcases l with l | l
  · rw [v, l, show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero]; simp
  · have r := roundAt_err V
    have hη : η ≤ 1 / 2 ^ 1060 := by
      rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have q : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 60 * |V| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity) b1).trans l) (by positivity)); norm_num
    rw [v]
    rw [show u = 1 / 2 ^ 53 by norm_num] at r
    have := abs_nonneg V
    linarith only [r, hη, q, this]

/-- One rounding of an exact difference. -/
theorem Rp.sub_exact (fa : Fin64 a) (fb : Fin64 b) {V : ℝ} (e : val a - val b = V) (l : V = 0 ∨ 1 / 2 ^ n ≤ |V|) (h : |V| ≤ 2 ^ n)
    (hn : n ≤ 1000) : Rp 1 n (a - b) V := by
  have b1 : (2 : ℝ) ^ n ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
  have f := sub_fin fa fb (by
    rw [e]; refine (h.trans b1).trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact Rp.rn f (by rw [sub_val f, e]) l h hn

/-- One rounding of an exact quotient. -/
theorem Rp.div_exact (fa : Fin64 a) (fb : Fin64 b) (hb : val b ≠ 0) {V : ℝ} (e : val a / val b = V) (l : V = 0 ∨ 1 / 2 ^ n ≤ |V|) (h : |V| ≤ 2 ^ n)
    (hn : n ≤ 1000) : Rp 1 n (a / b) V := by
  have b1 : (2 : ℝ) ^ n ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
  have f := div_fin fa fb hb (by
    rw [e]; refine (h.trans b1).trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact Rp.rn f (by rw [div_val fb f, e]) l h hn

/-- A product that may be tiny. -/
theorem Rp.mul_tiny (ha : Rp k n a A) (hb : Ap j l b B) (B1 : B ≤ 1) (hk0 : 0 ≤ k) (hj0 : 0 ≤ j) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20) (hn : n ≤ 1000) :
    Fin64 (a * b) ∧ |val (a * b) - A * B| ≤ (k + j + 2) / 2 ^ 52 * |A * B| + 1 / 2 ^ 1000 := by
  have A0 := abs_nonneg A
  have B0 := hb.nn
  have k1 : k / 2 ^ 52 ≤ 1 / 2 ^ 32 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have j1 : j / 2 ^ 52 ≤ 1 / 2 ^ 32 := by rw [div_le_iff₀ (by positivity)]; norm_num at hj ⊢; linarith only [hj]
  have k0 : 0 ≤ k / 2 ^ 52 := by positivity
  have j0 : 0 ≤ j / 2 ^ 52 := by positivity
  have t0 : 0 ≤ |A| * B := mul_nonneg A0 B0
  have h1 : |(val a - A) * val b| ≤ (k / 2 ^ 52 * |A|) * ((1 + 1 / 2 ^ 32) * B) := by
    rw [abs_mul]
    refine mul_le_mul ha.err ?_ (abs_nonneg _) (by positivity)
    have := abs_sub_abs_le_abs_sub (val b) B
    rw [abs_of_nonneg B0] at this
    linarith only [this, hb.err, mul_le_mul_of_nonneg_right j1 B0]
  have h2 : |A * (val b - B)| ≤ |A| * (j / 2 ^ 52 * B) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb.err A0
  have e : |val a * val b - A * B| ≤ (k / 2 ^ 52 * (1 + 1 / 2 ^ 32) + j / 2 ^ 52) * (|A| * B) := by
    rw [show val a * val b - A * B = (val a - A) * val b + A * (val b - B) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2]
  have k2 := mul_le_mul_of_nonneg_right k1 t0
  have j2 := mul_le_mul_of_nonneg_right j1 t0
  have e' := abs_sub_abs_le_abs_sub (val a * val b) (A * B)
  have ab : |A * B| = |A| * B := by rw [abs_mul, abs_of_nonneg B0]
  rw [ab] at e' ⊢
  have big : |A| * B ≤ 2 ^ 1000 := (mul_le_mul (ha.hi.trans (pow_le_pow_right₀ (by norm_num) hn)) B1 B0 (by positivity)).trans (mul_one _).le
  have f := mul_fin ha.fin hb.fin (by
    have h3 : (4 : ℝ) * 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
    refine le_trans ?_ h3
    linarith only [e, e', big, k2, j2, t0, mul_nonneg k0 t0])
  refine ⟨f, ?_⟩
  have r := roundAt_err (val a * val b)
  rw [← mul_val f] at r
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show u = 1 / 2 ^ 53 by norm_num] at r
  have := abs_sub_le (val (a * b)) (val a * val b) (A * B)
  have e2 : |val a * val b - A * B| ≤ (1 + 1 / 2 ^ 32) * (k / 2 ^ 52 * (|A| * B)) + j / 2 ^ 52 * (|A| * B) := e.trans (le_of_eq (by ring))
  have d : (k + j + 2) / 2 ^ 52 * (|A| * B) = k / 2 ^ 52 * (|A| * B) + j / 2 ^ 52 * (|A| * B) + 2 / 2 ^ 52 * (|A| * B) := by ring
  rw [d]
  generalize k / 2 ^ 52 * (|A| * B) = K at *
  linarith only [this, r, hη, e2, e', k2, j2, t0]

end Mathri.F64
