/-
Chains of additions, products, square roots and quotients of nonnegative binary64 values: `Ap k n a A` is
`a` finite and within `k·2^-52` relatively of `A`, which is `0` or between `2^-n` and `2^n`.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

structure Ap (k : ℝ) (n : ℕ) (a : Binary64) (A : ℝ) : Prop where
  fin : Fin64 a
  nn : 0 ≤ A
  lo : A = 0 ∨ 1 / 2 ^ n ≤ A
  hi : A ≤ 2 ^ n
  err : |val a - A| ≤ k / 2 ^ 52 * A

variable {k j : ℝ} {n l : ℕ} {a b : Binary64} {A B : ℝ}

theorem Ap.mono (h : Ap k n a A) {k' : ℝ} {n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') : Ap k' n' a A := by
  have p : (2 : ℝ) ^ n ≤ 2 ^ n' := pow_le_pow_right₀ (by norm_num) hn
  refine ⟨h.fin, h.nn, h.lo.imp_right fun q => le_trans (one_div_le_one_div_of_le (by positivity) p) q, h.hi.trans p,
    h.err.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity)) h.nn

/-- One rounding. -/
private theorem rnd_ap {v V k : ℝ} (hV : V = 0 ∨ 1 / 2 ^ 1000 ≤ V) (V0 : 0 ≤ V) (hk : k ≤ 2 ^ 30)
    (h : |v - V| ≤ k / 2 ^ 52 * V) : |Model.roundAt fmt v - V| ≤ (k + 1) / 2 ^ 52 * V := by
  have hr := roundAt_err v
  have hη : η ≤ 1 / 2 ^ 1060 := by
    rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show u = 1 / 2 ^ 53 by norm_num] at hr
  rcases hV with rfl | hV
  · have : v = 0 := by simpa using h
    rw [this, show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero]; simp
  · have h1 := abs_le.1 h
    have h2 : |v| ≤ V * (1 + 1 / 2 ^ 20) := by
      have : k / 2 ^ 52 * V ≤ 1 / 2 ^ 20 * V := mul_le_mul_of_nonneg_right (by
        rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) V0
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, this, V0]
    have h3 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 60 * V := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (by positivity)); norm_num
    refine (abs_sub_le _ v _).trans ?_
    linarith only [hr, h, h2, h3, V0, hη]

private theorem lo1000 (hn : n ≤ 1000) (h : A = 0 ∨ 1 / 2 ^ n ≤ A) : A = 0 ∨ 1 / 2 ^ 1000 ≤ A :=
  h.imp_right fun q => le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) q

private theorem two_pow_mul (n l : ℕ) : (1 : ℝ) / 2 ^ (n + l) = 1 / 2 ^ n * (1 / 2 ^ l) := by rw [pow_add]; field_simp

private theorem big {v : ℝ} (h : |v| ≤ 2 ^ 1010) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The size of an approximate value. -/
theorem Ap.abs_le (h : Ap k n a A) (hk : k ≤ 2 ^ 30) : |val a| ≤ 2 * A := by
  have e : k / 2 ^ 52 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) h.nn
  have := abs_sub_abs_le_abs_sub (val a) A
  rw [abs_of_nonneg h.nn] at this
  linarith only [this, h.err, e, h.nn]

theorem Ap.nonneg (h : Ap k n a A) (hk : k ≤ 2 ^ 30) : 0 ≤ val a := by
  have e : k / 2 ^ 52 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) h.nn
  linarith only [(_root_.abs_le.1 h.err).1, e, h.nn]

theorem Ap.mul (ha : Ap k n a A) (hb : Ap j l b B) (hk0 : 0 ≤ k) (hj0 : 0 ≤ j) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20) (hn : n + l ≤ 1000) :
    Ap (k + j + 2) (n + l) (a * b) (A * B) := by
  have A0 := ha.nn
  have B0 := hb.nn
  have e : |val a * val b - A * B| ≤ (k + j + 1) / 2 ^ 52 * (A * B) := by
    have h1 : |(val a - A) * (val b - B)| ≤ (k / 2 ^ 52 * A) * (j / 2 ^ 52 * B) := by
      rw [abs_mul]; exact mul_le_mul ha.err hb.err (abs_nonneg _) (by positivity)
    have h2 : |A * (val b - B)| ≤ A * (j / 2 ^ 52 * B) := by
      rw [abs_mul, abs_of_nonneg A0]; exact mul_le_mul_of_nonneg_left hb.err A0
    have h3 : |B * (val a - A)| ≤ B * (k / 2 ^ 52 * A) := by
      rw [abs_mul, abs_of_nonneg B0]; exact mul_le_mul_of_nonneg_left ha.err B0
    have h4 : (k / 2 ^ 52 * A) * (j / 2 ^ 52 * B) ≤ 1 / 2 ^ 52 * (A * B) := by
      have q : k * j ≤ 2 ^ 20 * 2 ^ 20 := mul_le_mul hk hj hj0 (by positivity)
      have := mul_le_mul_of_nonneg_right q (mul_nonneg A0 B0)
      have e1 : (k / 2 ^ 52 * A) * (j / 2 ^ 52 * B) = 1 / 2 ^ 104 * (k * j * (A * B)) := by ring
      rw [e1]
      norm_num at this ⊢
      linarith only [this, mul_nonneg A0 B0]
    rw [show val a * val b - A * B = (val a - A) * (val b - B) + A * (val b - B) + B * (val a - A) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [h1, h2, h3, h4]
  have lo : A * B = 0 ∨ 1 / 2 ^ (n + l) ≤ A * B := by
    rcases ha.lo with h | h
    · left; rw [h, zero_mul]
    rcases hb.lo with h' | h'
    · left; rw [h', mul_zero]
    right; rw [two_pow_mul]; exact mul_le_mul h h' (by positivity) A0
  have hi : A * B ≤ 2 ^ (n + l) := by rw [pow_add]; exact mul_le_mul ha.hi hb.hi B0 (by positivity)
  have f : Fin64 (a * b) := mul_fin ha.fin hb.fin (big (by
    rw [abs_mul]
    refine (mul_le_mul (ha.abs_le (hk.trans (by norm_num))) (hb.abs_le (hj.trans (by norm_num))) (abs_nonneg _) (by positivity)).trans ?_
    have : (2 : ℝ) ^ (n + l) ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
    have q : (4 : ℝ) * 2 ^ 1000 ≤ 2 ^ 1010 := by norm_num
    linarith only [hi, this, q]))
  refine ⟨f, mul_nonneg A0 B0, lo, hi, ?_⟩
  rw [mul_val f]
  have := rnd_ap (lo1000 hn lo) (mul_nonneg A0 B0) (by norm_num at hk hj ⊢; linarith only [hk, hj]) e
  refine this.trans (le_of_eq (by ring))

theorem Ap.add (ha : Ap k n a A) (hb : Ap k n b B) (hk : k ≤ 2 ^ 20) (hn : n + 1 ≤ 1000) :
    Ap (k + 1) (n + 1) (a + b) (A + B) := by
  have A0 := ha.nn
  have B0 := hb.nn
  have e : |val a + val b - (A + B)| ≤ k / 2 ^ 52 * (A + B) := by
    rw [show val a + val b - (A + B) = (val a - A) + (val b - B) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ha.err, hb.err]
  have w : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 ^ n := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have lo : A + B = 0 ∨ 1 / 2 ^ (n + 1) ≤ A + B := by
    rcases ha.lo with h | h
    · rcases hb.lo with h' | h'
      · left; rw [h, h', zero_add]
      · right; linarith only [h', w, A0]
    · right; linarith only [h, w, B0]
  have hi : A + B ≤ 2 ^ (n + 1) := by rw [pow_succ]; linarith only [ha.hi, hb.hi]
  have hk' : k ≤ 2 ^ 30 := hk.trans (by norm_num)
  have f : Fin64 (a + b) := add_fin ha.fin hb.fin (big (by
    refine (abs_add_le _ _).trans ?_
    have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
    have q : (2 : ℝ) * 2 ^ 1000 ≤ 2 ^ 1010 := by norm_num
    linarith only [hi, this, q, ha.abs_le hk', hb.abs_le hk']))
  refine ⟨f, add_nonneg A0 B0, lo, hi, ?_⟩
  rw [add_val f]
  exact rnd_ap (lo1000 hn lo) (add_nonneg A0 B0) hk' e

theorem Ap.sqrt (h : Ap k (2 * n) a A) (hk : k ≤ 2 ^ 20) (hn : n ≤ 500) :
    Ap (k / 2 + 2) n (ExecFloat.Binary.sqrt a) (Real.sqrt A) := by
  have A0 := h.nn
  have hk' : k ≤ 2 ^ 30 := hk.trans (by norm_num)
  have a0 := h.nonneg hk'
  have r0 := Real.sqrt_nonneg A
  have e : |Real.sqrt (val a) - Real.sqrt A| ≤ (k / 2 + 1) / 2 ^ 52 * Real.sqrt A := by
    rcases h.lo with z | z
    · have : val a = 0 := by have := h.err; rw [z] at this; simpa using this
      rw [this, z]; simp
    · have p : 0 < A := lt_of_lt_of_le (by positivity) z
      have r := Real.sqrt_pos.2 p
      have d1 : k / 2 ^ 52 ≤ 1 / 2 ^ 32 := by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]
      have low : (1 - 1 / 2 ^ 32) * Real.sqrt A ≤ Real.sqrt (val a) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt A0]
        have := mul_le_mul_of_nonneg_right d1 A0
        norm_num at this ⊢
        linarith only [(_root_.abs_le.1 h.err).1, this, A0]
      have q : (Real.sqrt (val a) - Real.sqrt A) * (Real.sqrt (val a) + Real.sqrt A) = val a - A := by
        linear_combination Real.sq_sqrt a0 - Real.sq_sqrt A0
      have q2 : |Real.sqrt (val a) - Real.sqrt A| * (Real.sqrt (val a) + Real.sqrt A) ≤ k / 2 ^ 52 * Real.sqrt A * Real.sqrt A := by
        rw [mul_assoc, Real.mul_self_sqrt A0, ← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (val a)) r0), ← abs_mul, q]; exact h.err
      have q3 := mul_le_mul_of_nonneg_left (show (2 - 1 / 2 ^ 32) * Real.sqrt A ≤ Real.sqrt (val a) + Real.sqrt A by linarith only [low])
        (abs_nonneg (Real.sqrt (val a) - Real.sqrt A))
      have q4 : |Real.sqrt (val a) - Real.sqrt A| * (2 - 1 / 2 ^ 32) ≤ k / 2 ^ 52 * Real.sqrt A :=
        le_of_mul_le_mul_right (by rw [mul_assoc]; exact q3.trans q2) r
      refine le_of_mul_le_mul_right (q4.trans ?_) (show (0 : ℝ) < 2 - 1 / 2 ^ 32 by norm_num)
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ r0
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      norm_num at hk ⊢
      linarith only [hk]
  have two : (2 : ℝ) ^ (2 * n) = (2 ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  have lo : Real.sqrt A = 0 ∨ 1 / 2 ^ n ≤ Real.sqrt A := h.lo.imp (fun q => by rw [q, Real.sqrt_zero]) fun q => by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) q)
    rw [two, div_pow, one_pow]
  have hi : Real.sqrt A ≤ 2 ^ n := Real.sqrt_le_iff.2 ⟨by positivity, by rw [← two]; exact h.hi⟩
  refine ⟨sqrt_fin h.fin a0, r0, lo, hi, ?_⟩
  rw [sqrt_val h.fin a0]
  refine (rnd_ap (lo1000 (by omega) lo) r0 (by norm_num at hk ⊢; linarith only [hk]) e).trans (le_of_eq (by ring))

/-- Another range. -/
theorem Ap.range (h : Ap k n a A) (lo : 1 / 2 ^ l ≤ A) (hi : A ≤ 2 ^ l) : Ap k l a A := ⟨h.fin, h.nn, .inr lo, hi, h.err⟩

theorem Ap.div (ha : Ap k n a A) (hb : Ap j l b B) (hB : 0 < B) (hk0 : 0 ≤ k) (hj0 : 0 ≤ j) (hk : k ≤ 2 ^ 20) (hj : j ≤ 2 ^ 20)
    (hn : n + l ≤ 1000) : Ap (k + j + 2) (n + l) (a / b) (A / B) := by
  have A0 := ha.nn
  have d1 : j / 2 ^ 52 ≤ 1 / 2 ^ 32 := by rw [div_le_iff₀ (by positivity)]; norm_num at hj ⊢; linarith only [hj]
  have b1 : (1 - 1 / 2 ^ 32) * B ≤ val b := by
    have := mul_le_mul_of_nonneg_right d1 hB.le
    linarith only [(_root_.abs_le.1 hb.err).1, this]
  have b0 : 0 < val b := lt_of_lt_of_le (by have := hB; positivity) b1
  have e : |val a / val b - A / B| ≤ (k + j + 1) / 2 ^ 52 * (A / B) := by
    have q : val a / val b - A / B = ((val a - A) - A / B * (val b - B)) / val b := by field_simp; ring
    have h2 : |A / B * (val b - B)| ≤ j / 2 ^ 52 * A := by
      rw [abs_mul, abs_of_nonneg (div_nonneg A0 hB.le)]
      refine (mul_le_mul_of_nonneg_left hb.err (div_nonneg A0 hB.le)).trans (le_of_eq (by field_simp))
    rw [q, abs_div, abs_of_pos b0, div_le_iff₀ b0]
    refine (abs_sub _ _).trans ?_
    have w : (k + j + 1) / 2 ^ 52 * (A / B) * ((1 - 1 / 2 ^ 32) * B) ≤ (k + j + 1) / 2 ^ 52 * (A / B) * val b :=
      mul_le_mul_of_nonneg_left b1 (by have := div_nonneg A0 hB.le; positivity)
    refine le_trans ?_ w
    rw [show (k + j + 1) / 2 ^ 52 * (A / B) * ((1 - 1 / 2 ^ 32) * B) = (k + j + 1) * (1 - 1 / 2 ^ 32) / 2 ^ 52 * A by field_simp]
    have c : k + j ≤ (k + j + 1) * (1 - 1 / 2 ^ 32) := by norm_num at hk hj ⊢; linarith only [hk, hj]
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity : (0 : ℝ) ≤ 2 ^ 52)) A0
    linarith only [this, ha.err, h2]
  have Bl : 1 / 2 ^ l ≤ B := hb.lo.resolve_left hB.ne'
  have hi : A / B ≤ 2 ^ (n + l) := by
    rw [div_le_iff₀ hB, pow_add]
    have := mul_le_mul_of_nonneg_left Bl (by positivity : (0 : ℝ) ≤ 2 ^ n * 2 ^ l)
    rw [show (2 : ℝ) ^ n * 2 ^ l * (1 / 2 ^ l) = 2 ^ n by field_simp] at this
    exact ha.hi.trans this
  have lo : A / B = 0 ∨ 1 / 2 ^ (n + l) ≤ A / B := ha.lo.imp (fun q => by rw [q, zero_div]) fun q => by
    rw [le_div_iff₀ hB, two_pow_mul]
    have := mul_le_mul_of_nonneg_left hb.hi (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n * (1 / 2 ^ l))
    rw [show (1 : ℝ) / 2 ^ n * (1 / 2 ^ l) * 2 ^ l = 1 / 2 ^ n by field_simp] at this
    exact this.trans q
  have P := div_nonneg A0 hB.le
  have hkj : k + j + 1 ≤ 2 ^ 30 := by norm_num at hk hj ⊢; linarith only [hk, hj]
  have f : Fin64 (a / b) := div_fin ha.fin hb.fin b0.ne' (big (by
    have : (2 : ℝ) ^ (n + l) ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hn
    have q : (2 : ℝ) * 2 ^ 1000 ≤ 2 ^ 1010 := by norm_num
    have r := abs_sub_abs_le_abs_sub (val a / val b) (A / B)
    rw [abs_of_nonneg P] at r
    have s : (k + j + 1) / 2 ^ 52 * (A / B) ≤ 1 * (A / B) := mul_le_mul_of_nonneg_right (by
      rw [div_le_iff₀ (by positivity)]; norm_num at hkj ⊢; linarith only [hkj]) P
    linarith only [hi, this, q, r, e, s]))
  refine ⟨f, P, lo, hi, ?_⟩
  rw [div_val hb.fin f]
  refine (rnd_ap (lo1000 hn lo) P hkj e).trans (le_of_eq (by ring))

/-- An exact value. -/
theorem Ap.exact (f : Fin64 a) (h : val a = A) (nn : 0 ≤ A) (lo : A = 0 ∨ 1 / 2 ^ n ≤ A) (hi : A ≤ 2 ^ n) : Ap 0 n a A :=
  ⟨f, nn, lo, hi, by rw [h]; simp⟩

/-- A rounded value. -/
theorem Ap.rn (f : Fin64 a) (h : val a = Model.roundAt fmt A) (nn : 0 ≤ A) (lo : A = 0 ∨ 1 / 2 ^ n ≤ A) (hi : A ≤ 2 ^ n) (hn : n ≤ 1000) :
    Ap 1 n a A :=
  ⟨f, nn, lo, hi, by
    have := rnd_ap (lo1000 hn lo) nn (by norm_num : (0 : ℝ) ≤ 2 ^ 30) (v := A) (by simp)
    rw [h]; rwa [zero_add] at this⟩

end Mathri.F64
