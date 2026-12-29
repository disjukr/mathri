/-
The interval of `erfcx`'s table from `24v` (`vN`), its centre being `v = n/24`, and `te = n/4 - 6(v + ve)` (`vT`), whose first step is exact.
-/
module

public import Mathri.Special.GammaInc.Quot
public import Mathri.F64.TwoSum
public import Mathri.IR.SL
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `24v` rounded to an integer, plus `1.5·2^52`; the constant is the number below 24. -/
def vK (b : Bool) (v : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (SL.word 4627448617123184639) v (SL.word 4843621399236968448) else SL.word 4627448617123184639 * v + SL.word 4843621399236968448
def vN (k : Binary64) : Binary64 := k - SL.word 4843621399236968448
/-- `n/4 - 6v`. -/
def vT0 (b : Bool) (v n : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (SL.word 13841813454723219456) v (n * SL.word 4598175219545276416)
  else n * SL.word 4598175219545276416 - SL.word 4616189618054758400 * v - SL.word 4611686018427387904 * v
def vT (b : Bool) (v ve n : Binary64) : Binary64 := vT0 b v n - SL.word 4618441417868443648 * ve

private theorem cw {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (SL.word w) ∧ val (SL.word w) = q := of_decodes h

/-- Multiples of a power of two. -/
private theorem grid_exact {i : ℕ} (hi : i ≤ 60) {m n : ℤ} {v : ℝ} (hv : v = m / 2 ^ (i + 4)) (h1 : |n / 4 - 6 * v| < 2 ^ 53 / 2 ^ (i + 3))
    (h2 : |n / 4 - 4 * v| < 2 ^ 53 / 2 ^ (i + 2)) (h3 : |(m : ℝ)| < 2 ^ 53) :
    OnGrid (n / 4 - 6 * v) ∧ OnGrid (n / 4 - 4 * v) ∧ OnGrid (4 * v) ∧ OnGrid (2 * v) := by
  have z : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℤ)) = 1 / 2 ^ j := fun j => by rw [zpow_neg, zpow_natCast, one_div]
  have p : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  have c3 : |m| < 2 ^ 53 := by rw [← Int.cast_abs] at h3; exact_mod_cast h3
  have e1 : (n : ℝ) / 4 - 6 * v = ((n * 2 ^ (i + 1) - 3 * m : ℤ) : ℝ) / 2 ^ (i + 3) := by rw [hv]; push_cast; field_simp; ring
  have e2 : (n : ℝ) / 4 - 4 * v = ((n * 2 ^ i - m : ℤ) : ℝ) / 2 ^ (i + 2) := by rw [hv]; push_cast; field_simp; ring
  have g : ∀ (K : ℤ) (j : ℕ), j ≤ 70 → |((K : ℤ) : ℝ) / 2 ^ j| < 2 ^ 53 / 2 ^ j → OnGrid ((K : ℝ) / 2 ^ j) := fun K j hj h => by
    refine ⟨K, -(j : ℤ), by rw [z]; ring, ?_, by omega⟩
    rw [abs_div, abs_of_pos (p j), div_lt_div_iff_of_pos_right (p j), ← Int.cast_abs] at h; exact_mod_cast h
  refine ⟨by rw [e1] at h1 ⊢; exact g _ _ (by omega) h1, by rw [e2] at h2 ⊢; exact g _ _ (by omega) h2,
    ⟨m, -((i + 2 : ℕ) : ℤ), by rw [z, hv]; field_simp; ring, c3, by omega⟩, ⟨m, -((i + 3 : ℕ) : ℤ), by rw [z, hv]; field_simp; ring, c3, by omega⟩⟩

/-- `v` as a multiple of its unit. -/
private theorem unit_of {v : ℝ} (hv : OnGrid v) {i : ℕ} (h1 : 1 / 2 ^ (i + 4) * 2 ^ 52 ≤ v) (h2 : v < 1 / 2 ^ (i + 4) * 2 ^ 53) :
    ∃ m : ℤ, v = m / 2 ^ (i + 4) ∧ |(m : ℝ)| < 2 ^ 53 := by
  have p : (0 : ℝ) < 2 ^ (i + 4) := by positivity
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) h1
  have z : (2 : ℝ) ^ (48 - (i : ℤ)) = 1 / 2 ^ (i + 4) * 2 ^ 52 := by
    rw [show (48 : ℤ) - i = -((i + 4 : ℕ) : ℤ) + ((52 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast, one_div]
  obtain ⟨m, hm⟩ := exists_int_of_le hv (48 - i) (by rw [abs_of_pos v0, z]; exact h1)
  have e : v = m / 2 ^ (i + 4) := by
    rw [hm, show (48 : ℤ) - i - 52 = -((i + 4 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, div_eq_mul_inv]
  refine ⟨m, e, ?_⟩
  have : (m : ℝ) = v * 2 ^ (i + 4) := by rw [e]; field_simp
  rw [this, abs_of_pos (mul_pos v0 p)]
  have := mul_lt_mul_of_pos_right h2 p
  rwa [mul_right_comm, one_div_mul_cancel p.ne', one_mul] at this

/-- The products and differences of `te` are exact. -/
private theorem te_grid {v : ℝ} {n : ℕ} (hv : OnGrid v) (v1 : 1 / 32 ≤ v) (v2 : v ≤ 34 / 100) (hn : |24 * v - n| ≤ 1 / 2 + 1 / 2 ^ 46) (h1 : v < 1 / 16 → n = 1) :
    OnGrid (n / 4 - 6 * v) ∧ OnGrid (n / 4 - 4 * v) ∧ OnGrid (4 * v) ∧ OnGrid (2 * v) := by
  obtain ⟨a, b⟩ := abs_le.1 hn
  have k : ∀ i : ℕ, i ≤ 60 → 1 / 2 ^ (i + 4) * 2 ^ 52 ≤ v → v < 1 / 2 ^ (i + 4) * 2 ^ 53 → |(n : ℝ) / 4 - 6 * v| < 2 ^ 53 / 2 ^ (i + 3) →
      |(n : ℝ) / 4 - 4 * v| < 2 ^ 53 / 2 ^ (i + 2) → OnGrid (n / 4 - 6 * v) ∧ OnGrid (n / 4 - 4 * v) ∧ OnGrid (4 * v) ∧ OnGrid (2 * v) := fun i hi u1 u2 u3 u4 => by
    obtain ⟨m, e, c⟩ := unit_of hv u1 u2
    have := grid_exact (n := n) hi e (by push_cast; exact u3) (by push_cast; exact u4) c
    simpa only [Int.cast_natCast] using this
  rcases lt_or_ge v (1 / 16) with h | h
  · have n1 := h1 h; subst n1
    exact k 53 (by norm_num) (by norm_num; linarith only [v1]) (by norm_num; linarith only [h])
      (by rw [abs_lt]; push_cast; constructor <;> norm_num <;> linarith only [v1, h]) (by rw [abs_lt]; push_cast; constructor <;> norm_num <;> linarith only [v1, h])
  rcases lt_or_ge v (1 / 8) with h' | h'
  · exact k 52 (by norm_num) (by norm_num; linarith only [h]) (by norm_num; linarith only [h'])
      (by rw [abs_lt]; constructor <;> norm_num <;> linarith only [a, b]) (by rw [abs_lt]; constructor <;> norm_num <;> linarith only [a, b, h, h'])
  rcases lt_or_ge v (1 / 4) with h'' | h''
  · exact k 51 (by norm_num) (by norm_num; linarith only [h']) (by norm_num; linarith only [h''])
      (by rw [abs_lt]; constructor <;> norm_num <;> linarith only [a, b]) (by rw [abs_lt]; constructor <;> norm_num <;> linarith only [a, b, h', h''])
  · exact k 50 (by norm_num) (by norm_num; linarith only [h'']) (by norm_num; linarith only [v2])
      (by rw [abs_lt]; constructor <;> norm_num <;> linarith only [a, b]) (by rw [abs_lt]; constructor <;> norm_num <;> linarith only [a, b, h'', v2])

/-- An integer by the large constant. -/
private theorem shift_int {k : Binary64} {P : ℝ} (fk : Fin64 k) (hk : val k = Model.roundAt fmt (P + 6755399441055744)) (p1 : 7 / 10 ≤ P) (p2 : P ≤ 8 + 1 / 4) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 8 ∧ val k = n + 6755399441055744 ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 7#64).toNat = n % 8 ∧ |P - n| ≤ 1 / 2 := by
  have h := abs_sub_round P
  have h' := abs_le.1 h
  have r1 : -1 < round P := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < round P by push_cast; linarith only [h'.2, p1])
  have r2 : round P < 10 := by exact_mod_cast (show ((round P : ℤ) : ℝ) < (10 : ℤ) by push_cast; linarith only [h'.1, p2])
  have g : OnGrid ((round P : ℝ) + 6755399441055744) := ⟨round P + 6755399441055744, 0, by push_cast; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have e := round_nearest g (P + 6755399441055744)
  rw [← hk, add_sub_add_right_eq_sub, abs_sub_comm (round P : ℝ)] at e
  have e' := abs_le.1 (e.trans h)
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fk) 52 (by
    rw [abs_of_nonneg (by linarith only [e'.1, p1])]; refine le_trans (by norm_num) (show (6755399441055744 : ℝ) ≤ val k by linarith only [e'.1, p1]))
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hN
  have n1 : 6755399441055744 < N := by exact_mod_cast (show ((6755399441055744 : ℤ) : ℝ) < N by push_cast; rw [← hN]; linarith only [e'.1, p1])
  have n2 : N < 6755399441055744 + 9 := by exact_mod_cast (show (N : ℝ) < ((6755399441055744 + 9 : ℤ) : ℝ) by push_cast; rw [← hN]; linarith only [e'.2, p2])
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N = n + 6755399441055744 := ⟨(N - 6755399441055744).toNat, by omega⟩
  have hk' : val k = n + 6755399441055744 := by rw [hN, hn]; push_cast; ring
  have hb := toNatBits_mod_normal k fk N 0 (by rw [hN, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
  have hw : ExecFloat.Binary.toNatBits k < 2 ^ 64 := (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
  refine ⟨n, by omega, by omega, hk', ?_, ?_⟩
  · rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    refine (Nat.and_two_pow_sub_one_eq_mod _ 3).trans ?_
    omega
  · rw [hk', show (n : ℝ) + 6755399441055744 - (P + 6755399441055744) = -(P - n) by ring, abs_neg] at e; exact e.trans h

/-- **The interval.** -/
theorem vK_near (b : Bool) {v : Binary64} (fv : Fin64 v) (v1 : 1 / 32 ≤ val v) (v2 : val v ≤ 334 / 1000) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 8 ∧ Fin64 (vN (vK b v)) ∧ val (vN (vK b v)) = n ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (vK b v)) &&& 7#64).toNat = n % 8 ∧
      |24 * val v - n| ≤ 1 / 2 + 1 / 2 ^ 46 ∧ (val v < 1 / 16 → n = 1) := by
  obtain ⟨fc, vc⟩ := cw (w := 4627448617123184639) (q := 6755399441055743 / 281474976710656) (by decide +kernel)
  obtain ⟨fs, vs⟩ := cw (w := 4843621399236968448) (q := 6755399441055744) (by decide +kernel)
  push_cast at vc vs
  -- the rounded integer, from `P` near `24v`
  have key : ∀ P : ℝ, |P - 24 * val v| ≤ 1 / 2 ^ 46 → Fin64 (vK b v) → val (vK b v) = Model.roundAt fmt (P + 6755399441055744) → (val v < 1 / 16 → P < 3 / 2) → ∃ n : ℕ,
      1 ≤ n ∧ n ≤ 8 ∧ Fin64 (vN (vK b v)) ∧ val (vN (vK b v)) = n ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (vK b v)) &&& 7#64).toNat = n % 8 ∧
      |24 * val v - n| ≤ 1 / 2 + 1 / 2 ^ 46 ∧ (val v < 1 / 16 → n = 1) := fun P hP fk hk hlt => by
    have q := abs_le.1 hP
    obtain ⟨n, n1, n2, hn, hw, hd⟩ := shift_int fk hk (le_trans (by norm_num) (show 3 / 4 - 1 / 2 ^ 46 ≤ P by linarith only [q.1, v1]))
      ((show P ≤ 8016 / 1000 + 1 / 2 ^ 46 by linarith only [q.2, v2]).trans (by norm_num))
    have hd' : val (vK b v) - val (SL.word 4843621399236968448) = n := by rw [hn, vs]; ring
    have nr : (n : ℝ) ≤ 8 := by exact_mod_cast n2
    obtain ⟨f, e⟩ := sub_ex fk fs (by rw [hd']; exact onGrid_int n (by rw [abs_lt]; constructor <;> omega)) (by
      rw [hd', abs_of_nonneg (Nat.cast_nonneg n)]; exact nr.trans (by norm_num))
    refine ⟨n, n1, n2, f, e.trans hd', hw, ?_, fun h => ?_⟩
    · have := abs_sub (P - n) (P - 24 * val v)
      rw [show P - n - (P - 24 * val v) = 24 * val v - n by ring] at this; linarith only [this, hd, hP]
    · have a := hlt h; have c := (abs_le.1 hd).1
      have : (n : ℝ) < 2 := by linarith only [a, c]
      have : n < 2 := by exact_mod_cast this
      omega
  have cv : |val (SL.word 4627448617123184639) * val v - 24 * val v| ≤ 1 / 2 ^ 48 := by
    rw [vc, show (6755399441055743 : ℝ) / 281474976710656 * val v - 24 * val v = -(1 / 2 ^ 48 * val v) by ring, abs_neg, abs_of_nonneg (by linarith only [v1])]
    linarith only [v2]
  have c0 := abs_le.1 cv
  cases b
  · -- a rounded product
    obtain ⟨f1, u1, e1⟩ := op_mul fc fv ((abs_le.2 ⟨by linarith only [c0.1, v1], by linarith only [c0.2, v2]⟩ : _ ≤ (9 : ℝ)).trans (by norm_num))
    have a9 : |val (SL.word 4627448617123184639) * val v| ≤ 9 := abs_le.2 ⟨by linarith only [c0.1, v1], by linarith only [c0.2, v2]⟩
    have e2 : |val (SL.word 4627448617123184639 * v) - 24 * val v| ≤ 1 / 2 ^ 46 := by
      have := abs_add_le (val (SL.word 4627448617123184639 * v) - val (SL.word 4627448617123184639) * val v) (val (SL.word 4627448617123184639) * val v - 24 * val v)
      rw [sub_add_sub_cancel] at this
      have n : (1 : ℝ) / 2 ^ 53 * 9 + 1 / 2 ^ 1000 + 1 / 2 ^ 48 ≤ 1 / 2 ^ 46 := by norm_num
      linarith only [this, e1, cv, a9, n]
    have e3 := abs_le.1 e2
    have f2 := add_fin f1 fs (by rw [vs, abs_of_nonneg (by linarith only [e3.1, v1])]; refine le_trans (show _ ≤ (6755399441055753 : ℝ) by linarith only [e3.2, v2]) (by norm_num))
    refine key _ e2 (by simpa only [vK, Bool.false_eq_true, ite_false] using f2) (by simp only [vK, Bool.false_eq_true, ite_false]; rw [add_val f2, vs]) fun h => ?_
    -- below `1/16` the product rounds below `3/2`
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fv) (-5) (by rw [abs_of_nonneg (by linarith only [v1])]; exact le_trans (by norm_num) v1)
    have m1 : m < 2 ^ 53 := by
      have : (m : ℝ) < 2 ^ 53 := by
        rw [hm, show ((-5 : ℤ) - 52) = -57 by norm_num] at h
        have := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 ^ 57)
        rw [mul_assoc, show (2 : ℝ) ^ (-57 : ℤ) * 2 ^ 57 = 1 by norm_num, mul_one] at this
        exact this.trans_le (by norm_num)
      exact_mod_cast this
    have m2 : val v ≤ (2 ^ 53 - 1) / 2 ^ 57 := by
      have : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (show m ≤ 2 ^ 53 - 1 by omega)
      rw [hm, show ((-5 : ℤ) - 52) = -57 by norm_num, show (2 : ℝ) ^ (-57 : ℤ) = 1 / 2 ^ 57 by norm_num, mul_one_div]
      exact div_le_div_of_nonneg_right this (by positivity)
    have g : OnGrid (3 / 2 - 1 / 2 ^ 52) := ⟨3 * 2 ^ 51 - 1, -52, by push_cast; norm_num, by norm_num, by norm_num⟩
    have := Model.roundAt_mono fmt (show val (SL.word 4627448617123184639) * val v ≤ 3 / 2 - 1 / 2 ^ 52 by
      rw [vc]; exact (mul_le_mul_of_nonneg_left m2 (by norm_num)).trans (by norm_num)) .nearest
    rw [roundAt_of_onGrid g, ← u1] at this
    exact this.trans_lt (by norm_num)
  · have f2 := fma_fin fc fv fs (by rw [vs, abs_of_nonneg (by linarith only [c0.1, v1])]; refine le_trans (show _ ≤ (6755399441055753 : ℝ) by linarith only [c0.2, v2]) (by norm_num))
    refine key (val (SL.word 4627448617123184639) * val v) (cv.trans (by norm_num)) (by simpa only [vK, ite_true] using f2) (by simp only [vK, ite_true]; rw [fma_val f2, vs]) fun h => ?_
    rw [vc]; linarith only [h, v1]

/-- **`te`**: within `2^-56 + 2^-99` of `n/4 - 6(v + ve)`. -/
theorem vT_near (b : Bool) {v ve w : Binary64} {n : ℕ} (fv : Fin64 v) (fe : Fin64 ve) (fw : Fin64 w) (v1 : 1 / 32 ≤ val v) (v2 : val v ≤ 334 / 1000) (hw : val w = n)
    (n8 : n ≤ 8) (hn : |24 * val v - n| ≤ 1 / 2 + 1 / 2 ^ 46) (h1 : val v < 1 / 16 → n = 1) (he : |val ve| ≤ 1 / 2 ^ 51) :
    Fin64 (vT b v ve w) ∧ |val (vT b v ve w) - (n / 4 - 6 * (val v + val ve))| ≤ 1 / 2 ^ 56 + 1 / 2 ^ 98 := by
  obtain ⟨g1, g2, g3, g4⟩ := te_grid (onGrid_val fv) v1 (by linarith only [v2]) hn h1
  obtain ⟨c1, d1⟩ := cw (w := 4598175219545276416) (q := 1 / 4) (by decide +kernel)
  obtain ⟨c2, d2⟩ := cw (w := 13841813454723219456) (q := -6) (by decide +kernel)
  obtain ⟨c3, d3⟩ := cw (w := 4616189618054758400) (q := 4) (by decide +kernel)
  obtain ⟨c4, d4⟩ := cw (w := 4611686018427387904) (q := 2) (by decide +kernel)
  obtain ⟨c5, d5⟩ := cw (w := 4618441417868443648) (q := 6) (by decide +kernel)
  push_cast at d1 d2 d3 d4 d5
  have a := abs_le.1 hn
  have nr : (n : ℝ) ≤ 8 := by exact_mod_cast n8
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have T : |(n : ℝ) / 4 - 6 * val v| ≤ 1 / 8 + 1 / 2 ^ 48 := abs_le.2 ⟨by linarith only [a.2], by linarith only [a.1]⟩
  have t0 : Fin64 (vT0 b v w) ∧ val (vT0 b v w) = n / 4 - 6 * val v := by
    have gn : OnGrid ((n : ℝ) / 4) := ⟨n, -2, by norm_num; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
    obtain ⟨f1, u1⟩ := mul_ok fw c1 (by rw [hw, d1, abs_of_nonneg (by positivity)]; linarith only [nr])
    rw [hw, d1, show (n : ℝ) * (1 / 4) = n / 4 by ring, roundAt_of_onGrid gn] at u1
    cases b
    · obtain ⟨f2, u2⟩ := mul_ok c3 fv (by rw [d3, abs_of_nonneg (by linarith only [v1])]; linarith only [v2])
      rw [d3, roundAt_of_onGrid g3] at u2
      obtain ⟨f3, u3⟩ := mul_ok c4 fv (by rw [d4, abs_of_nonneg (by linarith only [v1])]; linarith only [v2])
      rw [d4, roundAt_of_onGrid g4] at u3
      obtain ⟨f4, u4⟩ := sub_ex f1 f2 (by rw [u1, u2]; exact g2) (by rw [u1, u2, abs_le]; constructor <;> linarith only [v1, v2, nr, n0])
      obtain ⟨f5, u5⟩ := sub_ex f4 f3 (by rw [u4, u1, u2, u3, show (n : ℝ) / 4 - 4 * val v - 2 * val v = n / 4 - 6 * val v by ring]; exact g1)
        (by rw [u4, u1, u2, u3, abs_le]; constructor <;> linarith only [v1, v2, nr, n0])
      simp only [vT0, Bool.false_eq_true, ite_false]
      exact ⟨f5, by rw [u5, u4, u1, u2, u3]; ring⟩
    · have e : val (SL.word 13841813454723219456) * val v + val (w * SL.word 4598175219545276416) = n / 4 - 6 * val v := by rw [u1, d2]; ring
      have f := fma_fin c2 fv f1 (by rw [e]; exact T.trans (by norm_num))
      simp only [vT0, ite_true]
      exact ⟨f, by rw [fma_val f, e]; exact roundAt_of_onGrid g1⟩
  obtain ⟨f0, u0⟩ := t0
  have b1 : |val (SL.word 4618441417868443648) * val ve| ≤ 6 / 2 ^ 51 := by rw [d5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith only [he]
  obtain ⟨f1, -, e1⟩ := op_mul c5 fe (b1.trans (by norm_num))
  unfold vT
  generalize SL.word 4618441417868443648 * ve = p at *
  have b2 : |val p| ≤ 7 / 2 ^ 51 := by have := abs_le_of_sub e1; exact this.trans (le_trans (by linarith only [b1]) (by norm_num : (6 : ℝ) / 2 ^ 51 + (1 / 2 ^ 53 * (6 / 2 ^ 51) + 1 / 2 ^ 1000) ≤ _))
  have b3 : |val (vT0 b v w) - val p| ≤ 1 / 8 + 1 / 2 ^ 47 := (abs_sub _ _).trans (by rw [u0]; exact (add_le_add T b2).trans (by norm_num))
  obtain ⟨f2, -, e2⟩ := op_sub f0 f1 (b3.trans (by norm_num))
  refine ⟨f2, ?_⟩
  have := abs_add_le (val (vT0 b v w - p) - (val (vT0 b v w) - val p)) (-(val p - val (SL.word 4618441417868443648) * val ve))
  rw [abs_neg, show val (vT0 b v w - p) - (val (vT0 b v w) - val p) + -(val p - val (SL.word 4618441417868443648) * val ve) =
    val (vT0 b v w - p) - (n / 4 - 6 * (val v + val ve)) by rw [u0, d5]; ring] at this
  have n : (1 : ℝ) / 2 ^ 53 * (1 / 8 + 1 / 2 ^ 47) + 1 / 2 ^ 1000 + (1 / 2 ^ 53 * (6 / 2 ^ 51) + 1 / 2 ^ 1000) ≤ 1 / 2 ^ 56 + 1 / 2 ^ 98 := by norm_num
  linarith only [this, e1, e2, b1, b3, n]

end Mathri.Special.GammaInc
