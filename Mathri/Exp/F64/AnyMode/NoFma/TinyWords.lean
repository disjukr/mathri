/-
What `Mathri.Exp.NoFmaAlt.tinyDir_encl` needs of the sum and of the doubles: the sign of the sum in any
mode (`sum_sign`), the words of the doubles near `1` and the gaps between them.
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.Tiny
import Mathri.Exp.F64.IN.TinyErr
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.TwoSum
import Mathri.Exp2.F64.IN.Fast

@[expose] public section

namespace Mathri.Exp.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The sum -/

/-- **The sum with the sign of `S`** in any mode: `q + h` exact where they cancel, `ab` exact, `R'`
near `R`. -/
theorem sum_sign (m : Mode) {q h ab R R' X2 : ℝ} (hX : X2 ≤ 1 / 2 ^ 76)
    (hX0 : 1 / 2 ^ 112 ≤ X2) (hab : |ab| ≤ X2 / 2 ^ 24) (hR : |R| ≤ X2 / 2 ^ 37)
    (hR' : |R' - R| ≤ X2 / 2 ^ 86) (hS : 1 / 2 ^ 161 < |q + h + ab + R|)
    (hg : |q + h| ≤ X2 / 2 ^ 20 → OnGrid (q + h)) {s1 s2 s : ℝ}
    (h1 : s1 = Model.roundAt fmt (q + h) m) (h2 : s2 = Model.roundAt fmt (s1 + ab) m)
    (h3 : s = Model.roundAt fmt (s2 + R') m) :
    (0 < q + h + ab + R → 0 < s) ∧ (q + h + ab + R < 0 → s < 0) := by
  set S := q + h + ab + R with hSd
  have hη : (η : ℝ) ≤ 1 / 2 ^ 1000 := η_le'
  have hu : 2 * (u : ℝ) = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have err : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 2 * η := fun v => by
    have := roundAtM_err m v
    rwa [hu, one_div_mul_eq_div] at this
  have e2 := err (s1 + ab)
  rw [← h2] at e2
  have eT : |s1 + ab| ≤ |S| + |R| + |s1 - (q + h)| := by
    rw [show s1 + ab = S - R + (s1 - (q + h)) by rw [hSd]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have near : |s2 + R' - S| ≤ 3 * |S| / 4 := by
    have split : |s2 + R' - S| ≤ |s1 - (q + h)| + |s2 - (s1 + ab)| + |R' - R| := by
      rw [show s2 + R' - S = (s1 - (q + h)) + (s2 - (s1 + ab)) + (R' - R) by rw [hSd]; ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hS0 := abs_nonneg S
    by_cases c : |q + h| ≤ X2 / 2 ^ 20
    · have e1 : s1 - (q + h) = 0 := by rw [h1, roundAtM_of_onGrid m (hg c), sub_self]
      rw [e1, abs_zero] at split eT
      linarith only [split, e2, eT, hR, hR', hS, hX, hη, hS0]
    · push Not at c
      have e1 := err (q + h)
      rw [← h1] at e1
      have hq : |q + h| ≤ |S| + |ab| + |R| := by
        rw [show q + h = S - ab - R by rw [hSd]; ring]
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have big : X2 / 2 ^ 21 ≤ |S| := by linarith only [c, hq, hab, hR, hX0]
      linarith only [split, e1, e2, eT, hq, hab, hR, hR', big, hS, hη, hS0]
  have hv : 1 / 2 ^ 163 ≤ |s2 + R'| := by
    have := abs_sub_abs_le_abs_sub S (s2 + R')
    rw [abs_sub_comm] at this
    linarith only [this, near, hS]
  have es := err (s2 + R')
  rw [← h3] at es
  have hs : |s - (s2 + R')| ≤ |s2 + R'| / 2 := by
    linarith only [es, hv, hη]
  have a1 := abs_le.1 near
  have a2 := abs_le.1 hs
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [abs_of_pos c] at a1
    have v0 : 0 < s2 + R' := by linarith only [a1.1, c]
    rw [abs_of_pos v0] at a2
    linarith only [a2.1, v0]
  · rw [abs_of_neg c] at a1
    have v0 : s2 + R' < 0 := by linarith only [a1.2, c]
    rw [abs_of_neg v0] at a2
    linarith only [a2.2, v0]

/-! ## Words near 1 -/

theorem pos_word {c : Binary64} (fc : Fin64 c) (h1 : 1 ≤ val c) (h2 : val c < 2) :
    ∃ n : ℕ, n < 2 ^ 52 ∧ ExecFloat.Binary.toNatBits c = 1023 * 2 ^ 52 + n ∧
      val c = 1 + n / 2 ^ 52 := by
  have hw := toNatBits_lt64 c
  have w1 : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
  have w2 : wordAbs (1024 * 2 ^ 52) = 2 := by unfold wordAbs; norm_num
  have s : ExecFloat.Binary.toNatBits c < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign c fc).2.1 (not_lt.1 h)
    linarith only [this, h1]
  have lo : 1023 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits c := by
    by_contra h
    have := (word_cmp fc (c := 1023 * 2 ^ 52) (by norm_num)).1 (by omega)
    rw [w1, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h1]
  have hi : ExecFloat.Binary.toNatBits c < 1024 * 2 ^ 52 := by
    by_contra h
    have := word_ge fc (c := 1024 * 2 ^ 52) (by norm_num) (by omega)
    rw [w2, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h2]
  obtain ⟨n, hn⟩ : ∃ n, ExecFloat.Binary.toNatBits c = 1023 * 2 ^ 52 + n :=
    ⟨ExecFloat.Binary.toNatBits c - 1023 * 2 ^ 52, by omega⟩
  have hn2 : n < 2 ^ 52 := by omega
  refine ⟨n, hn2, hn, ?_⟩
  obtain ⟨-, v⟩ := val_ofNatBits_grid false 1022 (2 ^ 52 + n) (by omega) (by norm_num)
    (Or.inr (by omega))
  rw [show (if false then 2 ^ 63 else 0) + 1022 * 2 ^ 52 + (2 ^ 52 + n) =
    ExecFloat.Binary.toNatBits c by rw [hn]; simp only [Bool.false_eq_true, ite_false]; omega,
    ExecFloat.Binary.ofNatBits_toNatBits] at v
  rw [v]
  simp only [Bool.false_eq_true, ite_false]
  push_cast
  norm_num [zpow_neg]
  ring

theorem low_word {c : Binary64} (fc : Fin64 c) (h1 : 3 / 4 ≤ val c) (h2 : val c ≤ 1) :
    ∃ n : ℕ, n ≤ 2 ^ 51 ∧ ExecFloat.Binary.toNatBits c = 1023 * 2 ^ 52 - n ∧
      val c = 1 - n / 2 ^ 53 := by
  have hw := toNatBits_lt64 c
  have w1 : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
  have w2 : wordAbs (1022 * 2 ^ 52 + 2 ^ 51) = 3 / 4 := by unfold wordAbs; norm_num
  have s : ExecFloat.Binary.toNatBits c < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign c fc).2.1 (not_lt.1 h)
    linarith only [this, h1]
  have hi : ExecFloat.Binary.toNatBits c ≤ 1023 * 2 ^ 52 := by
    by_contra h
    have := (word_cmp fc (c := 1023 * 2 ^ 52) (by norm_num)).2.2 (by omega)
    rw [w1, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h2]
  have lo : 1022 * 2 ^ 52 + 2 ^ 51 ≤ ExecFloat.Binary.toNatBits c := by
    by_contra h
    have := (word_cmp fc (c := 1022 * 2 ^ 52 + 2 ^ 51) (by norm_num)).1 (by omega)
    rw [w2, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h1]
  obtain ⟨n, hn⟩ : ∃ n, ExecFloat.Binary.toNatBits c = 1023 * 2 ^ 52 - n ∧ n ≤ 2 ^ 51 :=
    ⟨1023 * 2 ^ 52 - ExecFloat.Binary.toNatBits c, by omega, by omega⟩
  refine ⟨n, hn.2, hn.1, ?_⟩
  obtain ⟨-, v⟩ := val_ofNatBits_grid false 1021 (2 ^ 53 - n) (by omega) (by norm_num)
    (Or.inr (by omega))
  rw [show (if false then 2 ^ 63 else 0) + 1021 * 2 ^ 52 + (2 ^ 53 - n) =
    ExecFloat.Binary.toNatBits c by rw [hn.1]; simp only [Bool.false_eq_true, ite_false]; omega,
    ExecFloat.Binary.ofNatBits_toNatBits] at v
  rw [v]
  simp only [Bool.false_eq_true, ite_false]
  rw [Nat.cast_sub (by omega), show (((1021 : ℕ) : ℤ) - 1074) = -53 by norm_num, zpow_neg]
  push_cast
  ring

theorem pos_of_word (n : ℕ) (hn : n < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 + n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 + n) : Binary64) = 1 + n / 2 ^ 52 := by
  obtain ⟨f, v⟩ := val_ofNatBits_grid false 1022 (2 ^ 52 + n) (by omega) (by norm_num)
    (Or.inr (by omega))
  rw [show (if false then 2 ^ 63 else 0) + 1022 * 2 ^ 52 + (2 ^ 52 + n) = 1023 * 2 ^ 52 + n by
    simp only [Bool.false_eq_true, ite_false]; omega] at f v
  refine ⟨f, ?_⟩
  rw [v]
  simp only [Bool.false_eq_true, ite_false]
  push_cast
  norm_num [zpow_neg]
  ring

theorem low_of_word (n : ℕ) (hn : n ≤ 2 ^ 51) :
    Fin64 (ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 - n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 - n) : Binary64) = 1 - n / 2 ^ 53 := by
  obtain ⟨f, v⟩ := val_ofNatBits_grid false 1021 (2 ^ 53 - n) (by omega) (by norm_num)
    (Or.inr (by omega))
  rw [show (if false then 2 ^ 63 else 0) + 1021 * 2 ^ 52 + (2 ^ 53 - n) = 1023 * 2 ^ 52 - n by
    simp only [Bool.false_eq_true, ite_false]; omega] at f v
  refine ⟨f, ?_⟩
  rw [v]
  simp only [Bool.false_eq_true, ite_false]
  rw [Nat.cast_sub (by omega), show (((1021 : ℕ) : ℤ) - 1074) = -53 by norm_num, zpow_neg]
  push_cast
  ring

/-- A double from `1/2` up is a multiple of `2^-53`, from `1` up of `2^-52`. -/
theorem grid_mult {z : ℝ} (hz : OnGrid z) (j : ℕ) (hj : (j = 53 ∧ 1 / 2 ≤ z) ∨ (j = 52 ∧ 1 ≤ z)) : ∃ n : ℤ, z = n / 2 ^ j := by
  obtain ⟨M, e, rfl, hM, -⟩ := hz
  have hM' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast (le_abs_self M).trans_lt hM
  have key : -(j : ℤ) ≤ e := by
    by_contra c
    have a : (2 : ℝ) ^ e ≤ 2 ^ (-(j : ℤ) - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have pe := two_zpow_pos e
    have b : (M : ℝ) * 2 ^ e < 2 ^ 53 * 2 ^ (-(j : ℤ) - 1) :=
      (mul_lt_mul_of_pos_right hM' pe).trans_le (mul_le_mul_of_nonneg_left a (by norm_num))
    rcases hj with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
    · rw [show (2 : ℝ) ^ 53 * 2 ^ (-((53 : ℕ) : ℤ) - 1) = 1 / 2 by norm_num] at b
      linarith only [b, hz]
    · rw [show (2 : ℝ) ^ 53 * 2 ^ (-((52 : ℕ) : ℤ) - 1) = 1 by norm_num] at b
      linarith only [b, hz]
  refine ⟨M * 2 ^ (e + j).toNat, ?_⟩
  rw [eq_div_iff (by positivity)]
  push_cast
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℝ)
    (e + j).toNat, Int.toNat_of_nonneg (by omega)]

/-- No double lies strictly between a grid point `n/2^j` and a number within `2^-j` of it. -/
theorem gap_grid {c : Binary64} {h : ℝ} {j : ℕ} {N : ℤ} (hc : val c = N / 2 ^ j)
    (near : |h - val c| < 1 / 2 ^ j)
    (mult : ∀ z : Binary64, Fin64 z → (val c < val z ∨ (val z < val c ∧ val c - 1 / 2 ^ j < val z)) →
      ∃ n : ℤ, val z = n / 2 ^ j) : Gap c h := by
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  have nn := abs_lt.1 near
  intro z hz
  refine ⟨fun hcz => ?_, fun hzc => ?_⟩
  · obtain ⟨n, hn⟩ := mult z hz (.inl hcz)
    have : (N : ℝ) < n := by
      rw [hc, hn] at hcz
      exact (div_lt_div_iff_of_pos_right pj).1 hcz
    have : N + 1 ≤ n := by exact_mod_cast this
    have : ((N : ℝ) + 1) / 2 ^ j ≤ n / 2 ^ j :=
      (div_le_div_iff_of_pos_right pj).2 (by exact_mod_cast this)
    rw [add_div, ← hc, ← hn] at this
    linarith only [this, nn.2]
  · by_cases c1 : val c - 1 / 2 ^ j < val z
    · obtain ⟨n, hn⟩ := mult z hz (.inr ⟨hzc, c1⟩)
      have : (n : ℝ) < N := by
        rw [hc, hn] at hzc
        exact (div_lt_div_iff_of_pos_right pj).1 hzc
      have : n + 1 ≤ N := by exact_mod_cast this
      have : ((n : ℝ) + 1) / 2 ^ j ≤ N / 2 ^ j :=
        (div_le_div_iff_of_pos_right pj).2 (by exact_mod_cast this)
      rw [add_div, ← hc, ← hn] at this
      linarith only [this, c1]
    · linarith only [not_lt.1 c1, nn.1]

theorem endsSF_pos {c : Binary64} (fc : Fin64 c) (c0 : 0 < val c) (e : BitVec 64) :
    endsSF c e = endsF c e := by
  obtain ⟨w0, w1⟩ := word_pos fc c0
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 c)
  have h0 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) >>> 63 = 0#64 := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  unfold endsSF endsF
  rw [ite_eq_left (by rw [hw, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; omega)]
  simp only [h0, BitVec.sub_self, BitVec.xor_zero, BitVec.sub_zero]

/-- The test of the program, on the words: `a < |b|`. -/
theorem word_lt_iff {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha : ExecFloat.Binary.toNatBits a < 2 ^ 63) (a0 : 1 / 2 ^ 60 ≤ val a) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) &&& 0x7fffffffffffffff#64).toNat ↔
      val a < |val b| := by
  rw [word64_abs_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]
  have av : |val a| = val a := abs_of_nonneg (le_trans (by positivity) a0)
  have c56 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  by_cases c : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b % 2 ^ 63
  · have eb := (word_cmp fb c).2.1 rfl
    have hc := word_cmp fa c
    rw [av, ← eb, Nat.mod_eq_of_lt ha] at hc
    constructor
    · exact hc.1
    · intro h
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b % 2 ^ 63) with
        l | l | l
      · exact l
      · exact absurd (hc.2.1 l) (ne_of_lt h)
      · exact absurd (hc.2.2 l) (not_lt.2 h.le)
  · have bs := abs_val_lt_of_word (x := b) (by omega)
    constructor
    · intro h
      have as := abs_val_lt_of_word (x := a) (by rw [Nat.mod_eq_of_lt ha]; omega)
      rw [av] at as
      exact absurd (lt_of_lt_of_le as c56) (not_lt.2 a0)
    · intro h
      exact absurd (lt_of_lt_of_le (h.trans bs) c56) (not_lt.2 a0)

end Mathri.Exp.NoFmaAlt
