/-
The scaling of the binary64 Bessel functions of large arguments: `a = b·2^(2k)` with `1 ≤ b < 4`, by the words.

* `kW`, `bF`, `sc_spec`: `2k·2^52`, `b`;
* `pF`, `pF_spec`: `2^(s - 2k)`;
* `dn_spec`: `v·2^-k`, a subtraction from the word of `v`.
-/
module

public import Mathri.F64.Scale
public import Mathri.F64.Ops
import Mathri.F64.EndsZ
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2k·2^52` from the word of `a`. -/
def kW (ax : BitVec 64) : BitVec 64 := (ax - 0x3ff0000000000000#64) &&& 0x7fe0000000000000#64

def bF (ax : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (ax - kW ax).toNat

/-- `2^(s - 2k)`. -/
def pF (s : ℕ) (K : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 ((1023 + s) * 2 ^ 52) - K).toNat

private theorem and_mask (n : ℕ) : n &&& 0x7fe0000000000000 = n / 2 ^ 53 % 2 ^ 10 * 2 ^ 53 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 0x7fe0000000000000 = (2 ^ 10 - 1) * 2 ^ 53 by norm_num, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 53 ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]; exact Bool.and_comm _ _
  · simp [h]

theorem kW_nat {n : ℕ} (h0 : 1023 * 2 ^ 52 ≤ n) (h1 : n < 2047 * 2 ^ 52) :
    ∃ k : ℕ, k ≤ 511 ∧ (kW (BitVec.ofNat 64 n)).toNat = k * 2 ^ 53 ∧ 1023 ≤ n / 2 ^ 52 ∧ 2 * k = n / 2 ^ 52 - 1023 - (n / 2 ^ 52 - 1023) % 2 := by
  refine ⟨(n - 1023 * 2 ^ 52) / 2 ^ 53, by omega, ?_, by omega, by omega⟩
  unfold kW
  have e : (BitVec.ofNat 64 n - 0x3ff0000000000000#64).toNat = n - 1023 * 2 ^ 52 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_and, e, show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl, and_mask, Nat.mod_eq_of_lt (by omega)]

private theorem val_lt {v : Binary64} (fv : Fin64 v) : |val v| < 2 ^ (1024 : ℤ) := by
  refine (abs_val_le_max fv).trans_lt ?_
  rw [posMax_eq, show (1024 : ℤ) = 971 + 53 by norm_num, zpow_add₀ (by norm_num), mul_comm]
  exact mul_lt_mul_of_pos_left (by norm_num) (two_zpow_pos _)

private theorem ofInt_neg (k : ℕ) : BitVec.ofInt 64 (-(k : ℤ) * 2 ^ 52) = -BitVec.ofNat 64 (k * 2 ^ 52) := by
  rw [show -(k : ℤ) * 2 ^ 52 = -((k * 2 ^ 52 : ℕ) : ℤ) by push_cast; ring, BitVec.ofInt_neg, BitVec.ofInt_natCast]

private theorem dn_pos {v : Binary64} (fv : Fin64 v) {k : ℕ} (hk : k ≤ 1022) (h0 : (2 : ℝ) ^ (-1022 + k : ℤ) ≤ val v) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 52)).toNat : Binary64) =
        val v * 2 ^ (-(k : ℤ)) := by
  have p := two_zpow_pos (-(k : ℤ))
  have v0 := (two_zpow_pos _).trans_le h0
  have le1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have S := scale_word fv (-(k : ℤ)) ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h0)
    (by have := mul_le_mul_of_nonneg_right h0 p.le
        rwa [← zpow_add₀ (by norm_num), show (-1022 + k + -(k : ℤ)) = -1022 by ring] at this)
    ((mul_le_of_le_one_right v0.le le1).trans_lt ((le_abs_self _).trans_lt (val_lt fv)))
  rwa [ofInt_neg, ← sub_eq_add_neg] at S

private theorem sub_xor (U K : BitVec 64) : (U - K) ^^^ 0x8000000000000000#64 = (U ^^^ 0x8000000000000000#64) - K := by
  apply BitVec.eq_of_toNat_eq
  have a := U.isLt
  have b := K.isLt
  simp only [toNat_xor_sign64, BitVec.toNat_sub]
  omega

/-- **A power of two down by the word.** -/
theorem dn_spec {v : Binary64} (fv : Fin64 v) {k : ℕ} (hk : k ≤ 1022) (h0 : (2 : ℝ) ^ (-1022 + k : ℤ) ≤ |val v|) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 52)).toNat : Binary64) =
        val v * 2 ^ (-(k : ℤ)) := by
  rcases le_or_gt 0 (val v) with h | h
  · rw [abs_of_nonneg h] at h0; exact dn_pos fv hk h0
  · rw [abs_of_neg h] at h0
    have w : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) ^^^ 0x8000000000000000#64 ^^^ 0x8000000000000000#64 := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    have z : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat = ExecFloat.Binary.toNatBits v := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 v)
    have hv : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)).toNat : Binary64) = v := by
      rw [z]; exact ExecFloat.Binary.ofNatBits_toNatBits v
    obtain ⟨fu, vu⟩ := val_xor_sign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) (by rw [hv]; exact fv)
    rw [hv] at vu
    set U := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) ^^^ 0x8000000000000000#64 with hU
    have wu : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits U.toNat : Binary64)) = U := by
      rw [toNatBits_ofNatBits_lt _ U.isLt]; exact BitVec.ofNat_toNat 64 U |>.trans (by simp)
    obtain ⟨f1, v1⟩ := dn_pos fu hk (by rw [vu]; exact h0)
    rw [wu] at f1 v1
    obtain ⟨f2, v2⟩ := val_xor_sign _ f1
    have e : (U - BitVec.ofNat 64 (k * 2 ^ 52)) ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 52) := by
      exact (sub_xor _ _).trans (congrArg (· - _) w.symm)
    rw [e] at f2 v2
    refine ⟨f2, ?_⟩
    rw [v2, v1, vu]; ring

theorem sc_spec {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x) :
    ∃ k : ℕ, k ≤ 511 ∧ kW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) = BitVec.ofNat 64 (k * 2 ^ 53) ∧
      Fin64 (bF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧ val (bF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) * 2 ^ (2 * k) = val x ∧
      1 ≤ val (bF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧ val (bF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) < 4 := by
  have hx := val_lt fx
  have x0 : 0 < val x := by linarith only [h1]
  rw [abs_of_pos x0] at hx
  have s63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x fx).2.1 (by omega)
    linarith only [this, x0]
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := x) (by omega)
    rw [abs_of_pos x0] at this
    exact absurd (h1.trans_lt this) (not_lt.2 (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
  have w := val_word fx h0
  rw [ite_eq_left s63, one_mul, Nat.mod_eq_of_lt s63] at w
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x)
  rw [← w] at b1 b2
  set n := ExecFloat.Binary.toNatBits x
  have E1 : 1023 ≤ n / 2 ^ 52 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ((zpow_zero (2 : ℝ)).trans_le h1 |>.trans_lt b2)
    omega
  have E2 : n / 2 ^ 52 < 2047 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (b1.trans_lt hx)
    omega
  obtain ⟨k, k1, k2, -, k3⟩ := kW_nat (n := n) (by omega) (by omega)
  have kw : kW (BitVec.ofNat 64 n) = BitVec.ofNat 64 (k * 2 ^ 53) := by
    apply BitVec.eq_of_toNat_eq; rw [k2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have p := two_zpow_pos (-(2 * k : ℕ) : ℤ)
  have q : (2 : ℝ) ^ (-(2 * k : ℕ) : ℤ) * 2 ^ (2 * k) = 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  obtain ⟨f, v⟩ := dn_pos fx (k := 2 * k) (by omega) (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) b1)
  rw [show 2 * k * 2 ^ 52 = k * 2 ^ 53 by ring] at f v
  refine ⟨k, k1, kw, ?_⟩
  unfold bF
  rw [kw]
  refine ⟨f, by rw [v, mul_assoc, q, mul_one], ?_, ?_⟩
  · rw [v]
    have a := mul_le_mul_of_nonneg_right b1 p.le
    rw [← zpow_add₀ (by norm_num)] at a
    exact le_trans (one_le_zpow₀ (by norm_num) (by omega)) a
  · rw [v]
    have a := mul_lt_mul_of_pos_right b2 p
    rw [← zpow_add₀ (by norm_num)] at a
    refine a.trans_le (le_trans (zpow_le_zpow_right₀ (by norm_num) (show _ ≤ (2 : ℤ) by omega)) (by norm_num))

theorem pF_spec {s k : ℕ} (hs : s ≤ 10) (hk : k ≤ 511) :
    Fin64 (pF s (BitVec.ofNat 64 (k * 2 ^ 53))) ∧ val (pF s (BitVec.ofNat 64 (k * 2 ^ 53))) = 2 ^ (s : ℤ) * 2 ^ (-(2 * k : ℕ) : ℤ) := by
  obtain ⟨f0, v0⟩ : Fin64 (ExecFloat.Binary.ofNatBits ((1023 + s) * 2 ^ 52) : Binary64) ∧ val (ExecFloat.Binary.ofNatBits ((1023 + s) * 2 ^ 52) : Binary64) = 2 ^ (s : ℤ) := by
    have h : ∀ s < 11, decodes ((1023 + s) * 2 ^ 52) (2 ^ s) = true := by decide +kernel
    obtain ⟨f, v⟩ := of_decodes (h s (by omega))
    exact ⟨f, by rw [v]; push_cast; rfl⟩
  have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits ((1023 + s) * 2 ^ 52) : Binary64) = (1023 + s) * 2 ^ 52 :=
    toNatBits_ofNatBits_lt _ (by omega)
  have g : (1 : ℝ) ≤ 2 ^ (s : ℤ) := one_le_zpow₀ (by norm_num) (by omega)
  obtain ⟨f, v⟩ := dn_pos f0 (k := 2 * k) (by omega) (by
    rw [v0]; exact (zpow_le_one_of_nonpos₀ (by norm_num) (by push_cast; omega)).trans g)
  rw [b, v0, show 2 * k * 2 ^ 52 = k * 2 ^ 53 by ring] at v
  rw [b, show 2 * k * 2 ^ 52 = k * 2 ^ 53 by ring] at f
  exact ⟨f, v⟩

end Mathri.Special.BesselJ.F64
