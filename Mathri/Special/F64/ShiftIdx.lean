/-
The row of a table with centers `k/2^n`, `0 ≤ k ≤ 16`: `x + 1.5·2^(52-n)` rounds to the nearest center, whose number is
in the low bits of the word (`idx_spec`).
-/
module

public import Mathri.IR
public import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary64 of a known nonzero value, by its word. -/
theorem eq_of_val {x y : Binary64} (hv : val x = val y) (h0 : val y ≠ 0) : x = y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits y]
  congr 1
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-- The start of the row for `x`, `w` the word of `1.5·2^(52-n)` and `r0` the number of the first row. -/
def rowIdx (w : ℕ) (r0 : BitVec 32) (x : Binary64) : BitVec 32 :=
  (BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + ExecFloat.Binary.ofNatBits w))) + r0) <<< 4

/-- `rowIdx`. -/
def rowIdxIR {Γ : List Ty} (w : Exp Γ .f64) (r0 : Exp Γ .u32) (x : Exp Γ .f64) : Exp Γ .u32 :=
  .shl (.iadd (.trunc (.bits64 (.add64 x w))) r0) 4

/-- **The row.** -/
theorem idx_spec {n w : ℕ} (hn : n ≤ 20) (hw : ∀ k < 17, decodes (w + k) (3 * 2 ^ 51 / 2 ^ n + k / 2 ^ n) = true)
    (h32 : w % 2 ^ 32 = 0) (h64 : w + 17 < 2 ^ 64) (j : ℕ) {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x ≤ 16 / 2 ^ n) :
    ∃ k < 17, rowIdx w (BitVec.ofNat 32 j) x = BitVec.ofNat 32 (j + k) <<< 4 ∧ |val x - k / 2 ^ n| ≤ 1 / 2 ^ (n + 1) := by
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  have p1 : (2 : ℝ) ^ n ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hn
  have h00 := hw 0 (by norm_num)
  rw [Nat.add_zero, Nat.cast_zero, zero_div, add_zero] at h00
  obtain ⟨fM, vM⟩ := of_decodes h00
  push_cast at vM
  rw [le_div_iff₀ p0] at h1
  have hM : (3 * 2 ^ 51 / 2 ^ n : ℝ) ≤ 2 ^ 53 := by
    rw [div_le_iff₀ p0]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith only [this]
  have x16 : val x ≤ 16 := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_left this h0
    linarith only [this, h1]
  have hM0 : (0 : ℝ) < 3 * 2 ^ 51 / 2 ^ n := by positivity
  obtain ⟨ft, vt⟩ := add_ok fx fM (by
    rw [vM, abs_of_nonneg (by linarith only [h0, hM0])]; linarith only [x16, hM])
  rw [vM] at vt
  -- the nearest center is on the grid
  have hr := abs_sub_round (val x * 2 ^ n)
  have r0 : 0 ≤ round (val x * 2 ^ n) := by
    have := (abs_le.1 hr).2
    have : (-1 : ℝ) < round (val x * 2 ^ n) := by linarith only [this, mul_nonneg h0 p0.le]
    have : (-1 : ℤ) < round (val x * 2 ^ n) := by exact_mod_cast this
    omega
  have r1 : round (val x * 2 ^ n) ≤ 16 := by
    have := (abs_le.1 hr).1
    have : (round (val x * 2 ^ n) : ℝ) < 17 := by linarith only [this, h1]
    have : round (val x * 2 ^ n) < 17 := by exact_mod_cast this
    omega
  have e2 : (2 : ℝ) ^ (-(n : ℤ)) = 1 / 2 ^ n := by rw [zpow_neg, zpow_natCast, one_div]
  have g := onGrid_of_int (3 * 2 ^ 51 + round (val x * 2 ^ n)) (-(n : ℤ)) (by rw [abs_of_nonneg (by omega)]; norm_num; omega) (by omega)
  have near := round_nearest g (val x + 3 * 2 ^ 51 / 2 ^ n)
  rw [← vt, e2] at near
  have near' : |val (x + ExecFloat.Binary.ofNatBits w) - (val x + 3 * 2 ^ 51 / 2 ^ n)| ≤ 1 / 2 ^ (n + 1) := by
    refine near.trans ?_
    rw [show ((3 * 2 ^ 51 + round (val x * 2 ^ n) : ℤ) : ℝ) * (1 / 2 ^ n) - (val x + 3 * 2 ^ 51 / 2 ^ n) =
      -(val x * 2 ^ n - round (val x * 2 ^ n)) / 2 ^ n by push_cast; field_simp; ring, abs_div, abs_neg, abs_of_pos p0, pow_succ,
      ← div_div, div_le_iff₀ p0]
    refine hr.trans (le_of_eq ?_); field_simp
  have small : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val ft) (52 - n) (by
    have h2 : (2 : ℝ) ^ (52 - (n : ℤ)) = 2 * 2 ^ 51 / 2 ^ n := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), e2, show (52 : ℤ) = ((52 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
    have h3 : (1 : ℝ) + 2 * 2 ^ 51 / 2 ^ n ≤ 3 * 2 ^ 51 / 2 ^ n := by
      rw [← sub_nonneg, show (3 : ℝ) * 2 ^ 51 / 2 ^ n - (1 + 2 * 2 ^ 51 / 2 ^ n) = (2 ^ 51 - 2 ^ n) / 2 ^ n by field_simp; ring]
      exact div_nonneg (by linarith only [p1]) p0.le
    rw [h2]
    refine le_trans ?_ (le_abs_self _)
    linarith only [(abs_le.1 near').1, small, h0, h3])
  rw [show (52 : ℤ) - n - 52 = -(n : ℤ) by ring, e2] at hm
  have hk : |val x - ((m - 3 * 2 ^ 51 : ℤ) : ℝ) / 2 ^ n| ≤ 1 / 2 ^ (n + 1) := by
    rw [hm, abs_sub_comm] at near'
    refine le_of_eq_of_le ?_ near'
    congr 1; push_cast; field_simp; ring
  have hk' : |val x * 2 ^ n - ((m - 3 * 2 ^ 51 : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [show val x * 2 ^ n - ((m - 3 * 2 ^ 51 : ℤ) : ℝ) = (val x - ((m - 3 * 2 ^ 51 : ℤ) : ℝ) / 2 ^ n) * 2 ^ n by field_simp, abs_mul,
      abs_of_pos p0, ← le_div_iff₀ p0]
    refine hk.trans (le_of_eq ?_); rw [pow_succ]; field_simp
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = m - 3 * 2 ^ 51 := ⟨_, rfl⟩
  rw [← hq] at hk hk'
  obtain ⟨k1, k2⟩ := abs_le.1 hk'
  have m0 : 0 ≤ q := by
    have : (-1 : ℝ) < q := by linarith only [k2, mul_nonneg h0 p0.le]
    have : (-1 : ℤ) < q := by exact_mod_cast this
    omega
  have m1 : q < 17 := by
    have : (q : ℝ) < 17 := by linarith only [k1, h1]
    exact_mod_cast this
  obtain ⟨k, hkm⟩ := Int.eq_ofNat_of_zero_le m0
  have k17 : k < 17 := by omega
  rw [show q = (k : ℤ) from hkm] at hk
  refine ⟨k, k17, ?_, by rwa [Int.cast_natCast] at hk⟩
  obtain ⟨-, vk⟩ := of_decodes (hw k k17)
  push_cast at vk
  have hv : val (x + ExecFloat.Binary.ofNatBits w) = val (ExecFloat.Binary.ofNatBits (w + k) : Binary64) := by
    rw [vk, hm, show m = 3 * 2 ^ 51 + (k : ℤ) by omega]; push_cast; ring
  have := eq_of_val hv (by rw [vk]; positivity)
  unfold rowIdx
  rw [this, toNatBits_ofNatBits64 _ (by omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Mathri.Special.F64
