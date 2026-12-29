/-
The row `k` of the arctangent's table: rounding by adding `3·2^51` (`cell_ok`).
-/
module

public import Mathri.IR
public import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem shT : ∀ k < 65, decodes (0x4338000000000000 + k) (3 * 2 ^ 51 + k) = true := by decide +kernel

/-- `x + 3·2^51`: the integer `k` next to `x`, in the last bits and as a number. -/
theorem cell_ok {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x < 127 / 2) :
    ∃ k : ℕ, k ≤ 63 ∧ ExecFloat.Binary.toNatBits (x + d64 0x4338000000000000) = 0x4338000000000000 + k ∧
      Fin64 (x + d64 0x4338000000000000 - d64 0x4338000000000000) ∧ val (x + d64 0x4338000000000000 - d64 0x4338000000000000) = k ∧ |val x - k| ≤ 1 / 2 := by
  have h00 := shT 0 (by norm_num)
  rw [Nat.add_zero] at h00
  obtain ⟨fM, vM⟩ := of_decodes h00
  push_cast at vM
  rw [add_zero] at vM
  obtain ⟨ft, vt⟩ := add_ok fx fM (by rw [vM, abs_of_nonneg (by linarith only [h0])]; norm_num; linarith only [h1])
  rw [vM] at vt
  have hr := abs_le.1 (abs_sub_round (val x))
  have r0 : 0 ≤ round (val x) := by
    have : (-1 : ℝ) < round (val x) := by linarith only [hr.2, h0]
    have : (-1 : ℤ) < round (val x) := by exact_mod_cast this
    omega
  have r1 : round (val x) ≤ 63 := by
    have : (round (val x) : ℝ) < (64 : ℤ) := by push_cast; linarith only [hr.1, h1]
    have : round (val x) < 64 := by exact_mod_cast this
    omega
  have g := onGrid_of_int (3 * 2 ^ 51 + round (val x)) 0 (by rw [abs_of_nonneg (by omega)]; norm_num; omega) (by omega)
  have near := round_nearest g (val x + 3 * 2 ^ 51)
  rw [← vt, zpow_zero, mul_one] at near
  have near : |val (x + d64 0x4338000000000000) - (val x + 3 * 2 ^ 51)| ≤ 1 / 2 := by
    refine (near.trans (le_of_eq ?_)).trans (abs_sub_round (val x))
    rw [← abs_neg]; congr 1; push_cast; ring
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val ft) 52 (by
    refine le_trans ?_ (le_abs_self _)
    have := (abs_le.1 near).1
    norm_num at this ⊢; linarith only [this, h0])
  rw [sub_self, zpow_zero, mul_one] at hm
  rw [hm] at near
  obtain ⟨k1, k2⟩ := abs_le.1 near
  have m0 : 3 * 2 ^ 51 ≤ m := by
    have : ((3 * 2 ^ 51 - 1 : ℤ) : ℝ) < m := by push_cast; linarith only [k1, h0]
    have : (3 * 2 ^ 51 - 1 : ℤ) < m := by exact_mod_cast this
    omega
  have m1 : m < 3 * 2 ^ 51 + 64 := by
    have : (m : ℝ) < ((3 * 2 ^ 51 + 64 : ℤ) : ℝ) := by push_cast; linarith only [k2, h1]
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 3 * 2 ^ 51 by omega)
  obtain rfl : m = 3 * 2 ^ 51 + (k : ℤ) := by omega
  obtain ⟨-, vk⟩ := of_decodes (shT k (by omega))
  push_cast at vk k1 k2
  have hm : val (x + d64 0x4338000000000000) = 3 * 2 ^ 51 + (k : ℝ) := by rw [hm]; push_cast; norm_num
  have ex := sub_ex (x := x + d64 0x4338000000000000) (y := d64 0x4338000000000000) ft fM (by
    rw [hm, vM, add_sub_cancel_left]; simpa using onGrid_of_int (k : ℤ) 0 (by rw [abs_of_nonneg (by omega)]; omega) (by omega)) (by
    rw [hm, vM, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have : (k : ℝ) ≤ 64 := by exact_mod_cast (by omega : k ≤ 64)
    linarith only [this, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
  refine ⟨k, by omega, ?_, ex.1, by rw [ex.2, hm, vM, add_sub_cancel_left], by rw [abs_le]; constructor <;> linarith only [k1, k2]⟩
  have hv : val (x + d64 0x4338000000000000) = val (d64 (0x4338000000000000 + k)) := by rw [hm]; exact vk.symm
  have e : x + d64 0x4338000000000000 = d64 (0x4338000000000000 + k) := by
    have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel (x + d64 0x4338000000000000))
      (y := ExecFloat.Binary.toModel (d64 (0x4338000000000000 + k))) hv (fun h => by
        have h : val (x + d64 0x4338000000000000) = 0 := h
        rw [hm] at h; have : (0 : ℝ) < 3 * 2 ^ 51 + k := by positivity
        linarith only [h, this])
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (x + d64 0x4338000000000000)]
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (d64 (0x4338000000000000 + k))]
    congr 1
    show (ExecFloat.Binary.toModel (x + d64 0x4338000000000000)).bits.toNat = (ExecFloat.Binary.toModel (d64 (0x4338000000000000 + k))).bits.toNat
    rw [this]
  exact (congrArg ExecFloat.Binary.toNatBits e).trans (toNatBits_ofNatBits64 _ (by omega))

end Mathri.Special.Ellint3.F64
