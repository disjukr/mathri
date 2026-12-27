/-
The arguments on which a program of the directed modes leaves the work to the program of
round-to-nearest (`Mathri.Complex.Alt.out`): those whose `x`, or `y`, has a magnitude word in a band.
The C tests it on the words, before anything is computed.
-/
module

public import Mathri.F64.Result
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats
open Mathri.F64 (Fin64 val wordAbs)

/-- `lo ≤ |t| < hi` on the words, where `t` is `y` if `onY` and `x` otherwise. -/
structure Guard where
  onY : Bool
  lo : BitVec 64
  hi : BitVec 64

def Guard.holds (g : Guard) (x y : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (if g.onY then y else x)) &&&
    0x7fffffffffffffff#64) - g.lo).toNat < (g.hi - g.lo).toNat

instance (g : Guard) (x y : Binary64) : Decidable (g.holds x y) := by
  unfold Guard.holds; infer_instance

/-- `709 < |t| ≤ 1500`: `e^|t|` overflows there, but a small factor may bring a part back. -/
def Guard.expBand (onY : Bool) : Guard := ⟨onY, 0x4086280000000001, 0x4097700000000001⟩

/-- `2^1022 ≤ |t| < ∞`: there `2t` may overflow. -/
def Guard.huge (onY : Bool) : Guard := ⟨onY, 0x7fd0000000000000, 0x7ff0000000000000⟩

theorem Guard.huge_out_y {x y : Binary64} (hy : Fin64 y) (h : ¬ (Guard.huge true).holds x y) :
    |val y| < 2 ^ (1022 : ℤ) := by
  unfold Guard.holds Guard.huge at h
  dsimp only at h
  simp only [↓reduceIte] at h
  rw [BitVec.toNat_sub, F64.word64_abs_toNat] at h
  have hf := (F64.fin_iff_word64 y).1 hy
  have hlt : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7fd0000000000000 := by
    have e1 : (0x7fd0000000000000 : BitVec 64).toNat = 0x7fd0000000000000 := rfl
    have e2 : (0x7ff0000000000000 - 0x7fd0000000000000 : BitVec 64).toNat =
      0x0020000000000000 := rfl
    rw [e1, e2] at h
    have : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    have d : ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 =
        ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2 ^ 11 := by
      rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2 ^ 11 by norm_num, Nat.mod_mul_right_div_self]
    omega
  have w : wordAbs 0x7fd0000000000000 = 2 ^ (1022 : ℤ) := by
    rw [show (1022 : ℤ) = (1022 : ℕ) by norm_num, zpow_natCast]
    unfold wordAbs
    norm_num
    rw [show (4503599627370496 : ℝ) = 2 ^ 52 by norm_num, ← pow_add]
  exact w ▸ (F64.word_cmp hy (c := 0x7fd0000000000000) (by norm_num)).1 hlt

private theorem holds_iff (onY : Bool) (x y : Binary64) : (Guard.expBand onY).holds x y ↔
    0x4086280000000001 ≤ ExecFloat.Binary.toNatBits (if onY then y else x) % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits (if onY then y else x) % 2 ^ 63 < 0x4097700000000001 := by
  unfold Guard.holds Guard.expBand
  dsimp only
  generalize (if onY = true then y else x) = t
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  have h : ExecFloat.Binary.toNatBits t % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  generalize ExecFloat.Binary.toNatBits t % 2 ^ 63 = n at h ⊢
  have e1 : (4649447645771726849 : BitVec 64).toNat = 4649447645771726849 := rfl
  have e2 : (4654311885213007873 : BitVec 64).toNat = 4654311885213007873 := rfl
  simp only [BitVec.toNat_sub]
  rw [e1, e2]
  omega

/-- The band holds only finite arguments, and none of magnitude `v` with `v ≤ 709` or `1500 < v`. -/
theorem Guard.expBand_out_x {t y : Binary64} (ht : Fin64 t) (h : ¬ (Guard.expBand false).holds t y)
    (h709 : 709 < |val t|) : 1500 < |val t| := by
  rw [holds_iff] at h
  change ¬ (_ ∧ ExecFloat.Binary.toNatBits t % 2 ^ 63 < _) at h
  have w1 : wordAbs 0x4086280000000000 = 709 := by unfold wordAbs; norm_num
  have w2 : 1500 < wordAbs 0x4097700000000001 := by unfold wordAbs; norm_num
  have h1 : 0x4086280000000001 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    by_contra c
    obtain ⟨a, b, -⟩ := F64.word_cmp ht (c := 0x4086280000000000) (by norm_num)
    have : |val t| ≤ 709 := by
      rcases (show ExecFloat.Binary.toNatBits t % 2 ^ 63 ≤ 0x4086280000000000 by omega).lt_or_eq
        with d | d
      · exact w1 ▸ (a d).le
      · exact w1 ▸ (b d).le
    linarith only [this, h709]
  have h2 := F64.word_ge ht (c := 0x4097700000000001) (by norm_num) (fun c => h ⟨h1, c⟩)
  exact w2.trans_le h2

theorem Guard.expBand_fin_x {x y : Binary64} (h : (Guard.expBand false).holds x y) : Fin64 x := by
  rw [holds_iff] at h
  change _ ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < _ at h
  rw [show Fin64 x ↔ _ from F64.fin_iff_word64 x]
  omega

theorem Guard.expBand_big_x {x y : Binary64} (h : (Guard.expBand false).holds x y) :
    709 < |val x| := by
  have hf := Guard.expBand_fin_x h
  rw [holds_iff] at h
  change _ ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ _ at h
  have w : 709 < wordAbs 0x4086280000000001 := by unfold wordAbs; norm_num
  exact w.trans_le (F64.word_ge hf (c := 0x4086280000000001) (by norm_num) (not_lt.2 h.1))

/-- The band of `y` holds the same words as that of `x`, and takes no account of the sign. -/
theorem Guard.expBand_neg (x y : Binary64) :
    (Guard.expBand false).holds (-y) x ↔ (Guard.expBand true).holds x y := by
  have n : ExecFloat.Binary.toNatBits (-y) = ExecFloat.Binary.toNatBits y ^^^ 2 ^ 63 := by
    rw [← F64.sp64_xor_neg y, F64.toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_xor,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F64.toNatBits_lt64 y)]
    rfl
  have e : ExecFloat.Binary.toNatBits (-y) % 2 ^ 63 = ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    rw [n, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  rw [holds_iff, holds_iff]
  change _ ∧ _ ↔ _ ∧ _
  simp only [Bool.false_eq_true, ↓reduceIte, e]

end Mathri.Complex
