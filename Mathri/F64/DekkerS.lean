/-
The halves of Dekker's split (`Mathri.F64.dkH`) of a value of either sign, as integers
(`dkH_halves`), for the products of the two halves; and of a zero (`dkH_of_zero`).
-/
module

public import Mathri.F64.Dekker
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The word of a value `2^-484 ≤ |a| ≤ 2^500` and of its high half, with signs. -/
theorem dkH_halves {a : Binary64} (fa : Fin64 a) (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|)
    (ha1 : |val a| ≤ 2 ^ (500 : ℤ)) :
    ∃ M K E : ℤ, val a = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH a) ∧
      val (dkH a) = (K : ℝ) * 2 ^ (E + 27) ∧ 2 ^ 52 ≤ |M| ∧ |M| < 2 ^ 53 ∧
      |M - 2 ^ 27 * K| ≤ 2 ^ 26 ∧ |K| ≤ 2 ^ 26 ∧ -536 ≤ E ∧ E ≤ 448 := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := a) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-484 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, ha0, h2]
  have hv := val_word fa h52
  rw [← hwdef] at hv
  set m := w % 2 ^ 63 with hm
  have habs : |val a| = wordAbs m := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  obtain ⟨b1, b2⟩ := wordAbs_bounds m
  rw [← habs] at b1 b2
  have hf1 : 539 ≤ m / 2 ^ 52 := by
    have := ha0.trans_lt b2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hf2 : m / 2 ^ 52 ≤ 1523 := by
    have := b1.trans ha1
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  set s : ℕ := if w < 2 ^ 63 then 0 else 2 ^ 63 with hs
  have hws : w = s + m := by rw [hs, hm]; split_ifs <;> omega
  have hW : (dkW a).toNat = s + m' := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl,
      ← hwdef, hws, hm', hs]
    split_ifs <;> omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = s + m' := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
      (by rw [show fmt.bitWidth = 64 by decide, hs]; split_ifs <;> omega)
  have fh : Fin64 (dkH a) := by
    unfold Fin64; rw [fin_iff_word64, ht, hs]; split_ifs <;> omega
  have vh := val_word fh (by rw [ht, hs]; split_ifs <;> omega)
  rw [ht, show (s + m') % 2 ^ 63 = m' by rw [hs]; split_ifs <;> omega] at vh
  have hsgn : (s + m' < 2 ^ 63) ↔ (w < 2 ^ 63) := by rw [hs]; split_ifs <;> omega
  set σ : ℤ := if w < 2 ^ 63 then 1 else -1 with hσ
  have hσ' : ((if w < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by rw [hσ]; split_ifs <;> simp
  have hσ'' : ((if s + m' < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by
    rw [← hσ']; exact if_congr hsgn rfl rfl
  rw [hσ'] at hv
  rw [hσ''] at vh
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set M0 : ℕ := 2 ^ 52 + m % 2 ^ 52 with hM0
  set K0 : ℕ := (M0 + 2 ^ 26) / 2 ^ 27 with hK0
  refine ⟨σ * M0, σ * K0, ((m / 2 ^ 52 : ℕ) : ℤ) - 1075, ?_, fh, ?_, ?_, ?_, ?_, ?_, by omega,
    by omega⟩
  · rw [hv]; unfold wordAbs; rw [Int.cast_mul, Int.cast_natCast]; ring
  · rw [vh]
    unfold wordAbs
    rcases (show (m' / 2 ^ 52 = m / 2 ^ 52 ∧ 2 ^ 52 + m' % 2 ^ 52 = K0 * 2 ^ 27) ∨
        (m' / 2 ^ 52 = m / 2 ^ 52 + 1 ∧ m' % 2 ^ 52 = 0 ∧ K0 = 2 ^ 26) by omega)
      with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, z1]; push_cast; simp only [zpow_ofNat]; ring
    · rw [e1, e2, e3, show (((m / 2 ^ 52 + 1 : ℕ)) : ℤ) - 1075 = ((m / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by
        push_cast; ring, z1, z1]
      push_cast; simp only [zpow_one]; ring
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [show σ * (M0 : ℤ) - 2 ^ 27 * (σ * K0) = σ * (M0 - 2 ^ 27 * K0) by ring, abs_mul, hσa,
      one_mul, abs_le]
    constructor <;> omega
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega

/-- The high half of a zero is a zero. -/
theorem dkH_of_zero {a : Binary64} (fa : Fin64 a) (ha : val a = 0) : Fin64 (dkH a) ∧ val (dkH a) = 0 := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  have hm : w % 2 ^ 63 = 0 := by
    by_contra h
    exact (val_word_sign a fa).2.2.1 h ha
  have hW : (dkW a).toNat = w := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl,
      ← hwdef]
    omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = w := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
      (by rw [show fmt.bitWidth = 64 by decide]; omega)
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht]; omega
  exact ⟨fh, (val_word_sign _ fh).2.2.2 (by rw [ht]; exact hm)⟩

end Mathri.F64
