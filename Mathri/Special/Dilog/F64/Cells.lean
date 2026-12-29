/-
The rows of the binary64 `dilog` (docs/dilog.md), one for each interval of `|1 - x|`: the row of `y = RN(1 - x)` by its
word (`row_of`), and `Li₂(x)` by it (`cell_spec`), given the checks of the rows (`RowsOK`, `ZeroOK`).
-/
module

public import Mathri.Special.Dilog.F64.Tay
public import Mathri.Erf.F64.Row.Fn
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Erf Mathri.Special.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The interval of `|y|`, 16 to a binade from `1/8` on: below 112 in `[1/8, 16)`. -/
def rowI (y : Binary64) : BitVec 32 := (((bits64 y >>> 48).setWidth 32) &&& 0x7fff#32) - 0x3fc0#32

/-- The start of the row of `y`: 112 rows of 13 words for `y > 0`, then those for `y < 0`. -/
def rowR (y : Binary64) : BitVec 32 := (rowI y + (bits64 y >>> 63).setWidth 32 * 112#32) * 13#32

/-- The words of the kernel in the row `j`. -/
def rowWs (T : List (BitVec 64)) (j : ℕ) : List ℕ := rowW T (BitVec.ofNat 32 j * 13#32) (BitVec.ofNat 32 j * 13#32)

/-- The center in the row `j`. -/
def rowC (T : List (BitVec 64)) (j : ℕ) : ℕ := rwAt T (BitVec.ofNat 32 j * 13#32) 12

/-- The least `|y|` of the interval `i`. -/
def yE (i : ℕ) : ℚ := dq ((0x3fc0 + i) * 2 ^ 48)

/-- The ends of the `x` of the row `j`. -/
def cLo (j : ℕ) : ℚ := if j < 112 then 1 - yE (j + 1) else 1 + yE (j - 112)
def cHi (j : ℕ) : ℚ := if j < 112 then 1 - yE j else 1 + yE (j - 112 + 1)

/-- `x - c` is exact. -/
def sterOK (D : TayC) (C : TayRow.RowC) : Bool := decide (2 * (C.b / 2 ^ C.s : ℚ) ≤ |D.c|) && decide (|D.c| ≤ 17)

/-- The check of a regular row. -/
def rowChk (T : List (BitVec 64)) (j : ℕ) (D : TayC) (C : TayRow.RowC) : Bool :=
  TayRow.cellOK (rowWs T j) (rowC T j) D.c (cLo j) (cHi j) C && sterOK D C

/-- The check of the row of the zero, but for the rounding errors (`Mathri.Special.F64.TayRow.zeroOK`). -/
def zeroChk (T : List (BitVec 64)) (D : TayC) (C : TayRow.RowC) (m : ℕ) : Bool :=
  TayRow.polyOK (rowWs T 215) C && TayRow.slopeOK (rowWs T 215) C m && TayRow.rngOK (rowC T 215) D.c (cLo 215) (cHi 215) C &&
    sterOK D C

/-- The checks of the regular rows. The rows 46, 47, 48 serve `|x| < 1/16` and are not used, 215 has the zero. -/
def RowsOK (T : List (BitVec 64)) : Prop := ∀ j < 224, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 215 →
  ∃ D C, tayOK D C = true ∧ rowChk T j D C = true

/-- The kernel on the row of `y`. -/
def dK (b : Bool) (T : List (BitVec 64)) (y z : Binary64) : Binary64 × Binary64 :=
  rowKerF b (rowW T (rowR y) (rowR y)) z z

/-- `Li₂(x)` by the row of `y`. -/
def rowF (b : Bool) (T : List (BitVec 64)) (x y : Binary64) : Binary64 × Binary64 :=
  dK b T y (x - SL.word (rwAt T (rowR y) 12))

/-! ## The row of `y` -/

theorem wordAbs_dq {w : ℕ} (hf : isFinW w = true) (h0 : 2 ^ 52 ≤ w) (h1 : w < 2 ^ 63) : wordAbs w = dq w := by
  obtain ⟨f, v⟩ := of_decodes (decodes_dq hf)
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
    toNatBits_ofNatBits_lt _ (by omega)
  have h := val_word f (by rw [hw]; omega)
  rw [hw, v, ite_eq_left h1, one_mul, Nat.mod_eq_of_lt h1] at h
  exact h.symm

private theorem ends_fin : ∀ i < 113, isFinW ((0x3fc0 + i) * 2 ^ 48) = true := by decide +kernel

private theorem yE_eq {i : ℕ} (hi : i < 113) : (yE i : ℝ) = wordAbs ((0x3fc0 + i) * 2 ^ 48) :=
  (wordAbs_dq (ends_fin i hi) (by omega) (by omega)).symm

private theorem arith {n i : ℕ} (h : n / 2 ^ 48 = 0x3fc0 + i) :
    2 ^ 52 ≤ (0x3fc0 + i) * 2 ^ 48 ∧ (0x3fc0 + i) * 2 ^ 48 ≤ n ∧ n ≤ (0x3fc0 + (i + 1)) * 2 ^ 48 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The word of `|y|` and its interval. -/
theorem absRow {y : Binary64} (fy : Fin64 y) (h1 : 1 / 8 ≤ |val y|) (h2 : |val y| < 16) : ∃ i < 112,
    ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 48 = 0x3fc0 + i ∧ (yE i : ℝ) ≤ |val y| ∧ |val y| ≤ yE (i + 1) := by
  have h64 := toNatBits_lt64 y
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := word_normal (le_trans (by norm_num) h1)
  have hv : |val y| = wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
    rw [val_word fy hn, abs_mul, abs_of_nonneg (by unfold wordAbs; positivity : 0 ≤ wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63))]
    split_ifs <;> simp
  have hm : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  set n := ExecFloat.Binary.toNatBits y % 2 ^ 63
  have lo : 0x3fc0 * 2 ^ 48 ≤ n := by
    by_contra h
    have := wordAbs_lt (by omega) (not_le.1 h)
    rw [← hv, show wordAbs (0x3fc0 * 2 ^ 48) = 1 / 8 by unfold wordAbs; norm_num] at this
    linarith only [this, h1]
  have hi : n < 0x4030 * 2 ^ 48 := by
    by_contra h
    have := sp64_le (by norm_num) (not_lt.1 h)
    rw [← hv, show wordAbs (0x4030 * 2 ^ 48) = 16 by unfold wordAbs; norm_num] at this
    linarith only [this, h2]
  obtain ⟨i, hi'⟩ : ∃ i, n / 2 ^ 48 = 0x3fc0 + i := ⟨n / 2 ^ 48 - 0x3fc0, by omega⟩
  have hi112 : i < 112 := by omega
  refine ⟨i, hi112, hi', ?_, ?_⟩
  · rw [yE_eq (by omega), hv]; exact sp64_le (arith hi').1 (arith hi').2.1
  · rw [yE_eq (by omega), hv]; exact sp64_le (hn) (arith hi').2.2

/-- `rowI` in terms of the word. -/
theorem rowI_eq {y : Binary64} {i : ℕ} (h : ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 48 = 0x3fc0 + i) :
    rowI y = BitVec.ofNat 32 i := by
  have h64 := toNatBits_lt64 y
  unfold rowI
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 0x7fff % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The row of `y`. -/
theorem row_of {y : Binary64} (fy : Fin64 y) (h1 : 1 / 8 ≤ |val y|) (h2 : |val y| < 16) : ∃ j < 224,
    rowR y = BitVec.ofNat 32 j * 13#32 ∧ (cLo j : ℝ) ≤ 1 - val y ∧ 1 - val y ≤ cHi j := by
  have h64 := toNatBits_lt64 y
  obtain ⟨i, hi, hw, l1, l2⟩ := absRow fy h1 h2
  have e := rowI_eq hw
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · have h0 : 0 ≤ val y := by
      by_contra h
      have := (val_word_sign y fy).1 hs; linarith only [this, h]
    rw [abs_of_nonneg h0] at l1 l2
    refine ⟨i, by omega, ?_, ?_, ?_⟩
    · unfold rowR; rw [e]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [cLo, ite_eq_left hi]; push_cast; linarith only [l2]
    · rw [cHi, ite_eq_left hi]; push_cast; linarith only [l1]
  · have h0 : val y ≤ 0 := (val_word_sign y fy).2.1 (not_lt.1 hs)
    rw [abs_of_nonpos h0] at l1 l2
    refine ⟨i + 112, by omega, ?_, ?_, ?_⟩
    · unfold rowR; rw [e]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [cLo, ite_eq_right (by omega), Nat.add_sub_cancel]; push_cast; linarith only [l1]
    · rw [cHi, ite_eq_right (by omega), Nat.add_sub_cancel]; push_cast; linarith only [l2]

/-- The rows next to `x = 0` are not used. -/
private theorem skip_ends : cLo 46 = 1 / 32 ∧ cHi 46 = 1 / 16 ∧ cLo 47 = 0 ∧ cHi 47 = 1 / 32 ∧ cLo 48 = 0 - 1 / 16 ∧ cHi 48 = 0 := by
  decide +kernel

theorem not_skip {j : ℕ} {t x : ℝ} (h1 : (cLo j : ℝ) ≤ t) (h2 : t ≤ cHi j) (ht : |t - x| ≤ 1 / 2 ^ 41)
    (hx : 1 / 16 + 1 / 2 ^ 30 ≤ |x|) : j ≠ 46 ∧ j ≠ 47 ∧ j ≠ 48 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := skip_ends
  have t1 := abs_sub_abs_le_abs_sub x t
  rw [abs_sub_comm] at t1
  have key : ¬ |t| ≤ 1 / 16 := fun h => by norm_num at t1 ht hx h; linarith only [t1, ht, hx, h]
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> refine key (abs_le.2 ?_)
  · rw [a1] at h1; rw [a2] at h2; push_cast at h1 h2; constructor <;> linarith only [h1, h2]
  · rw [a3] at h1; rw [a4] at h2; push_cast at h1 h2; constructor <;> linarith only [h1, h2]
  · rw [a5] at h1; rw [a6] at h2; push_cast at h1 h2; constructor <;> linarith only [h1, h2]

/-! ## `Li₂(x)` -/

/-- `x - c`, exact. -/
theorem diff_ok {x c : Binary64} {D : TayC} {C : TayRow.RowC} (fx : Fin64 x) (fc : Fin64 c) (hc : val c = D.c)
    (h : sterOK D C = true) (hz : |val x - D.c| ≤ (C.b : ℝ) / 2 ^ C.s) (hx : 1 / 16 ≤ |val x|) :
    Fin64 (x - c) ∧ val (x - c) = val x - D.c ∧ ∃ k : ℤ, val (x - c) * 2 ^ 112 = k := by
  simp only [sterOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := (Rat.cast_le (K := ℝ)).2 h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at h1 h2
  have hz2 : 2 * |val x - D.c| ≤ |(D.c : ℝ)| := by linarith only [hz, h1]
  have t1 := abs_sub_abs_le_abs_sub (val x) (D.c : ℝ)
  have t2 := abs_sub_abs_le_abs_sub (D.c : ℝ) (val x)
  rw [abs_sub_comm (D.c : ℝ)] at t2
  have c0 := abs_nonneg (D.c : ℝ)
  have hs : Fin64 (x - c) ∧ val (x - c) = val x - val c := by
    obtain ⟨f, v⟩ := sub_ok fx fc (by rw [hc]; norm_num; linarith only [hz2, h2])
    refine ⟨f, ?_⟩
    rw [v]
    refine Model.roundAt_sub_eq_of_sterbenz_of_same_sign fmt ((onGrid_iff _).2 (onGrid_val fx)) ((onGrid_iff _).2 (onGrid_val fc)) ?_
      (by rw [hc]; linarith only [t1, hz2, c0]) (by rw [hc]; linarith only [t2, hz2])
    rw [hc]
    rcases le_total 0 (D.c : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at hz2
      exact mul_nonneg (by linarith only [(abs_le.1 (show |val x - D.c| ≤ D.c / 2 by linarith only [hz2])).1, h0]) h0
    · rw [abs_of_nonpos h0] at hz2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [(abs_le.1 (show |val x - D.c| ≤ -D.c / 2 by linarith only [hz2])).2, h0]) h0
  refine ⟨hs.1, by rw [hs.2, hc], ?_⟩
  have m1 : IsMul (-112) (val x) := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-4) (by norm_num at hx ⊢; exact hx)
    exact IsMul.mono ⟨n, hn⟩ (by norm_num)
  have m2 : IsMul (-112) (val c) := by
    have : 1 / 32 ≤ |val c| := by
      rw [hc]
      linarith only [t1, hz2, hx, c0]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fc) (-5) (by norm_num at this ⊢; exact this)
    exact IsMul.mono ⟨n, hn⟩ (by norm_num)
  obtain ⟨k, hk⟩ := m1.sub m2
  refine ⟨k, ?_⟩
  rw [hs.2, hk, mul_assoc]; norm_num

/-- **A regular row.** -/
theorem cell_spec (b : Bool) {T : List (BitVec 64)} {j : ℕ} {D : TayC} {C : TayRow.RowC} (ht : tayOK D C = true)
    (h : rowChk T j D C = true) {x y : Binary64} (fx : Fin64 x) (hx : 1 / 16 ≤ |val x|)
    (er : rowR y = BitVec.ofNat 32 j * 13#32) (l1 : (cLo j : ℝ) - 1 / 2 ^ 40 ≤ val x) (l2 : val x ≤ cHi j + 1 / 2 ^ 40) :
    Fin64 (rowF b T x y).1 ∧ Fin64 (rowF b T x y).2 ∧
      |val (rowF b T x y).1 + val (rowF b T x y).2 - dilog (val x)| ≤ 1 / 2 ^ 54 * |dilog (val x)| := by
  simp only [rowChk, Bool.and_eq_true] at h
  obtain ⟨hc, hs⟩ := h
  have hT := tayOK_spec ht
  have hg : TayRow.rngOK (rowC T j) D.c (cLo j) (cHi j) C = true := by
    simp only [TayRow.cellOK, Bool.and_eq_true] at hc; exact hc.1.2
  have hb := ht
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, b1⟩, b2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  obtain ⟨fc, vc, H⟩ := TayRow.rngOK_spec hg
  obtain ⟨z1, z2⟩ := H _ l1 l2
  have hp : (0 : ℝ) < 2 ^ C.s := by positivity
  have hz : |val x - D.c| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hp.le).trans z1, z2.trans (div_le_div_of_nonneg_right b1' hp.le)⟩
  obtain ⟨fz, vz, g⟩ := diff_ok fx fc vc hs hz hx
  have e : (D.c : ℝ) + val (x - SL.word (rowC T j)) = val x := by rw [vz]; ring
  have R := TayRow.cellOK_spec b hT hc fz g (by rw [e]; exact l1) (by rw [e]; exact l2)
  rw [e] at R
  have e2 : rowF b T x y = rowKerF b (rowWs T j) (x - SL.word (rowC T j)) (x - SL.word (rowC T j)) := by
    unfold rowF dK rowWs rowC; rw [er]
  rw [e2]; exact R

end Mathri.Special.Dilog.F64
