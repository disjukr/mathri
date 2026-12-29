/-
The rows of the table of `log Γ` at work: the row of `y`, `1 ≤ y < 32`, by the top bits of its word
(`Mathri.Special.Digamma.F64.rowR`), its words and the kernel on them (`dW`, `dK` there), against `log Γ` (`cell_spec`).
`RowsOK` is what the checks of the rows amount to.
-/
module

public import Mathri.Special.Beta.F64.Row
public import Mathri.Special.Digamma.F64.Cells
import Mathri.F64.Exact
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf FloatLib.Floats
open Mathri.Special.Digamma.F64 (rowR rowWs dW dK wordAbs_dq)

/-- The checks of all rows. -/
def RowsOK (T : List (BitVec 64)) : Prop := ∀ j < 80, ∃ C : RowCert, rowOK (rowWs T j) C = true ∧
  rngOK j (rwAt T (BitVec.ofNat 32 j <<< 4) 12) (rwAt T (BitVec.ofNat 32 j <<< 4) 13) C = true

private theorem ends_fin : ∀ j < 81, isFinW ((0x3ff0 + j) * 2 ^ 48) = true := by decide +kernel

private theorem arith {n j : ℕ} (h : n / 2 ^ 48 = 0x3ff0 + j) :
    (0x3ff0 + j) * 2 ^ 48 ≤ n ∧ n ≤ (0x3ff0 + (j + 1)) * 2 ^ 48 := by
  constructor <;> omega

/-- The row of `y` by its word. -/
theorem row_of {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ val y) (h2 : val y < 32) : ∃ j < 80,
    rowR y = BitVec.ofNat 32 j <<< 4 ∧ (dq ((0x3ff0 + j) * 2 ^ 48) : ℝ) ≤ val y ∧
      val y ≤ dq ((0x3ff0 + (j + 1)) * 2 ^ 48) ∧ ExecFloat.Binary.toNatBits y / 2 ^ 48 = 0x3ff0 + j := by
  have h64 := toNatBits_lt64 y
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign y fy).2.1 (not_lt.1 h); linarith only [this, h1]
  have hm : ExecFloat.Binary.toNatBits y % 2 ^ 63 = ExecFloat.Binary.toNatBits y := Nat.mod_eq_of_lt hs
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 :=
    word_normal (by rw [abs_of_pos (by linarith only [h1])]; exact le_trans (by norm_num) h1)
  have hv := val_word fy hn
  rw [ite_eq_left hs, one_mul, hm] at hv
  have lo : 0x3ff0 * 2 ^ 48 ≤ ExecFloat.Binary.toNatBits y := by
    by_contra h
    have := wordAbs_lt (by omega) (not_le.1 h)
    rw [← hv, show wordAbs (0x3ff0 * 2 ^ 48) = 1 by unfold wordAbs; norm_num] at this
    linarith only [this, h1]
  have hi : ExecFloat.Binary.toNatBits y < 0x4040 * 2 ^ 48 := by
    by_contra h
    have := sp64_le (by norm_num) (not_lt.1 h)
    rw [← hv, show wordAbs (0x4040 * 2 ^ 48) = 32 by unfold wordAbs; norm_num] at this
    linarith only [this, h2]
  obtain ⟨j, hj⟩ : ∃ j, ExecFloat.Binary.toNatBits y / 2 ^ 48 = 0x3ff0 + j := ⟨ExecFloat.Binary.toNatBits y / 2 ^ 48 - 0x3ff0, by omega⟩
  have hj64 : j < 80 := by omega
  refine ⟨j, hj64, ?_, ?_, ?_, hj⟩
  · unfold rowR
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow, hj,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [← wordAbs_dq (ends_fin j (by omega)) (by omega) (by omega), hv]
    exact sp64_le (by omega) (arith hj).1
  · rw [← wordAbs_dq (ends_fin (j + 1) (by omega)) (by omega) (by omega), hv]
    exact sp64_le (by omega) (arith hj).2

/-- The error of the row of `y`. -/
noncomputable def rowE (y : ℝ) : ℝ := if y < 2 then 3 / 2 ^ 61 else if y < 16 then 4 / 5 / 2 ^ 57 else 27 / 25 / 2 ^ 57

private theorem ends_ge : ∀ j < 80, (16 ≤ j → 2 ≤ dq ((0x3ff0 + j) * 2 ^ 48)) ∧ (64 ≤ j → 16 ≤ dq ((0x3ff0 + j) * 2 ^ 48)) := by
  decide +kernel

private theorem capE_le {j : ℕ} (hj : j < 80) {y : ℝ} (h : (dq ((0x3ff0 + j) * 2 ^ 48) : ℝ) ≤ y) :
    ((capE j : ℕ) : ℝ) / 2 ^ 100 ≤ rowE y := by
  obtain ⟨g1, g2⟩ := ends_ge j hj
  unfold capE rowE
  rcases lt_or_ge j 16 with j1 | j1
  · rw [ite_eq_left j1]; push_cast
    split_ifs <;> norm_num
  have y1 : ¬ y < 2 := not_lt.2 (le_trans (by exact_mod_cast g1 j1) h)
  rw [ite_eq_right (not_lt.2 j1), ite_eq_right y1]
  rcases lt_or_ge j 64 with j2 | j2
  · rw [ite_eq_left j2]
    split_ifs <;> norm_num
  have y2 : ¬ y < 16 := not_lt.2 (le_trans (by exact_mod_cast g2 j2) h)
  rw [ite_eq_right (not_lt.2 j2), ite_eq_right y2]; norm_num

/-- **The cell of `y`**: with its center `c`, `log Γ(c + z)` for `c + z` near `y`. -/
theorem cell_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ val y)
    (h2 : val y < 32) : ∃ c : ℝ, Fin64 (dW T y 12) ∧ val (dW T y 12) = c ∧ Fin64 (dW T y 13) ∧ val (dW T y 13) = c - 1 ∧
      |val y - c| ≤ c / 15 ∧ 1 ≤ c ∧ c ≤ 35 ∧ (val y < 2 → |val y - c| ≤ 1 / 31) ∧
      ∀ z : Binary64, Fin64 z → (∃ k : ℤ, val z * 2 ^ 122 = k) → |c + val z - val y| ≤ 1 / 2 ^ 41 →
        Fin64 (dK b T y z).1 ∧ Fin64 (dK b T y z).2 ∧
          |val (dK b T y z).1 + val (dK b T y z).2 - lG (c + val z)| ≤ rowE (val y) ∧
          |val (dK b T y z).2| ≤ 135 / 2 ^ 14 ∧ Fin64 (dW T y 0) ∧ Fin64 (dW T y 2) ∧
          |val (dW T y 0) + 2 * val (dW T y 2) * val z - Mathri.Special.Digamma.psi (c + val z)| ≤ 1 / (64 * c) ∧
          |val (dW T y 0)| ≤ 4 ∧ |val (dW T y 2)| ≤ 4 := by
  obtain ⟨j, hj, er, l1, l2, -⟩ := row_of fy h1 h2
  obtain ⟨C, hr, hg⟩ := hT j hj
  simp only [rngOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcap, hb31⟩, a2, a1⟩, f12⟩, f13⟩, v12⟩, v13⟩, u1⟩, u2⟩ := hg
  obtain ⟨g12, w12⟩ := of_decodes (decodes_dq f12)
  obtain ⟨g13, w13⟩ := of_decodes (decodes_dq f13)
  have hp : polyOK (rowWs T j) C = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.1.1.1
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨-, b1⟩, b2⟩, -, -⟩ := hp
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have ht : (0 : ℝ) < 2 ^ C.t := by positivity
  have a1' : (C.b : ℝ) * 2 ^ C.t * 15 ≤ C.a * 2 ^ C.s := by exact_mod_cast a1
  have a2' : (2 : ℝ) ^ C.t ≤ C.a := by exact_mod_cast a2
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  rw [v12] at w12; rw [v13] at w13
  push_cast at u1' u2' w12 w13
  norm_num only at u1' u2' l1 l2
  have hbc : (C.b : ℝ) / 2 ^ C.s ≤ (C.a : ℝ) / 2 ^ C.t / 15 := by
    rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [a1']
  have q1 : -((C.b : ℝ) / 2 ^ C.s) ≤ ((C.u : ℝ) - C.v) / 2 ^ C.s := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [b2']) hs.le
  have q2 : ((C.u : ℝ) + C.v) / 2 ^ C.s ≤ (C.b : ℝ) / 2 ^ C.s := div_le_div_of_nonneg_right b1' hs.le
  set c := (C.a : ℝ) / 2 ^ C.t with hc
  have hyc : |val y - c| ≤ c / 15 := by
    rw [abs_le]; constructor <;> linarith only [u1', u2', q1, q2, l1, l2, hbc]
  have hyc' := abs_le.1 hyc
  refine ⟨c, ?_, ?_, ?_, ?_, hyc, ?_, by linarith only [hyc'.1, h2], fun y2 => ?_, fun z fz hz hn => ?_⟩
  · unfold dW; rw [er]; exact g12
  · unfold dW; rw [er]; exact w12
  · unfold dW; rw [er]; exact g13
  · unfold dW; rw [er]; exact w13
  · rw [hc, le_div_iff₀ ht]; linarith only [a2']
  · have hj16 : j < 16 := by
      by_contra hj'
      have g : (2 : ℝ) ≤ (dq ((0x3ff0 + j) * 2 ^ 48) : ℝ) := by exact_mod_cast (ends_ge j hj).1 (not_lt.1 hj')
      norm_num only at g
      linarith only [g, l1, y2]
    have hb' : 31 * (C.b : ℝ) ≤ 2 ^ C.s := by exact_mod_cast hb31 hj16
    have hb2 : (C.b : ℝ) / 2 ^ C.s ≤ 1 / 31 := by rw [div_le_div_iff₀ hs (by norm_num)]; linarith only [hb']
    rw [abs_le]; constructor <;> linarith only [u1', u2', q1, q2, l1, l2, hb2]
  · obtain ⟨n1, n2⟩ := abs_le.1 hn
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rowOK_spec b hr fz hz (by linarith only [n1, u1', l1]) (by linarith only [n2, u2', l2])
    have hs : slopeOK (rowWs T j) C = true := by
      simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.2
    simp only [slopeOK, Bool.and_eq_true] at hs
    have g0 : Fin64 (dW T y 0) := by unfold dW; rw [er]; exact (of_decodes (decodes_dq hs.1.1.1.1.1.1)).1
    have g2 : Fin64 (dW T y 2) := by unfold dW; rw [er]; exact (of_decodes (decodes_dq hs.1.1.1.1.1.2)).1
    refine ⟨by unfold dK; rw [er]; exact o1, by unfold dK; rw [er]; exact o2, ?_, by unfold dK; rw [er]; exact o4, g0, g2, ?_, by unfold dW; rw [er]; exact o6, by unfold dW; rw [er]; exact o7⟩
    · unfold dK; rw [er]
      refine o3.trans ?_
      have hE : (C.E : ℝ) ≤ (capE j : ℕ) := by exact_mod_cast hcap
      refine (div_le_div_of_nonneg_right hE (by positivity)).trans (capE_le hj ?_)
      norm_num only
      exact l1
    · unfold dW; rw [er]; exact o5

end Mathri.Special.Beta.F64
