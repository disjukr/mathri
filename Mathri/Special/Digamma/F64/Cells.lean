/-
The table's rows at work: the row of `y`, `1 ≤ y < 16`, by the top bits of its word (`rowR`), its words (`dW`) and the
kernel on them (`dK`), against `ψ` (`cell_spec`). `RowsOK` is what the checks of the rows amount to.
-/
module

public import Mathri.Special.Digamma.F64.Row
public import Mathri.Erf.F64.Row.Fn
public import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf FloatLib.Floats

/-- The start of the row of `y`. -/
def rowR (y : Binary64) : BitVec 32 := ((bits64 y >>> 48).setWidth 32 - 0x3ff0#32) <<< 4

/-- The words of the kernel in the row `j`. -/
def rowWs (T : List (BitVec 64)) (j : ℕ) : List ℕ := rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)

/-- The word `n` of the row of `y`, as a double. -/
def dW (T : List (BitVec 64)) (y : Binary64) (n : ℕ) : Binary64 := SL.word (rwAt T (rowR y) n)

/-- The kernel on the row of `y`. -/
def dK (b : Bool) (T : List (BitVec 64)) (y z : Binary64) : Binary64 × Binary64 :=
  rowKerF b (rowW T (rowR y) (rowR y)) z z

/-- The checks of all rows. -/
def RowsOK (T : List (BitVec 64)) : Prop := ∀ j < 64, ∃ C : RowCert, rowOK (rowWs T j) C = true ∧
  rngOK j (rwAt T (BitVec.ofNat 32 j <<< 4) 12) (rwAt T (BitVec.ofNat 32 j <<< 4) 13) C = true ∧
  (j ≠ 7 → 2 ^ 54 * C.E ≤ C.lo)

theorem wordAbs_dq {w : ℕ} (hf : isFinW w = true) (h0 : 2 ^ 52 ≤ w) (h1 : w < 2 ^ 63) : wordAbs w = dq w := by
  obtain ⟨f, v⟩ := of_decodes (decodes_dq hf)
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
    toNatBits_ofNatBits_lt _ (by omega)
  have h := val_word f (by rw [hw]; omega)
  rw [hw, v, ite_eq_left h1, one_mul, Nat.mod_eq_of_lt h1] at h
  exact h.symm

private theorem ends_fin : ∀ j < 65, isFinW ((0x3ff0 + j) * 2 ^ 48) = true := by decide +kernel

private theorem arith {n j : ℕ} (h : n / 2 ^ 48 = 0x3ff0 + j) :
    (0x3ff0 + j) * 2 ^ 48 ≤ n ∧ n ≤ (0x3ff0 + (j + 1)) * 2 ^ 48 := by
  constructor <;> omega

/-- The row of `y` by its word. -/
theorem row_of {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ val y) (h2 : val y < 16) : ∃ j < 64,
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
  have hi : ExecFloat.Binary.toNatBits y < 0x4030 * 2 ^ 48 := by
    by_contra h
    have := sp64_le (by norm_num) (not_lt.1 h)
    rw [← hv, show wordAbs (0x4030 * 2 ^ 48) = 16 by unfold wordAbs; norm_num] at this
    linarith only [this, h2]
  obtain ⟨j, hj⟩ : ∃ j, ExecFloat.Binary.toNatBits y / 2 ^ 48 = 0x3ff0 + j := ⟨ExecFloat.Binary.toNatBits y / 2 ^ 48 - 0x3ff0, by omega⟩
  have hj64 : j < 64 := by omega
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

/-- **The cell of `y`**: with its center `c`, `ψ(c + z)` for `c + z` near `y`. -/
theorem cell_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ val y)
    (h2 : val y < 16) : ∃ c : ℝ, Fin64 (dW T y 12) ∧ val (dW T y 12) = c ∧ Fin64 (dW T y 13) ∧ val (dW T y 13) = c - 1 ∧
      |val y - c| ≤ c / 20 ∧ 1 ≤ c ∧ c ≤ 17 ∧
      ∀ z : Binary64, Fin64 z → (∃ k : ℤ, val z * 2 ^ 112 = k) → |c + val z - val y| ≤ 1 / 2 ^ 41 →
        Fin64 (dK b T y z).1 ∧ Fin64 (dK b T y z).2 ∧
          |val (dK b T y z).1 + val (dK b T y z).2 - psi (c + val z)| ≤ 1 / 2 ^ 56 ∧
          |val (dK b T y z).2| ≤ 1 / 2 ^ 9 ∧
          (ExecFloat.Binary.toNatBits y / 2 ^ 48 ≠ 0x3ff7 →
            |val (dK b T y z).1 + val (dK b T y z).2 - psi (c + val z)| ≤ 1 / 2 ^ 54 * |psi (c + val z)|) := by
  obtain ⟨j, hj, er, l1, l2, hb⟩ := row_of fy h1 h2
  obtain ⟨C, hr, hg, hE⟩ := hT j hj
  simp only [rngOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, f12⟩, f13⟩, v12⟩, v13⟩, u1⟩, u2⟩ := hg
  obtain ⟨g12, w12⟩ := of_decodes (decodes_dq f12)
  obtain ⟨g13, w13⟩ := of_decodes (decodes_dq f13)
  have hp : polyOK (rowWs T j) C = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.1.1.1.1
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨-, b1⟩, b2⟩, -, -⟩ := hp
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have ht : (0 : ℝ) < 2 ^ C.t := by positivity
  have a1' : 20 * ((C.b : ℝ) * 2 ^ C.t) ≤ C.a * 2 ^ C.s := by exact_mod_cast a1
  have a2' : (2 : ℝ) ^ C.t ≤ C.a := by exact_mod_cast a2
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  rw [v12] at w12; rw [v13] at w13
  push_cast at u1' u2' w12 w13
  norm_num only at u1' u2' l1 l2
  have hbc : (C.b : ℝ) / 2 ^ C.s ≤ (C.a : ℝ) / 2 ^ C.t / 20 := by
    rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [a1']
  have q1 : -((C.b : ℝ) / 2 ^ C.s) ≤ ((C.u : ℝ) - C.v) / 2 ^ C.s := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [b2']) hs.le
  have q2 : ((C.u : ℝ) + C.v) / 2 ^ C.s ≤ (C.b : ℝ) / 2 ^ C.s := div_le_div_of_nonneg_right b1' hs.le
  set c := (C.a : ℝ) / 2 ^ C.t with hc
  have hyc : |val y - c| ≤ c / 20 := by
    rw [abs_le]; constructor <;> linarith only [u1', u2', q1, q2, l1, l2, hbc]
  have hyc' := abs_le.1 hyc
  refine ⟨c, ?_, ?_, ?_, ?_, hyc, ?_, by linarith only [hyc'.1, h2], fun z fz hz hn => ?_⟩
  · unfold dW; rw [er]; exact g12
  · unfold dW; rw [er]; exact w12
  · unfold dW; rw [er]; exact g13
  · unfold dW; rw [er]; exact w13
  · rw [hc, le_div_iff₀ ht]; linarith only [a2']
  · obtain ⟨n1, n2⟩ := abs_le.1 hn
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := rowOK_spec b hr fz hz (by linarith only [n1, u1', l1])
      (by linarith only [n2, u2', l2])
    unfold dK; rw [er]
    refine ⟨k1, k2, k3.trans k5, k4, fun h7 => k3.trans ?_⟩
    have hE' : (2 : ℝ) ^ 54 * C.E ≤ C.lo := by exact_mod_cast hE (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k6 (by norm_num))
    linarith only [hE']

end Mathri.Special.Digamma.F64
