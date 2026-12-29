/-
A row of `Mathri.Special.F64.LogRow` is its words: the kernel gives the same on two tables that hold them at different places
(`RowSame`, `dirP_same`, `dirF_same`). So the checks of a table hold for the one that a program loads, whose length is a power of two.
-/
module

public import Mathri.Special.F64.LogCell

@[expose] public section

namespace Mathri.Special.F64.LogRow

open Mathri.F64 Mathri.Erf FloatLib.Floats

/-- The row `j` of `T` has the words of the row `j'` of `T'`. -/
def RowSame (T T' : List (BitVec 64)) (j j' : ℕ) : Prop :=
  rowW T (rowS j) (rowS j) = rowW T' (rowS j') (rowS j') ∧ rwAt T (rowS j) 12 = rwAt T' (rowS j') 12

theorem RowSame.symm {T T' : List (BitVec 64)} {j j' : ℕ} (h : RowSame T T' j j') : RowSame T' T j' j := ⟨h.1.symm, h.2.symm⟩

theorem RowSame.trans {T T' T'' : List (BitVec 64)} {j j' j'' : ℕ} (h : RowSame T T' j j') (h' : RowSame T' T'' j' j'') :
    RowSame T T'' j j'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

private theorem at_row {T : List (BitVec 64)} {j n : ℕ} (hn : n < 16) (h : 16 * j + 16 ≤ T.length) (hj : j < 2 ^ 20) :
    rwAt T (rowS j) n = (T.getD (16 * j + n) 0).toNat := by
  unfold rwAt rowS
  have e : ((BitVec.ofNat 32 j <<< 4 + BitVec.ofNat 32 n : BitVec 32)).toNat = 16 * j + n := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e, Nat.mod_eq_of_lt (by omega)]

/-- From the words. -/
theorem rowSame_of {T T' : List (BitVec 64)} {j j' : ℕ} (h : 16 * j + 16 ≤ T.length) (h' : 16 * j' + 16 ≤ T'.length) (hj : j < 2 ^ 20)
    (hj' : j' < 2 ^ 20) (H : ∀ n < 16, T.getD (16 * j + n) 0 = T'.getD (16 * j' + n) 0) : RowSame T T' j j' := by
  have k : ∀ n < 16, rwAt T (rowS j) n = rwAt T' (rowS j') n := fun n hn => by rw [at_row hn h hj, at_row hn h' hj', H n hn]
  refine ⟨?_, k 12 (by norm_num)⟩
  unfold rowW
  rw [k 0 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 3 (by norm_num), k 4 (by norm_num), k 5 (by norm_num),
    k 6 (by norm_num), k 7 (by norm_num), k 8 (by norm_num), k 9 (by norm_num), k 10 (by norm_num), k 11 (by norm_num)]

/-- The rows of a part `A` of a table, which begins with the row `m`. -/
theorem rowSame_mid {A B C : List (BitVec 64)} {m j : ℕ} (hB : B.length = 16 * m) (h : 16 * j + 16 ≤ A.length) (hj : m + j < 2 ^ 20) :
    RowSame (B ++ (A ++ C)) A (m + j) j := by
  refine rowSame_of (by simp only [List.length_append]; omega) h hj (by omega) fun n hn => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show 16 * (m + j) + n - B.length = 16 * j + n by omega, List.getElem?_append_left (by omega)]

theorem dirP_same {T T' : List (BitVec 64)} {j j' : ℕ} (h : RowSame T T' j j') (b : Bool) (x : Binary64) :
    dirP b T (rowS j) x = dirP b T' (rowS j') x := by
  unfold dirP; rw [h.1, h.2]

theorem dirF_same {T T' : List (BitVec 64)} {j j' : ℕ} (h : RowSame T T' j j') (b : Bool) (x : Binary64) :
    dirF b T (rowS j) x = dirF b T' (rowS j') x := by
  unfold dirF; rw [dirP_same h]

end Mathri.Special.F64.LogRow
