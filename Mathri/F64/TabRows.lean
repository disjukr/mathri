/-
A check of every row of a table, `k` words a row, that walks the list once (`rowsAll`,
`rowsAll_iff`; `rowsAll2` for two tables). `T.getD i d` walks the list from its head at every reading, which costs the kernel
far more than what is then checked of the word: 10 s and 3.5 GB for 768 words of a table of 1024.
-/
module

public import Mathlib.Data.List.GetD

@[expose] public section

namespace Mathri.F64

/-- `f i L` for the `n` rows from the `i`-th on, `L` the table from that row on. -/
def rowsAll {α : Type} (k : ℕ) (f : ℕ → List α → Bool) : ℕ → ℕ → List α → Bool
  | 0, _, _ => true
  | n + 1, i, L => f i L && rowsAll k f n (Nat.succ i) (L.drop k)

private theorem rowsAll_iff' {α : Type} (k : ℕ) (f : ℕ → List α → Bool) (T : List α) : ∀ n i : ℕ,
    rowsAll k f n i (T.drop (k * i)) = true ↔ ∀ j < n, f (i + j) (T.drop (k * (i + j))) = true
  | 0, i => by simp [rowsAll]
  | n + 1, i => by
    have ih := rowsAll_iff' k f T n (i + 1)
    rw [rowsAll, List.drop_drop, Bool.and_eq_true, show k * i + k = k * (i + 1) from rfl, Nat.succ_eq_add_one, ih]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · exact h0
      · have := h j (by omega)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · intro h
      refine ⟨h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this

/-- **What the check gives**: the word `j` of the row `i` is the word `k·i + j` of the table (`getD_drop'`). -/
theorem rowsAll_iff {α : Type} {k n : ℕ} {f : ℕ → List α → Bool} {T : List α} :
    rowsAll k f n 0 T = true ↔ ∀ i < n, f i (T.drop (k * i)) = true := by
  simpa using rowsAll_iff' k f T n 0

/-- `rowsAll` of two tables, `k` and `l` words a row. -/
def rowsAll2 {α : Type} (k l : ℕ) (f : ℕ → List α → List α → Bool) : ℕ → ℕ → List α → List α → Bool
  | 0, _, _, _ => true
  | n + 1, i, L, M => f i L M && rowsAll2 k l f n (Nat.succ i) (L.drop k) (M.drop l)

private theorem rowsAll2_iff' {α : Type} (k l : ℕ) (f : ℕ → List α → List α → Bool) (T U : List α) : ∀ n i : ℕ,
    rowsAll2 k l f n i (T.drop (k * i)) (U.drop (l * i)) = true ↔
      ∀ j < n, f (i + j) (T.drop (k * (i + j))) (U.drop (l * (i + j))) = true
  | 0, i => by simp [rowsAll2]
  | n + 1, i => by
    have ih := rowsAll2_iff' k l f T U n (i + 1)
    rw [rowsAll2, List.drop_drop, List.drop_drop, Bool.and_eq_true, show k * i + k = k * (i + 1) from rfl,
      show l * i + l = l * (i + 1) from rfl, Nat.succ_eq_add_one, ih]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · exact h0
      · have := h j (by omega)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · intro h
      refine ⟨h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this

theorem rowsAll2_iff {α : Type} {k l n : ℕ} {f : ℕ → List α → List α → Bool} {T U : List α} :
    rowsAll2 k l f n 0 T U = true ↔ ∀ i < n, f i (T.drop (k * i)) (U.drop (l * i)) = true := by
  simpa using rowsAll2_iff' k l f T U n 0

theorem getD_drop' {α : Type} (T : List α) (a j : ℕ) (d : α) : (T.drop a).getD j d = T.getD (a + j) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

end Mathri.F64
