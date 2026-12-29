/-
The checks of the words of the tables (`cwOK`, `lowOK`) for all cells: `tabI`, `tabK`, `tabH`, `tabG`.
-/
module

public import Mathri.Special.BesselV.F32.CellAt
public import Mathri.Special.BesselV.F32.Data

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.RiemannZeta

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

private theorem cwT_drop (sp : List (ℕ × ℕ)) (T : List (BitVec 64)) (o : ℕ) : cwT sp T o = cwT sp (T.drop o) 0 := by
  unfold cwT
  refine List.map_congr_left fun p _ => List.map_congr_left fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, zero_add]

/-- The checks of a cell of `n` words at the head of `C`. -/
private def chOK (sp : List (ℕ × ℕ)) (ku n : ℕ) (C : List (BitVec 64)) (b : ℕ) (low : Bool) : Bool :=
  sp.all (fun p => decide (p.1 + p.2 ≤ n) && decide (p.2 ≤ 2 ^ ku)) && (List.zipWith (wordsOK 120) (cwT sp C 0) (cwN sp C 0)).all id &&
    decide (l1M (cwN sp C 0) ≤ b * 2 ^ 120) && decide (dls (cwN sp C 0) ≤ b * 2 ^ 120) && (!low || lowOK (cwN sp C 0))

private theorem ch_ok {sp : List (ℕ × ℕ)} {ku n b o m : ℕ} {T : List (BitVec 64)} {low : Bool} (hT : T.length = m) (hm : m ≤ 2 ^ 20) (ho : o + n ≤ m)
    (h : chOK sp ku n (T.drop o) b low = true) :
    cwOK sp ku T o b = true ∧ dls (cwN sp T o) ≤ b * 2 ^ 120 ∧ (low = true → lowOK (cwN sp T o) = true) := by
  have e : cwN sp T o = cwN sp (T.drop o) 0 := by rw [cwN, cwN, cwT_drop]
  simp only [chOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [e]
  refine ⟨?_, h4, fun l => h5.resolve_left (by rw [l]; decide)⟩
  simp only [cwOK, Bool.and_eq_true, decide_eq_true_eq]
  rw [e, cwT_drop]
  refine ⟨⟨⟨hT.trans_le hm, ?_⟩, h2⟩, h3⟩
  rw [List.all_eq_true] at h1 ⊢
  intro p hp
  have := h1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨by omega, this.2⟩

private theorem TI_len : Data.TI.length = 1024 := by decide +kernel
private theorem TK_len : Data.TK.length = 2048 := by decide +kernel

private theorem chI : ∀ n < 16, chOK spI 4 64 (Data.TI.drop (64 * n)) 2 (n != 12 && n != 14) = true := by decide +kernel
private theorem chK : ∀ n < 28, chOK spK 3 32 (Data.TK.drop (32 * n)) 2 true = true := by decide +kernel
private theorem chH : ∀ k < 8, chOK spH 4 80 (Data.TK.drop (896 + 144 * k)) 256 false = true := by decide +kernel
private theorem chG : ∀ k < 8, chOK spG 3 64 (Data.TK.drop (976 + 144 * k)) 256 false = true := by decide +kernel

theorem tabI {n : ℕ} (h : n < 16) : cwOK spI 4 Data.TI (64 * n) 2 = true ∧ dls (cwN spI Data.TI (64 * n)) ≤ 2 * 2 ^ 120 ∧
    ((n != 12 && n != 14) = true → lowOK (cwN spI Data.TI (64 * n)) = true) := ch_ok TI_len (by norm_num) (by omega) (chI n h)
theorem tabK {n : ℕ} (h : n < 28) : cwOK spK 3 Data.TK (32 * n) 2 = true ∧ dls (cwN spK Data.TK (32 * n)) ≤ 2 * 2 ^ 120 ∧
    (true = true → lowOK (cwN spK Data.TK (32 * n)) = true) := ch_ok TK_len (by norm_num) (by omega) (chK n h)
theorem tabH {k : ℕ} (h : k < 8) : cwOK spH 4 Data.TK (896 + 144 * k) 256 = true ∧ dls (cwN spH Data.TK (896 + 144 * k)) ≤ 256 * 2 ^ 120 :=
  let q := ch_ok TK_len (by norm_num) (by omega) (chH k h); ⟨q.1, q.2.1⟩
theorem tabG {k : ℕ} (h : k < 8) : cwOK spG 3 Data.TK (976 + 144 * k) 256 = true ∧ dls (cwN spG Data.TK (976 + 144 * k)) ≤ 256 * 2 ^ 120 :=
  let q := ch_ok TK_len (by norm_num) (by omega) (chG k h); ⟨q.1, q.2.1⟩

end Mathri.Special.BesselV.F32
