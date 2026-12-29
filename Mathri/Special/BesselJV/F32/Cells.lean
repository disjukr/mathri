/-
The cells of the tables of the binary32 `jv` and `yv`: their words are numbers, with the sums `Σ |c_ij|` (`cxOK`) and
`Σ (i + j)·|c_ij|` (`lpOK`) at most as given.
-/
module

public import Mathri.Special.BesselJV.F32.Lip
public import Mathri.Special.BesselJV.F32.Tab

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 Mathri.Special.RiemannZeta

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

private theorem cwT_drop (sp : List (ℕ × ℕ)) (T : List (BitVec 64)) (o : ℕ) : cwT sp T o = cwT sp (T.drop o) 0 := by
  unfold cwT
  refine List.map_congr_left fun p _ => List.map_congr_left fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, zero_add]

/-- The checks of a cell of `n` words at the head of `C` and `n'` at that of `C'`. -/
private def chOK (sp sq : List (ℕ × ℕ)) (ku n n' : ℕ) (C C' : List (BitVec 64)) (b l : ℕ) : Bool :=
  let W := cwT sp C 0 ++ cwT sq C' 0
  let N := cwN sp C 0 ++ cwN sq C' 0
  sp.all (fun p => decide (p.1 + p.2 ≤ n) && decide (p.2 ≤ 2 ^ ku)) && sq.all (fun p => decide (p.1 + p.2 ≤ n') && decide (p.2 ≤ 2 ^ ku)) &&
    (List.zipWith (wordsOK 120) W N).all id && decide (l1M N ≤ b * 2 ^ 120) && lpOK N l

private theorem ch_ok {sp sq : List (ℕ × ℕ)} {ku n n' b l o o' m : ℕ} {T : List (BitVec 64)} (hT : T.length = m) (hm : m ≤ 2 ^ 20) (ho : o + n ≤ m)
    (ho' : o' + n' ≤ m) (h : chOK sp sq ku n n' (T.drop o) (T.drop o') b l = true) :
    cxOK sp sq ku T o o' b = true ∧ lpOK (cwN sp T o ++ cwN sq T o') l = true := by
  have e : ∀ s o, cwN s T o = cwN s (T.drop o) 0 := fun s o => by rw [cwN, cwN, cwT_drop]
  simp only [chOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have k : ∀ {s : List (ℕ × ℕ)} {n o : ℕ}, o + n ≤ m → (s.all (fun p => decide (p.1 + p.2 ≤ n) && decide (p.2 ≤ 2 ^ ku))) = true →
      (s.all (fun p => decide (o + p.1 + p.2 ≤ T.length) && decide (p.2 ≤ 2 ^ ku))) = true := fun ho h => by
    rw [List.all_eq_true] at h ⊢
    intro p hp
    have := h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨by omega, this.2⟩
  rw [e sp, e sq]
  refine ⟨?_, h5⟩
  simp only [cxOK, Bool.and_eq_true, decide_eq_true_eq]
  rw [e sp, e sq, cwT_drop sp, cwT_drop sq]
  exact ⟨⟨⟨⟨hT.trans_le hm, k ho h1⟩, k ho' h2⟩, h3⟩, h4⟩

private theorem TS_len : Data.TS.length = 2048 := by decide +kernel
private theorem TT_len : Data.TT.length = 1024 := by decide +kernel
private theorem TY_len : Data.TEY.length = 512 := by decide +kernel

private theorem kTJ : ∀ i < 3, chOK spTJ [] 4 128 0 (Data.TT.drop (384 + 128 * i)) (Data.TT.drop 0) 1 1 = true := by decide +kernel
private theorem kTY : ∀ i < 3, chOK spTY [] 4 128 0 (Data.TT.drop (0 + 128 * i)) (Data.TT.drop 0) 3 3 = true := by decide +kernel
private theorem kP : chOK spP [] 4 59 0 (Data.TT.drop 768) (Data.TT.drop 0) 2 1 = true := by decide +kernel
private theorem kQ : chOK spQ [] 4 56 0 (Data.TT.drop 827) (Data.TT.drop 0) 1 1 = true := by decide +kernel
private theorem kEJ : chOK spEJ [] 4 64 0 (Data.TT.drop 896) (Data.TT.drop 0) 2 1 = true := by decide +kernel
private theorem kEY0 : chOK spEY [] 5 256 0 (Data.TEY.drop (0 + 256 * 0)) (Data.TEY.drop 0) 85018 1113895 = true := by decide +kernel
private theorem kEY1 : chOK spEY [] 5 256 0 (Data.TEY.drop (0 + 256 * 1)) (Data.TEY.drop 0) 2 1 = true := by decide +kernel
private theorem kG : ∀ i < 2, chOK spG sqG 4 128 8 (Data.TS.drop (1536 + 128 * i)) (Data.TS.drop (1888 + 8 * i)) 6 22 = true := by decide +kernel

theorem tjOK {i : ℕ} (h : i < 3) : cxOK spTJ [] 4 Data.TT (384 + 128 * i) 0 1 = true ∧ lpOK (nTJ i ++ []) 1 = true :=
  ch_ok TT_len (by norm_num) (by omega) (by norm_num) (kTJ i h)
theorem tyOK {i : ℕ} (h : i < 3) : cxOK spTY [] 4 Data.TT (0 + 128 * i) 0 3 = true ∧ lpOK (nTY i ++ []) 3 = true :=
  ch_ok TT_len (by norm_num) (by omega) (by norm_num) (kTY i h)
theorem pOK : cxOK spP [] 4 Data.TT 768 0 2 = true ∧ lpOK (nP ++ []) 1 = true := ch_ok TT_len (by norm_num) (by norm_num) (by norm_num) kP
theorem qOK : cxOK spQ [] 4 Data.TT 827 0 1 = true ∧ lpOK (nQ ++ []) 1 = true := ch_ok TT_len (by norm_num) (by norm_num) (by norm_num) kQ
theorem ejOK : cxOK spEJ [] 4 Data.TT 896 0 2 = true ∧ lpOK (nEJ ++ []) 1 = true := ch_ok TT_len (by norm_num) (by norm_num) (by norm_num) kEJ
theorem ey0OK : cxOK spEY [] 5 Data.TEY (0 + 256 * 0) 0 85018 = true := (ch_ok TY_len (by norm_num) (by norm_num) (by norm_num) kEY0).1
private theorem kEY : l2OK (cwN spEY (Data.TEY.drop (0 + 256 * 0)) 0) 483903 629992 = true := by decide +kernel
theorem ey0L : l2OK (nEY 0 ++ []) 483903 629992 = true := by rw [List.append_nil, nEY, cwN, cwT_drop]; exact kEY
theorem ey1OK : cxOK spEY [] 5 Data.TEY (0 + 256 * 1) 0 2 = true ∧ lpOK (nEY 1 ++ []) 1 = true :=
  ch_ok TY_len (by norm_num) (by norm_num) (by norm_num) kEY1
theorem gOK {i : ℕ} (h : i < 2) : cxOK spG sqG 4 Data.TS (1536 + 128 * i) (1888 + 8 * i) 6 = true ∧ lpOK (nG i) 22 = true :=
  ch_ok TS_len (by norm_num) (by omega) (by omega) (kG i h)

/-- The bounds of the rows of `H`: of `Σ |c_ij|` and of `Σ (i + j)·|c_ij|`. -/
def hB (k : ℕ) : ℕ := [4, 7, 8, 16, 18, 47, 57, 171, 247, 898, 1305, 5662].getD k 0
def hL (k : ℕ) : ℕ := [9, 18, 19, 47, 47, 148, 158, 574, 768, 3053, 4208, 19928].getD k 0

private theorem kH : ∀ k < 12, chOK spH sqH 4 128 8 (Data.TS.drop (0 + 128 * k)) (Data.TS.drop (1792 + 8 * k)) (hB k) (hL k) = true := by decide +kernel

theorem hOK {k : ℕ} (h : k < 12) : cxOK spH sqH 4 Data.TS (0 + 128 * k) (1792 + 8 * k) (hB k) = true ∧ lpOK (nH k) (hL k) = true :=
  ch_ok TS_len (by norm_num) (by omega) (by omega) (kH k h)

end Mathri.Special.BesselJV.F32
