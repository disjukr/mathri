/-
The cell of the kernel without FMA in the mode `m` (`chM_spec`).
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Ker
public import Mathri.Tgamma.F64.AnyMode.NoFma.Red
import Mathri.Tgamma.F64.AnyMode.NoFma.Table
public import Mathri.F64.ModeEnds
import Mathri.Tgamma.F64.QuickOK
import Mathri.Tgamma.F64.AnyMode.NoFma.RowHi

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma Mathri.Tgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.QuickData (tgT)

set_option maxRecDepth 10000

set_option exponentiation.threshold 2000

/-! ## The value -/

theorem row16_modM {T : List (BitVec 64)} (hT : T.length = 1024) (L : ℕ) (j : BitVec 64) :
    row16 T L ((qI j).setWidth 32) = row16 T L (BitVec.ofNat 32 (qIx j)) := by
  unfold row16
  refine List.map_congr_left fun n _ => ?_
  congr 2
  rw [hT]
  unfold qIx
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- **The cell** of the kernel. -/
theorem chM_spec (m : Mode) {x : Binary64} (h : domM m x) :
    let ws := row16 tgT 13 (BitVec.ofNat 32 (qIx (jM m x)))
    Fin64 (chM m x).1 ∧ Fin64 (chM m x).2 ∧
      |val (chM m x).1 + val (chM m x).2 - qPv ws (val (zM m x))| ≤ 13 / 5 * (qErr ws : ℝ) ∧
      |val (chM m x).2| ≤ (qLow ws : ℝ) ∧
      |val (chM m x).1 - (dq (ws.getD 0 0) : ℝ)| ≤ (qVar ws : ℝ) := by
  intro wsg
  have q2R : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ (q : ℝ) := fun h => Rat.cast_le.2 h
  obtain ⟨-, -, -, fz, hz, -⟩ := redM m h
  obtain ⟨-, -, -, -, -, -, -, -, hz0, -⟩ := divM_red m h
  have hT := Mathri.Tgamma.F64.QuickOK.ok
  have hi : qIx (jM m x) < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨_, _, _, hrow⟩ := hT.row _ hi
  have hm := tgMOK_all _ hi
  have eri : ∀ L, row16 tgT L (riM m x) = row16 tgT L (BitVec.ofNat 32 (qIx (jM m x))) :=
    fun L => row16_modM hT.len L _
  have ech : chM m x = qCellM m (row16 tgT 13 (BitVec.ofNat 32 (qIx (jM m x)))) (zM m x) := by
    unfold chM; rw [eri]
  have e16 : ∀ k < 13, (row16 tgT 16 (BitVec.ofNat 32 (qIx (jM m x)))).getD k 0 =
      (row16 tgT 13 (BitVec.ofNat 32 (qIx (jM m x)))).getD k 0 := fun k hk =>
    (row16_getD (L := 16) tgT _ (show k < 16 by omega)).trans (row16_getD (L := 13) tgT _ hk).symm
  simp only [tgMOK, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨mE, mEl⟩, mEu⟩, mc0⟩, mc2⟩, msum⟩, mc2z⟩ := hm
  simp only [tgQRowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hE⟩, hc0⟩, hlo⟩, hhi⟩, hlam⟩, htol⟩, -⟩, hbud⟩, -⟩, -⟩, -⟩ := hrow
  rw [e16 0 (by norm_num)] at mc0
  rw [e16 2 (by norm_num)] at mc2 mc2z
  set ws := row16 tgT 13 (BitVec.ofNat 32 (qIx (jM m x))) with hws
  set Ew := (row16 tgT 16 (BitVec.ofNat 32 (qIx (jM m x)))).getD 13 0 with hEw
  have ews : ws = [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0, ws.getD 4 0, ws.getD 5 0,
      ws.getD 6 0, ws.getD 7 0, ws.getD 8 0, ws.getD 9 0, ws.getD 10 0, ws.getD 11 0,
      ws.getD 12 0] := rfl
  have hr' := hr
  simp only [qRowOK, Bool.and_eq_true, decide_eq_true_eq] at hr'
  obtain ⟨⟨⟨⟨⟨⟨⟨hfin, -⟩, h1⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := hr'
  have w := fun k => val_word_dq hfin k
  -- the cell
  set B : ℕ → ℝ := fun k => ((|dq (ws.getD k 0)| : ℚ) : ℝ) with hB
  have wb : ∀ k, Fin64 (fw (ws.getD k 0)) ∧ |val (fw (ws.getD k 0))| ≤ B k := fun k =>
    ⟨(w k).1, by rw [(w k).2, hB]; push_cast; exact le_rfl⟩
  have qUe : qU ws = [|dq (ws.getD 4 0)|, |dq (ws.getD 5 0)|, |dq (ws.getD 6 0)|,
      |dq (ws.getD 7 0)|, |dq (ws.getD 8 0)|, |dq (ws.getD 9 0)|, |dq (ws.getD 10 0)|,
      |dq (ws.getD 11 0)|, |dq (ws.getD 12 0)|] := rfl
  have hS : B 4 + B 5 + B 6 + B 7 + B 8 + B 9 + B 10 + B 11 + B 12 ≤ 2 ^ 20 := by
    have := (Rat.cast_le (K := ℝ)).2 msum
    rw [qUe] at this
    simp only [List.sum_cons, List.sum_nil] at this
    simp only [hB]
    push_cast at this ⊢
    linarith only [this]
  have q2R : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ (q : ℝ) := fun h => Rat.cast_le.2 h
  have c0l : (1 : ℚ) / 4 ≤ |dq (ws.getD 0 0)| := by
    have : (0 : ℚ) ≤ qVar ws := by unfold qVar; positivity
    linarith only [hlo, this]
  have c0n : dq (ws.getD 0 0) ≠ 0 := ne_of_gt hc0
  have c0h : |dq (ws.getD 2 0)| / 63 ≤ |dq (ws.getD 0 0)| := (hs.resolve_left c0n).1
  have c2z : val (fw (ws.getD 2 0)) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val (fw (ws.getD 2 0))| := by
    rw [(w 2).2]
    rcases mc2z with h | h
    · left; rw [h, Rat.cast_zero]
    · right
      have := q2R h
      push_cast at this
      refine le_trans ?_ this
      rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hHi : cellS 0 0 0 0 (B 8) (B 9) (B 10) (B 11) (B 12) ≤
      cellS (B 4) (B 5) (B 6) (B 7) (B 8) (B 9) (B 10) (B 11) (B 12) / 1000 := by
    have h := hi_all _ hi
    unfold hiOK at h
    have := q2R (of_decide_eq_true h)
    rw [← hws, qUe] at this
    simp only [List.drop_succ_cons, List.drop_zero, qS] at this
    push_cast at this
    unfold cellS
    simp only [hB]
    push_cast
    linarith only [this]
  have cell := qCellM_spec m (w0 := ws.getD 0 0) (w1 := ws.getD 1 0) (w2 := ws.getD 2 0)
    (w3 := ws.getD 3 0) (w4 := ws.getD 4 0) (w5 := ws.getD 5 0) (w6 := ws.getD 6 0)
    (w7 := ws.getD 7 0) (w8 := ws.getD 8 0) (w9 := ws.getD 9 0) (w10 := ws.getD 10 0)
    (w11 := ws.getD 11 0) (w12 := ws.getD 12 0) (A0 := B 0) (A1 := B 2) fz hz hz0 (w 0).1 (w 1).1
    (w 2).1 (w 3).1 (wb 4) (wb 5) (wb 6) (wb 7) (wb 8) (wb 9) (wb 10) (wb 11) (wb 12) hS hHi (wb 0).2
    (by
      have := q2R h1
      unfold qA at this
      rw [(w 1).2]; simp only [hB]; push_cast at this ⊢; exact this)
    (wb 2).2
    (by
      have := q2R h3
      rw [(w 3).2]; simp only [hB]; push_cast at this ⊢; exact this)
    (by have := q2R mc0; simp only [hB]; push_cast at this ⊢; exact this)
    (by have := q2R mc2; simp only [hB]; push_cast at this ⊢; exact this)
    (by
      have := q2R c0l
      rw [(w 0).2]; push_cast at this ⊢; exact this)
    (by
      have := q2R c0h
      rw [(w 0).2]; simp only [hB]; push_cast at this ⊢; exact this)
    c2z
  rw [← ews, ← ech] at cell
  obtain ⟨fh, fl, eh, el, ev⟩ := cell
  set S := cellS (B 4) (B 5) (B 6) (B 7) (B 8) (B 9) (B 10) (B 11) (B 12) with hSd
  have eS : ((qS (1 / 64) (qU ws) : ℚ) : ℝ) = S := by
    rw [qUe, hSd]
    unfold cellS
    simp only [qS, hB]
    push_cast; ring
  have qU0 : ∀ b ∈ qU ws, (0 : ℚ) ≤ b := fun b hb => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb
    exact abs_nonneg _
  have SW : qS (1 / 64) (qU ws) ≤ qW (1 / 64) (qU ws) := by
    have s0 : ∀ l : List ℚ, (∀ b ∈ l, (0 : ℚ) ≤ b) → 0 ≤ qS (1 / 64) l ∧ 0 ≤ qW (1 / 64) l := by
      intro l
      induction l with
      | nil => intro _; simp [qS, qW]
      | cons b bs ih =>
        intro h
        obtain ⟨s, w⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
        have b0 := h b List.mem_cons_self
        have s' : 0 ≤ qS (1 / 64) (b :: bs) := by unfold qS; positivity
        exact ⟨s', by unfold qW; positivity⟩
    have : ∀ l : List ℚ, (∀ b ∈ l, (0 : ℚ) ≤ b) → qS (1 / 64) l ≤ qW (1 / 64) l := by
      intro l h
      cases l with
      | nil => simp [qS, qW]
      | cons b bs =>
        have w := (s0 bs fun c hc => h c (List.mem_cons_of_mem _ hc)).2
        unfold qW
        linarith only [w]
    exact this _ qU0
  have S0 : 0 ≤ S := by rw [hSd]; unfold cellS; simp only [hB]; push_cast; positivity
  have B00 : 0 ≤ B 0 := (abs_nonneg _).trans (wb 0).2
  have B20 : 0 ≤ B 2 := (abs_nonneg _).trans (wb 2).2
  have eA : ((qA ws : ℚ) : ℝ) = B 0 + B 2 := by unfold qA; simp only [hB]; push_cast; ring
  have eh' : |val (chM m x).1 + val (chM m x).2 - qPv ws (val (zM m x))| ≤ 13 / 5 * (qErr ws : ℝ) := by
    refine eh.trans ?_
    have W := q2R SW
    rw [eS] at W
    unfold qErr
    push_cast
    rw [eS, eA]
    have n : (1 : ℝ) / 2 ^ 600 ≤ 13 / 5 * (1 / 2 ^ 280) := by norm_num
    linarith only [n, W, S0, B00, B20]
  have el' : |val (chM m x).2| ≤ (qLow ws : ℝ) := by
    refine el.trans (le_of_eq ?_)
    unfold qLow
    push_cast
    rw [eS, eA]
  have ev' : |val (chM m x).1 - val (fw (ws.getD 0 0))| ≤ (qVar ws : ℝ) := by
    refine ev.trans (le_of_eq ?_)
    unfold qVar
    push_cast
    simp only [hB]
    push_cast; ring
  rw [(w 0).2] at ev'
  set ch := chM m x with hch
  exact ⟨fh, fl, eh', el', ev'⟩

end Mathri.Tgamma.F64.AnyMode.NoFma
