/-
The rows of the binary64 `jincpi`: `J_1(πa)` as a function of `a`, 128 rows of 16 words for the arguments nearest to `i/8`. A
check goes from a ball of `J_0`, `J_1` at a center next to `π·c`, or from the power series below 1, through `mulLoc` to the row
about `c`. The pair of a row is within `|J_1(πa)|/X`, with room for the factor `2/(πa)` that follows.
-/
module

public import Mathri.Special.BesselJ.F64.Rows
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.F64 Mathri.IR Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselK Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
  FloatLib.Floats

/-- `J_1(πa)`. -/
noncomputable def jp (a : ℝ) : ℝ := jR 1 (Real.pi * a)

/-- The error of a row is at most `|F|/xJ`. -/
def xJ : ℕ := 17 * 2 ^ 50

theorem xJ_pos : 0 < xJ := by decide

/-- `2^200·π`, rounded. -/
def piA : ℤ := 5048344754617993871973410141242436836214643421488662971535368

/-- The arguments of the row `i`. -/
def bP (i : ℕ) : ℚ × ℚ := ((2 * i - 1) / 16, (2 * i + 1) / 16)

/-- A row: the center of `J_1` and its window (`G`), the row about `c` (`C`) and the distance `D` of the two centers in units of
`2^-200`; `ser` for the series. -/
structure PC where
  G : BesselJ.F64.Cell
  C : BesselJ.F64.Cell
  D : ℤ
  ser : Bool

/-- What is known of `J_1` from balls of `J_0` and `J_1` at the center. -/
def polB (F : B × B) (G : BesselJ.F64.Cell) : Option (List ℤ × ℕ × ℕ) :=
  if resOK F G then withQ true F G fun q B r => some (q, B, r) else none

/-- What is known of `J_1` about the center of `P.G`: the polynomial and its errors. -/
def polG (K N : ℕ) (P : PC) : Option (List ℤ × ℕ × ℕ) :=
  if P.ser then
    if serOK K 1 P.G.n P.G.a P.G.j P.G.C.s P.G.C.b P.G.C.w then
      some (pull P.G.j P.G.a (2 ^ P.G.j : ℕ) (serP K 1 P.G.n), 0, P.G.n + 3)
    else none
  else if cenOK N P.G.a P.G.j then polB (cenJ K N P.G.j P.G.a) P.G else none

theorem polG_ok {K N : ℕ} {P : PC} {q : List ℤ} {B r : ℕ} (h : polG K N P = some (q, B, r)) :
    Loc (jR 1) (P.G.a / 2 ^ P.G.j) K q B r P.G.C.s P.G.C.b P.G.C.w := by
  unfold polG at h
  by_cases h0 : P.ser = true
  · rw [ite_eq_left h0] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact serLoc hs
    · exact absurd h (by simp)
  · rw [ite_eq_right h0] at h
    split at h
    · rename_i hs
      obtain ⟨i0, i1⟩ := cenJ_ok (P := K) hs
      unfold polB at h
      split at h
      · rename_i hr
        rw [withQ_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact solLoc sol_j true hr i0 i1
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- The check of the row with the words `ws` about `P.C.a/2^P.C.j`. -/
def ckP (nc : Bool) (K N : ℕ) (ws : List ℕ) (P : PC) : Bool :=
  match polG K N P with
  | none => false
  | some (T, B, r) => mulOK T P.G.a P.G.j P.C.a P.C.j 200 piA P.D P.G.C.s P.G.C.b P.G.C.w P.C.C.s P.C.C.b P.C.C.w &&
    force (pull 200 P.D piA T) fun q => rowXC nc xJ K ws P.C q (4 * B) (r + rD B 200 P.D)

/-- What a row gives at `a`. -/
def RowP (T : List (BitVec 64)) (i : ℕ) (a : Binary64) : Prop :=
  ∀ f : Bool, Fin64 (rowV f T i a).1 ∧ Fin64 (rowV f T i a).2 ∧ |jp (val a)| ≤ 2 ^ 10 ∧
    |val (rowV f T i a).1 + val (rowV f T i a).2 - jp (val a)| ≤ 1 / xJ * |jp (val a)|

theorem ckP_ok {nc : Bool} {K N : ℕ} {ws : List ℕ} {P : PC} (h : ckP nc K N ws P = true) (f : Bool) {z : Binary64} (fz : Fin64 z)
    (h1 : ((P.C.C.b : ℝ) - P.C.C.w) / 2 ^ P.C.C.s ≤ val z) (h2 : val z ≤ ((P.C.C.b : ℝ) + P.C.C.w) / 2 ^ P.C.C.s)
    (hn : (val z = 0 ∧ nc = false) ∨ 1 / 2 ^ P.C.g ≤ |val z|) :
    Fin64 (kerV f (wf ws) z).1 ∧ Fin64 (kerV f (wf ws) z).2 ∧ |jp (P.C.a / 2 ^ P.C.j + val z)| ≤ 2 ^ 10 ∧
      |val (kerV f (wf ws) z).1 + val (kerV f (wf ws) z).2 - jp (P.C.a / 2 ^ P.C.j + val z)| ≤ 1 / xJ * |jp (P.C.a / 2 ^ P.C.j + val z)| := by
  unfold ckP at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i T B r e
    rw [Bool.and_eq_true, force_eq] at h
    have hL : Loc jp (P.C.a / 2 ^ P.C.j) K (pull 200 P.D piA T) (4 * B) (r + rD B 200 P.D) P.C.C.s P.C.C.b P.C.C.w :=
      mulLoc (polG_ok e) h.1
    exact rowX_of (X := xJ) xJ_pos hL h.2 f fz h1 h2 hn

/-- The check of the row `i`. -/
def chkP (K N : ℕ) (T : List (BitVec 64)) (i : ℕ) (P : PC) : Bool :=
  force ((rowT16 T i).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => geoOK wc (bP i).1 (bP i).2 P.C && ckP false K N ws P

theorem chkP_ok {K N : ℕ} {T : List (BitVec 64)} {i : ℕ} {P : PC} (h : chkP K N T i P = true) {a : Binary64} (fa : Fin64 a)
    (h0 : ((bP i).1 : ℝ) ≤ val a) (h1 : val a ≤ (bP i).2) : RowP T i a := by
  rw [chkP, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro f
  unfold rowV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  rw [Bool.and_eq_true] at h
  obtain ⟨fz, vz, z1, z2, hn⟩ := geoOK_spec h.1 fa h0 h1
  have g := ckP_ok h.2 f fz z1 z2 (hn.imp (fun h => ⟨h, rfl⟩) id)
  rwa [vz, add_sub_cancel] at g

/-- The check of the row 0, about 0. -/
def chkP0 (K N : ℕ) (T : List (BitVec 64)) (P : PC) : Bool :=
  force ((rowT16 T 0).map Int.ofNat) fun W => match W.map Int.toNat with
    | [] => false
    | wc :: ws => decodes wc 0 && decide (P.C.a = 0) && decide (P.C.C.b ≤ P.C.C.w) &&
      decide ((bP 0).2 ≤ ((P.C.C.b + P.C.C.w : ℤ) : ℚ) / 2 ^ P.C.C.s) && ckP true K N ws P

theorem chkP0_ok {K N : ℕ} {T : List (BitVec 64)} {P : PC} (h : chkP0 K N T P = true) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ P.C.g ≤ val a) (h1 : val a ≤ (bP 0).2) : RowP T 0 a := by
  rw [chkP0, force_eq, List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id] at h
  intro f
  unfold rowV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i wc ws e
  rw [e, List.tail_cons, List.headD_cons]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, ha⟩, hb⟩, hu⟩, hq⟩ := h
  have a0 : 0 ≤ val a := le_trans (by positivity) h0
  obtain ⟨fc, vc⟩ := of_decodes hc
  rw [Rat.cast_zero] at vc
  have vc' : val (SL.word wc) = 0 := vc
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hu'
  obtain ⟨fz, vz⟩ := sub_ex (x := a) (y := SL.word wc) fa fc (by rw [vc', sub_zero]; exact onGrid_val fa) (by
    rw [vc', sub_zero, abs_of_nonneg a0]
    exact h1.trans ((Rat.cast_le (K := ℝ)).2 (show (bP 0).2 ≤ 2 ^ 64 by decide +kernel) |>.trans (by push_cast; norm_num)))
  rw [vc', sub_zero] at vz
  have hb' : (P.C.C.b : ℝ) ≤ P.C.C.w := by exact_mod_cast hb
  have g := ckP_ok hq f fz (by rw [vz]; exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hb']) (by positivity)) a0)
    (by rw [vz]; exact h1.trans hu') (.inr (by rw [vz, abs_of_nonneg a0]; exact h0))
  rwa [ha, vz, Nat.cast_zero, zero_div, zero_add] at g

end Mathri.Special.Jincpi.F64
