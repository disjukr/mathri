/-
The computed `A - 1` and `-κ/2·B·n^(-4/3)` (`abA_ok`, `abB_ok`): `A` within `2^-63` and `B` within `2^-54` of the polynomials `abP` of the exact `σ` and `ν`.
-/
module

public import Mathri.Special.BesselN.F64.FitAB
public import Mathri.Special.BesselN.F64.ZmErr
public import Mathri.Special.BesselN.F64.TurnFn
import Mathri.Special.BesselN.F64.LomErr
import Mathri.F64.Quick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (word)
open Mathri.Special.RiemannZeta (wz wordsOK)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- The lengths of the rows of the coefficients. -/
def abLn (B : Bool) : List ℕ := if B then [16, 13, 10, 7, 3] else [16, 13, 11, 8, 5]

/-- The words of `A` or of `B`. -/
def abW (B : Bool) (g : ℕ) : List ℕ := if B then ((abRow g 0 104).drop 53).take 49 else (abRow g 0 104).take 53

def abUD (g : ℕ) (τ : Binary64) : Binary64 := (τ - dw ((abRow g 0 104).getD 102 0)) * dw ((abRow g 0 104).getD 103 0)

def abD' (b B : Bool) (g : ℕ) (τ ν : Binary64) : Binary64 := triD b (abLn B) ((abW B g).map dw) (abUD g τ) ν

set_option synthInstance.maxSize 100000 in
theorem abK_w (b : Bool) (v : ℕ → Binary64) (q τ ν : Va) {cs : List Va} {g : ℕ} (hc : cs.map (Va.at v) = (abRow g 0 104).map dw) (hl : (abRow g 0 104).length = 104) :
    Wp v (abK b [q, τ, ν] cs) fun r => r.map (Va.at v) = [abD' b false g (τ.at v) (ν.at v), abD' b true g (τ.at v) (ν.at v) * q.at v] := by
  have hn : cs.length = 104 := by have := congrArg List.length hc; rw [List.length_map, List.length_map, hl] at this; exact this
  have get : ∀ i < 104, (cs.getD i q).at v = dw ((abRow g 0 104).getD i 0) := fun i hi => by
    have := congrArg (fun l : List Binary64 => l[i]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem (hn ▸ hi), List.getElem?_eq_getElem (by rw [hl]; exact hi : i < (abRow g 0 104).length), Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ (hn ▸ hi), List.getD_eq_getElem _ _ (by rw [hl]; exact hi : i < (abRow g 0 104).length), this]
  unfold abK
  refine (sub_w _ _ _).bind fun d hd => (mul_w _ _ _).bind fun u hu => (tri_w b _ _ _ _).bind fun A hA => (tri_w b _ _ _ _).bind fun B hB =>
    (mul_w _ _ _).bind fun r hr => .ret ?_
  have U : u.at v = abUD g (τ.at v) := by rw [hu, hd, get _ (by norm_num), get _ (by norm_num)]; rfl
  simp only [List.map_cons, List.map_nil]
  rw [hr, hA, hB, U, List.map_take, List.map_take, List.map_drop, hc, ← List.map_take, ← List.map_drop, ← List.map_take]
  rfl

private theorem abW_row (B : Bool) (g : ℕ) {o m : ℕ} (h : o + m ≤ if B then 49 else 53) :
    ((abW B g).drop o).take m = abRow g ((if B then 53 else 0) + o) m := by
  unfold abW abRow
  cases B
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [← List.map_take, ← List.map_drop, ← List.map_take, List.take_take, min_eq_left (by omega : 53 ≤ 104), List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (by omega : m ≤ 53 - o)]
    congr 3; omega
  · simp only [ite_true] at h ⊢
    rw [← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take, List.drop_take, List.take_take, List.drop_drop, List.drop_take, List.take_take, List.drop_drop,
      min_eq_left (by omega : m ≤ 49 - o), min_eq_left (by omega : m ≤ 104 - (53 + o)), Nat.add_zero]

theorem abW_eq (B : Bool) (g : ℕ) (u ν : ℝ) : pvR (rowsR u (abLn B) ((abW B g).map fun w => val (dw w))) ν = abP B g u ν := by
  have r : ∀ o m, o + m ≤ (if B then 49 else 53) → pvR ((((abW B g).map fun w => val (dw w)).drop o).take m) u = rv 0 (abRow g ((if B then 53 else 0) + o) m) u :=
    fun o m h => by rw [← List.map_drop, ← List.map_take, pvR_words, abW_row B g h]
  cases B
  · have r0 := r 0 16 (by decide); have r1 := r 16 13 (by decide); have r2 := r 29 11 (by decide); have r3 := r 40 8 (by decide); have r4 := r 48 5 (by decide)
    simp only [abLn, Bool.false_eq_true, ite_false, rowsR, pvR, List.drop_drop, Nat.reduceAdd, List.drop_zero, Nat.zero_add] at r0 r1 r2 r3 r4 ⊢
    rw [r0, r1, r2, r3, r4, mul_zero, add_zero]; rfl
  · have r0 := r 0 16 (by decide); have r1 := r 16 13 (by decide); have r2 := r 29 10 (by decide); have r3 := r 39 7 (by decide); have r4 := r 46 3 (by decide)
    simp only [abLn, ite_true, rowsR, pvR, List.drop_drop, Nat.reduceAdd, List.drop_zero, Nat.add_zero] at r0 r1 r2 r3 r4 ⊢
    rw [r0, r1, r2, r3, r4, mul_zero, add_zero]; rfl

/-- The place of `u` and of `ν`: in `[-1, 1]`, within `2^-48`. -/
def abX : IV := ⟨-2 ^ 180 - 2 ^ 172, 2 ^ 180 + 2 ^ 172, 2 ^ 132⟩

/-- The bounds. -/
def abI (b B : Bool) (g : ℕ) : Bool :=
  wordsOK 180 (abW B g) ((abW B g).map (wz 180)) &&
    match triI b 180 (abLn B) ((abW B g).map (wI 180)) abX abX with
    | some r => if B then decide (0 ≤ r.lo) && decide (r.hi * 1000 ≤ 27 * 2 ^ 180) && Nat.ble r.e (2 ^ 126) else
        decide (-(21 * 2 ^ 180) ≤ r.lo * 10 ^ 6) && decide (r.hi * 10 ^ 6 ≤ 21 * 2 ^ 180) && Nat.ble r.e (2 ^ 117)
    | none => false

theorem abI_ok (b B : Bool) {g : ℕ} (hg : g < 2) : abI b B g = true := by
  have : (List.range 2).all (fun g => abI false false g && abI false true g && abI true false g && abI true true g) = true := by decide +kernel
  have := List.all_eq_true.1 this g (List.mem_range.2 hg)
  simp only [Bool.and_eq_true] at this
  cases b <;> cases B
  exacts [this.1.1.1, this.1.1.2, this.1.2, this.2]

private theorem cc {g : ℕ} (hg : g < 2) : (Fin64 (dw ((abRow g 0 104).getD 102 0)) ∧ val (dw ((abRow g 0 104).getD 102 0)) = abC g / 2 ^ 60) ∧
    Fin64 (dw ((abRow g 0 104).getD 103 0)) ∧ val (dw ((abRow g 0 104).getD 103 0)) = abS g / 2 ^ 51 := by
  have h : ((List.range 2).all fun g => decodes ((abRow g 0 104).getD 102 0) (abC g / 2 ^ 60) && decodes ((abRow g 0 104).getD 103 0) (abS g / 2 ^ 51)) = true := by decide +kernel
  have := List.all_eq_true.1 h g (List.mem_range.2 hg)
  rw [Bool.and_eq_true] at this
  obtain ⟨f, v⟩ := of_decodes this.1
  obtain ⟨f', v'⟩ := of_decodes this.2
  exact ⟨⟨f, by rw [dw, v]; push_cast; ring⟩, f', by rw [dw, v']; push_cast; ring⟩

private theorem ar {r z M : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z| ≤ M) : |r - z| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 := by linarith only [h, hz]

private theorem abUD_ok {g : ℕ} (hg : g < 2) {τ : Binary64} {σ : ℝ} (fτ : Fin64 τ) (hτ : |val τ - kap / 2 ^ 100 * σ| ≤ 1 / 2 ^ 50) (hu : |abU g σ| ≤ 1 + 1 / 2 ^ 8) :
    Fin64 (abUD g τ) ∧ |val (abUD g τ) - abU g σ| ≤ 1 / 2 ^ 48 := by
  obtain ⟨⟨f1, v1⟩, f2, v2⟩ := cc hg
  have big : (4 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have s1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have S0 : 23 / 10 ≤ (abS g : ℝ) / 2 ^ 51 ∧ (abS g : ℝ) / 2 ^ 51 ≤ 252 / 100 := by
    unfold abS; split_ifs <;> constructor <;> norm_num
  set c := (abS g : ℝ) / 2 ^ 51 with hc
  have c0 : 0 < c := by linarith only [S0.1]
  have ac : |c| ≤ 252 / 100 := by rw [abs_of_pos c0]; exact S0.2
  set o := (abC g : ℝ) / 2 ^ 60
  have hu' : |kap / 2 ^ 100 * σ - o| ≤ 44 / 100 := by
    have h : |kap / 2 ^ 100 * σ - o| * c ≤ 1 + 1 / 2 ^ 8 := by rw [← abs_of_pos c0, ← abs_mul]; exact hu
    by_contra k
    have := mul_le_mul (not_le.1 k).le S0.1 (by norm_num) (abs_nonneg _)
    norm_num at this h; linarith only [this, h]
  have d : |val τ - o| ≤ 45 / 100 := by
    have := tri2 hτ hu'; rw [sub_add_sub_cancel] at this; exact this.trans (by norm_num)
  unfold abUD
  obtain ⟨f3, -, e3⟩ := op_sub fτ f1 (by rw [v1]; exact d.trans (le_trans (by norm_num) big))
  rw [v1] at e3
  have e3 := ar e3 d
  have m := tri2 e3 d
  rw [sub_add_cancel] at m
  have m2 := mul_le' m ac
  obtain ⟨f4, -, e4⟩ := op_mul f3 f2 (by rw [v2]; exact m2.trans (le_trans (by linarith only [s1, (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)]) big))
  rw [v2] at e4
  have e4 := ar e4 m2
  refine ⟨f4, ?_⟩
  have t := tri2 e4 (mul_le' (tri2 e3 hτ) ac)
  rw [show ∀ w y : ℝ, w - y * c + (y - (val τ - o) + (val τ - kap / 2 ^ 100 * σ)) * c = w - (kap / 2 ^ 100 * σ - o) * c from fun w y => by ring] at t
  refine t.trans ?_
  generalize (1 : ℝ) / 2 ^ 1000 = z at s1
  norm_num at s1 ⊢; linarith only [s1]

/-- What the bounds give. -/
private theorem abD_iv (b B : Bool) {g : ℕ} (hg : g < 2) {τ ν : Binary64} {σ N : ℝ} (fτ : Fin64 τ) (hτ : |val τ - kap / 2 ^ 100 * σ| ≤ 1 / 2 ^ 50)
    (hu : |abU g σ| ≤ 1 + 1 / 2 ^ 8) (fν : Fin64 ν) (hν : |val ν - N| ≤ 1 / 2 ^ 48) (hN : |N| ≤ 1) :
    ∃ r, triI b 180 (abLn B) ((abW B g).map (wI 180)) abX abX = some r ∧ r.Good 180 (abD' b B g τ ν) (abP B g (abU g σ) N) := by
  obtain ⟨fu, eu⟩ := abUD_ok hg fτ hτ hu
  have H := abI_ok b B hg
  rw [abI, Bool.and_eq_true] at H
  obtain ⟨hw, H⟩ := H
  split at H
  case h_2 => simp at H
  rename_i r hr
  refine ⟨r, hr, ?_⟩
  rw [← abW_eq]
  have p : (0 : ℝ) < 2 ^ 180 := by positivity
  have gd : ∀ {v : Binary64} {X : ℝ}, Fin64 v → |val v - X| ≤ 1 / 2 ^ 48 → |X| ≤ 1 + 1 / 2 ^ 8 → abX.Good 180 v X := fun {v X} f e m => by
    obtain ⟨m0, m1⟩ := abs_le.1 m
    refine ⟨f, ?_, ?_, ?_⟩ <;> rw [abX] <;> push_cast <;> norm_num at m0 m1 e ⊢
    · linarith only [m0]
    · linarith only [m1]
    · linarith only [e]
  exact triI_good (by norm_num) hr (goodL_of hw) (gd fu eu hu) (gd fν hν (hN.trans (by norm_num)))

theorem abA_ok (b : Bool) {g : ℕ} (hg : g < 2) {τ ν : Binary64} {σ N : ℝ} (fτ : Fin64 τ) (hτ : |val τ - kap / 2 ^ 100 * σ| ≤ 1 / 2 ^ 50)
    (hu : |abU g σ| ≤ 1 + 1 / 2 ^ 8) (fν : Fin64 ν) (hν : |val ν - N| ≤ 1 / 2 ^ 48) (hN : |N| ≤ 1) :
    Fin64 (abD' b false g τ ν) ∧ |val (abD' b false g τ ν) - abP false g (abU g σ) N| ≤ 1 / 2 ^ 63 ∧ |abP false g (abU g σ) N| ≤ 21 / 10 ^ 6 := by
  obtain ⟨r, hr, G⟩ := abD_iv b false hg fτ hτ hu fν hν hN
  have H := abI_ok b false hg
  rw [abI, Bool.and_eq_true, hr] at H
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨-, ⟨h0, h1⟩, h2⟩ := H
  have h0 : -(21 * 2 ^ 180 : ℝ) ≤ r.lo * 10 ^ 6 := by exact_mod_cast h0
  have h1 : (r.hi : ℝ) * 10 ^ 6 ≤ 21 * 2 ^ 180 := by exact_mod_cast h1
  have h2 : (r.e : ℝ) ≤ 2 ^ 117 := by exact_mod_cast Nat.le_of_ble_eq_true h2
  have a := G.lo; have c := G.hi; have e := G.e
  refine ⟨G.fin, ?_, ?_⟩
  · refine le_of_mul_le_mul_right (e.trans (h2.trans (by norm_num))) (by positivity : (0 : ℝ) < 2 ^ 180)
  · rw [abs_le]; constructor
    · refine le_of_mul_le_mul_right (a := 2 ^ 180) ?_ (by positivity); linarith only [a, h0]
    · refine le_of_mul_le_mul_right (a := 2 ^ 180) ?_ (by positivity); linarith only [c, h1]

theorem abB_ok (b : Bool) {g : ℕ} (hg : g < 2) {τ ν : Binary64} {σ N : ℝ} (fτ : Fin64 τ) (hτ : |val τ - kap / 2 ^ 100 * σ| ≤ 1 / 2 ^ 50)
    (hu : |abU g σ| ≤ 1 + 1 / 2 ^ 8) (fν : Fin64 ν) (hν : |val ν - N| ≤ 1 / 2 ^ 48) (hN : |N| ≤ 1) {q : Binary64} {Q : ℝ} (fq : Fin64 q) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1)
    (hq : |val q - Q| ≤ Q * (5 / 2 ^ 54) + 1 / 2 ^ 200) :
    Fin64 (abD' b true g τ ν * q) ∧ |val (abD' b true g τ ν * q) - abP true g (abU g σ) N * Q| ≤ Q * (11 / 2 ^ 57) + 1 / 2 ^ 190 ∧
      0 ≤ abP true g (abU g σ) N ∧ abP true g (abU g σ) N ≤ 27 / 1000 := by
  obtain ⟨r, hr, G⟩ := abD_iv b true hg fτ hτ hu fν hν hN
  have H := abI_ok b true hg
  rw [abI, Bool.and_eq_true, hr] at H
  simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨-, ⟨h0, h1⟩, h2⟩ := H
  have h0 : (0 : ℝ) ≤ r.lo := by exact_mod_cast h0
  have h1 : (r.hi : ℝ) * 1000 ≤ 27 * 2 ^ 180 := by exact_mod_cast h1
  have h2 : (r.e : ℝ) ≤ 2 ^ 126 := by exact_mod_cast Nat.le_of_ble_eq_true h2
  have a := G.lo; have c := G.hi; have e := G.e
  have fB := G.fin
  set P := abP true g (abU g σ) N
  set B := abD' b true g τ ν
  have P0 : 0 ≤ P := by refine le_of_mul_le_mul_right (a := 2 ^ 180) ?_ (by positivity); linarith only [a, h0]
  have P1 : P ≤ 27 / 1000 := by refine le_of_mul_le_mul_right (a := 2 ^ 180) ?_ (by positivity); linarith only [c, h1]
  have eB : |val B - P| ≤ 1 / 2 ^ 54 := le_of_mul_le_mul_right (e.trans (h2.trans (by norm_num))) (by positivity : (0 : ℝ) < 2 ^ 180)
  have aP : |P| ≤ 27 / 1000 := by rw [abs_of_nonneg P0]; exact P1
  have aQ : |Q| ≤ Q := (abs_of_nonneg Q0).le
  have mB : |val B| ≤ 28 / 1000 := by have := tri2 eB aP; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have k := tri2 (mul_le' eB aQ) (mul_le' mB hq)
  rw [show (val B - P) * Q + val B * (val q - Q) = val B * val q - P * Q by ring] at k
  have mq := tri2 hq aQ
  rw [sub_add_cancel] at mq
  have m := mul_le' mB mq
  have s1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  obtain ⟨f, -, r⟩ := op_mul fB fq (m.trans (le_trans (by norm_num; linarith only [Q1] : _ ≤ (4 : ℝ)) (by norm_num)))
  refine ⟨f, ?_, P0, P1⟩
  have t := tri2 (ar r m) k
  rw [sub_add_sub_cancel] at t
  refine t.trans ?_
  generalize (1 : ℝ) / 2 ^ 1000 = z at s1
  norm_num at s1 ⊢; linarith only [s1, Q0]

end Mathri.Special.BesselN.F64
