/-
The rounding errors of the two functions of `Z` (`zmP`): on each sixteenth of a cell the sum of the computed pair is within a checked bound of the
polynomial of the row at the place `z` that the computed place stands for (`zmE_ok`).
-/
module

public import Mathri.Special.BesselN.F64.FitZ
public import Mathri.Special.BesselN.F64.HorErr
public import Mathri.Special.BesselN.F64.PairRel
public import Mathri.Special.BesselN.F64.PairErr
import Mathri.Special.F64.Wp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.Special.RiemannZeta (wz wordsOK)

set_option exponentiation.threshold 2000

/-- The double of a word. -/
abbrev dw (w : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- The words of `ws` are what they stand for. -/
theorem goodL_of {K : ℕ} : ∀ {ws : List ℕ}, wordsOK K ws (ws.map (wz K)) = true → GoodL K (ws.map (wI K)) (ws.map dw) (ws.map fun w => val (dw w))
  | [], _ => trivial
  | w :: ws, h => by
    simp only [List.map_cons, wordsOK, Bool.and_eq_true] at h
    exact ⟨wI_good h.1, goodL_of h.2⟩

theorem pvR_words (x : ℝ) : ∀ ws : List ℕ, pvR (ws.map fun w => val (dw w)) x = rv 0 ws x
  | [] => rfl
  | w :: ws => by rw [List.map_cons, pvR, pvR_words x ws]; rfl

/-- `c₀ + c₁ + c₂ z + …`: a pair for the constant and the coefficients from `c₂` on. -/
def zmD (b : Bool) (cs : List Binary64) (z : Binary64) : Binary64 × Binary64 :=
  fastD (cs.getD 0 z) (maD b z (horD b (cs.drop 2) z) (cs.getD 1 z))

/-- The bounds of the second word before the last sum. -/
def zmI (b : Bool) (ws : List ℕ) (z : IV) : Option IV :=
  (horI b 128 ((ws.drop 2).map (wI 128)) z).bind fun r => maI b 128 z r (wI 128 (ws.getD 1 0))

/-- The place of the computed `z` in the cell `i`: the sixteenth `j`, a bit more, and the error. -/
def zIV (i j : ℕ) : IV := ⟨(2 * j - 16) * 2 ^ 124 - 2 ^ 114, (2 * j - 14) * 2 ^ 124 + 2 ^ 114, zW i * 2 ^ 75⟩

/-- The check on the sixteenth `j` of the cell `i`; `o` as in `zmRow`. -/
def zmE (b : Bool) (i o j e : ℕ) : Bool :=
  wordsOK 128 (zmRow i o) ((zmRow i o).map (wz 128)) && Nat.beq (zmRow i o).length 16 &&
    match zmI b (zmRow i o) (zIV i j) with
    | some r => Nat.ble r.e e && decide (4 * ((mg r.lo r.hi + r.e : ℕ) : ℤ) ≤ wz 128 ((zmRow i o).getD 0 0)) && decide (wz 128 ((zmRow i o).getD 0 0) ≤ 2 ^ 129)
    | none => false

theorem zmE_ok {b : Bool} {i o j e : ℕ} (H : zmE b i o j e = true) {z : Binary64} {Z : ℝ} (h : (zIV i j).Good 128 z Z) :
    Fin64 (zmD b ((zmRow i o).map dw) z).1 ∧ Fin64 (zmD b ((zmRow i o).map dw) z).2 ∧
      |val (zmD b ((zmRow i o).map dw) z).2| ≤ 1 / 2 ^ 53 * |val (zmD b ((zmRow i o).map dw) z).1 + val (zmD b ((zmRow i o).map dw) z).2| + 1 / 2 ^ 1000 ∧
      |val (zmD b ((zmRow i o).map dw) z).1 + val (zmD b ((zmRow i o).map dw) z).2 - rv 1 (zmRow i o) Z| ≤ e / 2 ^ 128 ∧ 0 ≤ rv 1 (zmRow i o) Z := by
  simp only [zmE, Bool.and_eq_true] at H
  obtain ⟨⟨hw, hl⟩, H⟩ := H
  have hl := Nat.eq_of_beq_eq_true hl
  obtain ⟨a, c, l, hr⟩ : ∃ a c l, zmRow i o = a :: c :: l := by
    rcases hh : zmRow i o with _ | ⟨a, _ | ⟨c, l⟩⟩
    · rw [hh] at hl; simp at hl
    · rw [hh] at hl; simp at hl
    · exact ⟨a, c, l, rfl⟩
  rw [hr] at hw H ⊢
  split at H
  case h_2 => simp at H
  rename_i r hI
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have h1 := Nat.le_of_ble_eq_true h1
  simp only [List.map_cons, wordsOK, Bool.and_eq_true] at hw
  obtain ⟨fa, -⟩ := of_decodes hw.1
  simp only [zmI, List.drop_succ_cons, List.drop_zero, List.getD_cons_succ, List.getD_cons_zero, Option.bind_eq_some_iff] at hI
  obtain ⟨t, t1, t2⟩ := hI
  have g := maI_ok (by norm_num) t2 h (horI_good (by norm_num) t1 (goodL_of hw.2.2) h) (wI_good hw.2.1)
  rw [pvR_words] at g
  simp only [zmD, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
  set v := maD b z (horD b (l.map dw) z) (dw c)
  set X := val (dw c) + rv 0 l Z * Z
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have va : val (dw a) * 2 ^ 128 = (wz 128 a : ℤ) := by
    exact le_antisymm (wI_good hw.1).hi (wI_good hw.1).lo
  have h2 : 4 * ((mg r.lo r.hi : ℕ) : ℝ) + 4 * (r.e : ℝ) ≤ val (dw a) * 2 ^ 128 := by
    rw [va]; have := (Int.cast_le (R := ℝ)).2 h2; push_cast at this; linarith only [this]
  have h3 : val (dw a) * 2 ^ 128 ≤ 2 * 2 ^ 128 := by
    rw [va]; have := (Int.cast_le (R := ℝ)).2 h3; push_cast at this; linarith only [this]
  have mX : |X| * 2 ^ 128 ≤ (mg r.lo r.hi : ℕ) := by
    rw [show |X| * 2 ^ 128 = |X * 2 ^ 128| by rw [abs_mul, abs_of_pos p]]
    unfold mg
    rw [abs_le]
    have a1 : -((max r.lo.natAbs r.hi.natAbs : ℕ) : ℝ) ≤ r.lo := by exact_mod_cast (show -((max r.lo.natAbs r.hi.natAbs : ℕ) : ℤ) ≤ r.lo by omega)
    have a2 : (r.hi : ℝ) ≤ ((max r.lo.natAbs r.hi.natAbs : ℕ) : ℝ) := by
      have := (Int.cast_le (R := ℝ)).2 (show r.hi ≤ ((max r.lo.natAbs r.hi.natAbs : ℕ) : ℤ) by omega)
      rwa [Int.cast_natCast] at this
    exact ⟨a1.trans g.lo, g.hi.trans a2⟩
  have mv : |val v| * 2 ^ 128 ≤ (mg r.lo r.hi : ℕ) + (r.e : ℝ) := by
    have := mul_le_mul_of_nonneg_right (abs_add_le (val v - X) X) p.le
    rw [sub_add_cancel, add_mul] at this
    linarith only [this, g.e, mX]
  have a0 : 0 ≤ val (dw a) := by
    refine le_of_mul_le_mul_right (a := 2 ^ 128) ?_ p
    have := mul_nonneg (abs_nonneg (val v)) p.le
    rw [zero_mul]; linarith only [this, mv, h2]
  have b1 : |val v| ≤ |val (dw a)| := by
    refine le_of_mul_le_mul_right (a := 2 ^ 128) ?_ p
    rw [abs_of_nonneg a0]
    have := mul_nonneg (abs_nonneg (val v)) p.le
    linarith only [this, mv, h2]
  have a2 : val (dw a) ≤ 2 := le_of_mul_le_mul_right h3 p
  have b2 : |val (dw a)| ≤ 2 ^ 900 := by rw [abs_of_nonneg a0]; exact a2.trans (by norm_num)
  obtain ⟨f1, f2, s, u⟩ := Mathri.Special.F64.wp_f2s (a := dw a) (c := v) fa g.fin b2 b1
  change Fin64 (fastD (dw a) v).1 at f1
  change Fin64 (fastD (dw a) v).2 at f2
  change val (fastD (dw a) v).1 + val (fastD (dw a) v).2 = _ at s
  change |val (fastD (dw a) v).2| ≤ _ at u
  have rX : rv 1 (a :: c :: l) Z = val (dw a) + X := by show val (dw a) + val (dw c) + Z * rv 0 l Z = _; ring
  refine ⟨f1, f2, by rw [s]; exact u, ?_, ?_⟩
  · rw [s, le_div_iff₀ p, rX,
      show val (dw a) + val v - (val (dw a) + X) = val v - X by ring]
    exact g.e.trans (by exact_mod_cast h1)
  · rw [rX]
    have e0 : (0 : ℝ) ≤ r.e := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right (a := 2 ^ 128) ?_ p
    have k := neg_abs_le X
    have k' := mul_le_mul_of_nonneg_right k p.le
    have k0 : 0 ≤ |X| * 2 ^ 128 := by positivity
    rw [zero_mul]; linarith only [k', k0, mX, h2, e0]

theorem zmE_nn {b : Bool} {i o j e : ℕ} (H : zmE b i o j e = true) {z : Binary64} {Z : ℝ} (h : (zIV i j).Good 128 z Z) : 0 ≤ rv 1 (zmRow i o) Z :=
  (zmE_ok H h).2.2.2.2

/-- The pair for a positive `X` that the row is for. -/
theorem zmE_rb {b : Bool} {i o j e : ℕ} (H : zmE b i o j e = true) {z : Binary64} {Z : ℝ} (h : (zIV i j).Good 128 z Z) {X d ε : ℝ} (X0 : 0 < X)
    (hd : |rv 1 (zmRow i o) Z - X| ≤ d) (he : e / 2 ^ 128 + d ≤ ε * X) (e1 : ε ≤ 1 / 2 ^ 24) : Rb (zmD b ((zmRow i o).map dw) z) X ε (1 / 2 ^ 280) := by
  obtain ⟨f1, f2, u, v, -⟩ := zmE_ok H h
  have s0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 280 := by norm_num
  have p0 : (0 : ℝ) < 1 / 2 ^ 280 := by positivity
  have k := tri2 v hd
  rw [sub_add_sub_cancel] at k
  have k1 := k.trans he
  have k2 := mul_le_mul_of_nonneg_right e1 X0.le
  have aX := abs_of_pos X0
  have k3 := tri2 k1 aX.le
  rw [sub_add_cancel] at k3
  have k4 := tri2 k3 ((abs_neg _).le.trans u)
  rw [add_neg_cancel_right] at k4
  refine ⟨f1, f2, ?_, ?_, ?_⟩ <;> rw [aX] <;> linarith only [k1, k2, k3, k4, u, X0, s0, p0]

end Mathri.Special.BesselN.F64
