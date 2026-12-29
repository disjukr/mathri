/-
What the certificates `TrnJ0Cert`, …, `TrnY7Cert` say of the tables of the transition region (`cells`): the program's polynomial is within
`5000/2^40·(|p| + 2·|v|/q)` of the `p = pT` of `Mathri.Special.BesselN.trans_j`, `trans_y`, less the reserve `3/2^41`. `J_n` has two of
their cells in each of the program's, `Y_n` one.
-/
module

public import Mathri.Special.BesselN.F32.TrnCell
public import Mathri.Special.BesselN.F32.TrnEval
public import Mathri.Special.BesselN.TransRelJ
public import Mathri.Special.BesselN.TransRelY
import all Mathri.Special.BesselN.TransRelJ
import all Mathri.Special.BesselN.TransRelY
import Mathri.Special.BesselN.F32.TrnJ0Cert
import Mathri.Special.BesselN.F32.TrnJ1Cert
import Mathri.Special.BesselN.F32.TrnJ2Cert
import Mathri.Special.BesselN.F32.TrnJ3Cert
import Mathri.Special.BesselN.F32.TrnJ4Cert
import Mathri.Special.BesselN.F32.TrnJ5Cert
import Mathri.Special.BesselN.F32.TrnJ6Cert
import Mathri.Special.BesselN.F32.TrnJ7Cert
import Mathri.Special.BesselN.F32.TrnY0Cert
import Mathri.Special.BesselN.F32.TrnY1Cert
import Mathri.Special.BesselN.F32.TrnY2Cert
import Mathri.Special.BesselN.F32.TrnY3Cert
import Mathri.Special.BesselN.F32.TrnY4Cert
import Mathri.Special.BesselN.F32.TrnY5Cert
import Mathri.Special.BesselN.F32.TrnY6Cert
import Mathri.Special.BesselN.F32.TrnY7Cert

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The table. -/
def tT (y : Bool) : List (BitVec 64) := if y then TrnData.NY else TrnData.NJ

/-- The cells of `trans_y`, `trans_j`. -/
def zT (y : Bool) (c : ℕ) : List (List ℤ) := if y then tY c else tJ c

/-- The scale of the cells and its shift. -/
noncomputable def cA (y : Bool) : ℝ := if y then 10 / 9 else 5 / 9
noncomputable def cB (y : Bool) : ℝ := if y then 579 / 250 else 227 / 250

theorem len_ok (y : Bool) : (tT y).length = 64 * nC y := by cases y <;> decide +kernel

/-- The polynomial of the cell `i` at `d`, `u` against `pT` at `S`. -/
def CellP (y : Bool) (i : ℕ) (d q u S : ℝ) : Prop :=
  ∃ c : ℕ, c < 8 ∧ (1125 * (c : ℝ) - 3168) / 1250 ≤ S ∧ S ≤ (1125 * (c : ℝ) - 2043) / 1250 ∧ ∃ j : ℝ, 0 ≤ j ∧ j ≤ 100 ∧ j ≤ 2 / q ∧
    |tv d u (rows9 (cw64 (tT y) i)) - pT (1125 * c - 3168) (zT y c) q S| + 3 / 2 ^ 41 ≤
      5000 / 2 ^ 40 * (|pT (1125 * c - 3168) (zT y c) q S| + j * |pV (1125 * c - 3168) (zT y c) q S|)

/-- The words of the cell `i` and its polynomial, `S = (i + d - B)/A`. -/
def CellsP (y : Bool) (i : ℕ) : Prop :=
  ((∀ w ∈ rows9 (cw64 (tT y) i), ∀ c ∈ RiemannZeta.fls w, Fin64 c) ∧ absS (rows9 (cw64 (tT y) i)) ≤ 14) ∧
    ∀ d q u S : ℝ, |d| ≤ 1 / 2 → 0 < q → q ≤ 4 / 25 → |u| ≤ 1 → |u - (2 * (25 / 4 * q) - 1)| ≤ 1 / 2 ^ 33 → cA y * S + cB y = i + d →
      CellP y i d q u S

theorem cells (y : Bool) {i : ℕ} (hi : i < nC y) : CellsP y i := by
  have gen : ∀ {n m B : ℕ} {l k : ℤ} {c : ℕ} {G : List (List (ℤ × ℤ))}, c < 8 →
      tCellOK n m l k (1125 * c - 3168) (zT y c) (cw64 (tT y) i) B G = true → ∀ d q u S : ℝ, |d| ≤ 1 / 2 → 0 < q → q ≤ 4 / 25 → |u| ≤ 1 →
      |u - (2 * (25 / 4 * q) - 1)| ≤ 1 / 2 ^ 33 → (1125 * (c : ℝ) - 3168) / 1250 ≤ S → S ≤ (1125 * (c : ℝ) - 2043) / 1250 →
      d = (l + k * ((1250 * S - (1125 * c - 3168)) / 1125)) / 2 → CellP y i d q u S := by
    intro n m B l k c G hc h d q u S hd hq hq1 hu hu' s0 s1 e
    have ea : aS (1125 * c - 3168) S = (1250 * S - (1125 * c - 3168)) / 1125 := by rw [aS]; push_cast; ring
    rw [← ea] at e
    obtain ⟨j, j0, j1, j2, r⟩ := (tCellOK_spec h).2 (aS (1125 * c - 3168) S) (25 / 4 * q) u (by rw [ea]; linarith only [s0]) (by rw [ea]; linarith only [s1])
      (by positivity) (by linarith only [hq1]) (by rw [← e]; exact hd) hu hu'
    rw [← e] at r
    exact ⟨c, hc, s0, s1, j, j0, j1, j2.trans (le_of_eq (by field_simp; norm_num)), r⟩
  cases y
  · replace hi : i < 4 := hi
    have two : ∀ {n m B n' m' B' : ℕ} {L L' : ℤ} {Z Z' : List (List ℤ)} {ws ws' : List ℕ} {G G' : List (List (ℤ × ℤ))},
        tCellOK n m (-1) 1 L Z ws B G = true → tCellOK n' m' 0 1 L' Z' ws' B' G' = true → L = 1125 * (2 * i : ℕ) - 3168 → L' = 1125 * (2 * i + 1 : ℕ) - 3168 →
        Z = zT false (2 * i) → Z' = zT false (2 * i + 1) → ws = cw64 (tT false) i → ws' = ws → CellsP false i := by
      intro n m B n' m' B' L L' Z Z' ws ws' G G' h1 h2 e1 e2 e3 e4 e5 e6
      subst e6
      subst e5
      rw [e1, e3] at h1
      rw [e2, e4] at h2
      have i1 : 2 * i < 8 := by clear * - hi; omega
      have i2 : 2 * i + 1 < 8 := by clear * - hi; omega
      clear e1 e2 e3 e4
      exact And.intro (tCellOK_spec h1).1 fun d q u S hd hq hq1 hu hu' (e : cA false * S + cB false = i + d) => by
        rw [show cA false = 5 / 9 from rfl, show cB false = 227 / 250 from rfl] at e
        obtain ⟨d1, d2⟩ := abs_le.1 hd
        rcases le_total d 0 with d0 | d0
        · exact gen i1 h1 d q u S hd hq hq1 hu hu' (by push_cast; linarith only [e, d1]) (by push_cast; linarith only [e, d0])
            (by push_cast; linarith only [e])
        · exact gen i2 h2 d q u S hd hq hq1 hu hu' (by push_cast; linarith only [e, d0]) (by push_cast; linarith only [e, d2])
            (by push_cast; linarith only [e])
    interval_cases i
    · exact two TrnJ0Cert.ok TrnJ1Cert.ok (by norm_num) (by norm_num) rfl rfl rfl rfl
    · exact two TrnJ2Cert.ok TrnJ3Cert.ok (by norm_num) (by norm_num) rfl rfl rfl rfl
    · exact two TrnJ4Cert.ok TrnJ5Cert.ok (by norm_num) (by norm_num) rfl rfl rfl rfl
    · exact two TrnJ6Cert.ok TrnJ7Cert.ok (by norm_num) (by norm_num) rfl rfl rfl rfl
  · replace hi : i < 8 := hi
    have one : ∀ {n m B : ℕ} {L : ℤ} {Z : List (List ℤ)} {ws : List ℕ} {G : List (List (ℤ × ℤ))}, tCellOK n m (-1) 2 L Z ws B G = true →
        L = 1125 * (i : ℕ) - 3168 → Z = zT true i → ws = cw64 (tT true) i → CellsP true i := by
      intro n m B L Z ws G h e1 e2 e3
      subst e3 e2 e1
      exact And.intro (tCellOK_spec h).1 fun d q u S hd hq hq1 hu hu' (e : cA true * S + cB true = i + d) => by
        rw [show cA true = 10 / 9 from rfl, show cB true = 579 / 250 from rfl] at e
        obtain ⟨d1, d2⟩ := abs_le.1 hd
        exact gen hi h d q u S hd hq hq1 hu hu' (by linarith only [e, d1]) (by linarith only [e, d2]) (by push_cast; linarith only [e])
    interval_cases i
    · exact one TrnY0Cert.ok (by norm_num) rfl rfl
    · exact one TrnY1Cert.ok (by norm_num) rfl rfl
    · exact one TrnY2Cert.ok (by norm_num) rfl rfl
    · exact one TrnY3Cert.ok (by norm_num) rfl rfl
    · exact one TrnY4Cert.ok (by norm_num) rfl rfl
    · exact one TrnY5Cert.ok (by norm_num) rfl rfl
    · exact one TrnY6Cert.ok (by norm_num) rfl rfl
    · exact one TrnY7Cert.ok (by norm_num) rfl rfl

end Mathri.Special.BesselN.F32
