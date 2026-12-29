/-
The kernel check of a row (`rowOK`): `J_n` and `Y_n`, `n ≥ 2`, for `y = x² ≤ Y`, by the polynomials `G` and `H` of
`t = 2y/Y - 1` with binary64 coefficients, near `g` and `-h/π` of `Mathri.Special.BesselN.F32.RowsTay`. On each cell of
`w = y/Y` constants bound `g`, `e` and the errors of `G` and `H`, and the errors of the evaluation are within what the Wronskian
allows, in units of `1/(x^n·max(|g|, |e|))` for `Y_n` (`RowAt`).
-/
module

public import Mathri.Special.BesselN.F32.RowsTay
public import Mathri.Special.BesselN.F32.RowsPack
public import Mathri.Special.RiemannZeta.F32.Row
import Mathri.Real.PiBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselK Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `Σ i·|c_i|`. -/
def dl : List ℤ → ℕ
  | [] => 0
  | _ :: p => Nat.add (l1 p) (dl p)

theorem dl_spec : ∀ (p : List ℤ) {t s : ℝ}, |t| ≤ 1 → |s| ≤ 1 → |ev p t - ev p s| ≤ |t - s| * dl p
  | [], t, s, _, _ => by simp [ev, dl]
  | a :: p, t, s, ht, hs => by
    have h1 := dl_spec p ht hs
    have h2 := ev_le_l1 p ht
    have e : ((dl (a :: p) : ℕ) : ℝ) = l1 p + dl p := by rw [dl]; exact Nat.cast_add _ _
    rw [ev, ev, e, show a + t * ev p t - (a + s * ev p s) = (t - s) * ev p t + s * (ev p t - ev p s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      ((mul_le_of_le_one_left (abs_nonneg _) hs).trans h1)

/-! ## The check -/

/-- A cell of `w`, `2·v` units of `2^-s` long: `g` within `rg` of `cg`, `e` within `re` of `ce`, the errors `a` and `b`. -/
structure Cl where
  v : ℕ
  cg : ℤ
  rg : ℕ
  ce : ℤ
  re : ℕ
  a : ℕ
  b : ℕ

/-- A row: the end `Y`, the unit `2^-P`, the terms `N` of the series, the units of the cells, `2^h` above the
coefficients of `supK`, `h` near `ck` for `w ≤ v0/2^(s - 1)`. -/
structure RowC where
  Y : ℕ
  P : ℕ
  N : ℕ
  s : ℕ
  h : ℕ
  S1 : ℕ
  Sa : ℕ
  Sb : ℕ
  v0 : ℕ
  ck : ℕ
  rk : ℕ
  bk : ℕ
  C : List Cl

/-- `π·2^64`, rounded. -/
def pz : ℕ := 57952155664616982739

/-- The errors, in units of `2^-P`; `dH` in units of `2^-(P + 64)`. -/
structure Er where
  dA : ℕ
  dE : ℕ
  dH : ℕ
  rG : ℕ
  rH : ℕ

/-- The inequalities of a cell from `lo` to `hi`. -/
def numOK (n P s yY : ℕ) (E : Er) (hi cg rg ce re a b : ℕ) : Bool :=
  forceN (cg + (rg + E.dA)) fun mg => forceN (max mg (ce + (re + E.dE))) fun m => forceN (a + E.dA + E.rG) fun al =>
    decide (2 ^ 27 * (al + (mg + al) / 2 ^ 46 + 1) ≤ (cg - (rg + E.dA)) + (ce - (re + E.dE))) &&
    decide (2 ^ 27 * (3 * max (hi ^ n * yY) (2 ^ (s * n)) * (m * (al + 17 * (mg + al) / 2 ^ 36 + 1)) +
      2 ^ (s * n) * (m * ((b + E.dH) / 2 ^ 65 + 1) + (11 * (m * E.rH) / 7 + 1))) ≤ 2 ^ (2 * P) * 2 ^ (s * n))

def cellOK (n P s H S1 Sa Sb yY : ℕ) (E : Er) (A Ep dG dH : Pk) (lo : ℕ) (c : Cl) : Bool :=
  forceZ (c.cg * 2 ^ S1) fun cg => forceZ (c.ce * 2 ^ S1) fun ce => forceN (c.rg * 2 ^ S1) fun rg =>
    forceN (c.re * 2 ^ S1) fun re => forceN (c.a * 2 ^ Sa) fun a => forceN (c.b * 2 ^ Sb) fun b =>
    forceN (lo + c.v) fun u => forceZ (u + c.v * (2 * H : ℕ)) fun m =>
    decide (0 < c.v) && decide (u + c.v ≤ 2 ^ s) && supK H m A cg rg && supK H m Ep ce re && supK H m dG 0 a && supK H m dH 0 b &&
      numOK n P s yY E (u + c.v) cg.natAbs rg ce.natAbs re a b

def cellsOK (f : ℕ → Cl → Bool) (s : ℕ) : ℕ → List Cl → Bool
  | lo, [] => decide (lo = 2 ^ s)
  | lo, c :: C => f lo c && forceN (lo + 2 * c.v) fun h => cellsOK f s h C

/-- **The check** of the row of order `n` with the words `gw` and `hw`. -/
def rowOK (n : ℕ) (R : RowC) (gw hw : List ℕ) : Bool :=
  forceNs gw fun gw => forceNs hw fun hw => force (gw.map (wz R.P)) fun iG => force (hw.map (wz R.P)) fun iH =>
  wordsOK R.P gw iG && wordsOK R.P hw iH && decide (R.P ≤ 900) && decide (1 ≤ n) && decide (0 < R.Y) &&
  decide (l1 iG ≤ 2 ^ (R.P + 100)) && decide (l1 iH ≤ 2 ^ (R.P + 100)) && decide (2 ^ R.P ≤ l1 iH) && decide (R.Y ^ n ≤ 2 ^ 200) &&
  tOK R.P R.Y n R.N && tOK R.P R.Y (n + 1) R.N &&
  force (serA R.P R.Y n R.N) fun A => force (serA R.P R.Y (n + 1) R.N) fun A1 =>
  force (add (smul n A) (0 :: smul (-R.Y) A1)) fun Ep => force (serK R.P R.Y n R.N) fun K =>
  force (add (comp 0 (-1) 2 iG) (smul (-1) A)) fun dG => force (add (smul pz (comp 0 (-1) 2 iH)) K) fun dH =>
  forceN (errK R.P R.Y n R.N) fun eK => forceN (l1 iH) fun lH =>
  forceN (4 * l1 iG / 2 ^ 48 + 6 * dl iG / 2 ^ 53 + 3) fun rG => forceN (8 * lH / 2 ^ 48 + 6 * dl iH / 2 ^ 53 + 3) fun rH =>
  forceN (R.Y ^ n) fun yY => forceN (2 ^ R.h) fun H =>
  withPk R.s H A fun A => withPk R.s H Ep fun Ep => withPk R.s H dG fun dG => withPk R.s H dH fun dH => withPk R.s H K fun K =>
  cellsOK (cellOK n R.P R.s H R.S1 R.Sa R.Sb yY ⟨R.N + 1, (n + R.Y) * (R.N + 1), lH + eK, rG, rH⟩ A Ep dG dH) R.s 0 R.C &&
  decide (0 < R.v0) && decide (R.v0 + R.v0 ≤ 2 ^ R.s) && supK H (R.v0 + R.v0 * (2 * H : ℕ)) K R.ck R.rk && decide (2 ^ R.s ≤ 2 * R.v0 * 2 ^ 20) && decide (R.rk + eK + 2 * 2 ^ (R.P + 64) ≤ R.ck) &&
  supK H (R.v0 + R.v0 * (2 * H : ℕ)) dH 0 R.bk && decide (R.rk + eK + 8 * (R.bk + (lH + eK)) ≤ R.ck) &&
    decide (R.rk + eK + 8 * (rH * 2 ^ 64) ≤ R.ck)

/-- The words of `G` and of `H` in the row `i` of the table. -/
def gwT (T : List (BitVec 64)) (i : ℕ) : List ℕ := (List.range 15).map fun k => (T.getD (36 * i + k) 0).toNat

def hwT (T : List (BitVec 64)) (i : ℕ) : List ℕ := (List.range 21).map fun k => (T.getD (36 * i + (k + 15)) 0).toNat

/-- `w` is `2/Y` rounded down, and `n² + max(64, (100·n⁴)^(1/3)) ≤ Y`. -/
def scOK (n Y w : ℕ) : Bool :=
  forceZ (wz 100 w) fun z => decodes w (mkRat z (2 ^ 100)) && decide (z * Y ≤ 2 ^ 101) && decide (2 ^ 101 ≤ z * Y + 2 ^ 48) &&
    decide (n ^ 2 + 64 ≤ Y) && decide (Y ≤ 400) && decide (100 * n ^ 4 * (2 ^ 40 + 1) ≤ (Y - n ^ 2) ^ 3 * 2 ^ 40)

/-! ## What it says -/

/-- The row at `y`: `α` is the error of the computed `G`, `β` that of `π·H`, `ρ` the one of the evaluation of `H`. -/
structure RowAt (n : ℕ) (gs hs : List Binary64) (t y : ℝ) (Mg M α β ρ Z : ℝ) : Prop where
  g : |gR n y| ≤ Mg
  gM : Mg ≤ M
  e : |eR n y| ≤ M
  a : ∀ t', |t'| ≤ 1 → |t' - t| ≤ 6 / 2 ^ 53 → |pvF gs t' - gR n y| + 4 / 2 ^ 48 * absF gs + 1 / 2 ^ 900 ≤ α
  b : |Real.pi * pvF hs t + hR n y| ≤ β
  r : ∀ t', |t'| ≤ 1 → |t' - t| ≤ 6 / 2 ^ 53 → |pvF hs t' - pvF hs t| + 8 / 2 ^ 48 * absF hs + 1 / 2 ^ 900 ≤ ρ
  Z1 : 1 ≤ Z
  Zy : y ^ n ≤ Z
  J : 2 ^ 27 * (α + (Mg + α) / 2 ^ 46) ≤ |gR n y| + |eR n y|
  Y : 2 ^ 27 * (3 * Z * (M * (α + 17 * (Mg + α) / 2 ^ 36)) + (M * β / 2 + 11 / 7 * (M * ρ))) ≤ 1

/-- The row close to 0. -/
structure RowZ (n : ℕ) (hs : List Binary64) (t y : ℝ) : Prop where
  h : 2 ≤ hR n y
  b : |Real.pi * pvF hs t + hR n y| ≤ hR n y / 8
  r : ∀ t', |t'| ≤ 1 → |t' - t| ≤ 6 / 2 ^ 53 → |pvF hs t' - pvF hs t| + 8 / 2 ^ 48 * absF hs + 1 / 2 ^ 900 ≤ hR n y / 8

theorem cells_spec {f : ℕ → Cl → Bool} {s : ℕ} {w : ℝ} (w1 : w ≤ 1) : ∀ (C : List Cl) (lo : ℕ), cellsOK f s lo C = true →
    (lo : ℝ) ≤ 2 ^ s * w → ((lo : ℝ) < 2 ^ s * w ∨ lo < 2 ^ s) → ∃ l c, f l c = true ∧ (l : ℝ) ≤ 2 ^ s * w ∧ 2 ^ s * w ≤ l + 2 * c.v
  | [], lo, h, _, h2 => by
    rw [cellsOK, decide_eq_true_eq] at h
    have : (2 : ℝ) ^ s * w ≤ 2 ^ s := mul_le_of_le_one_right (by positivity) w1
    rcases h2 with h2 | h2
    · rw [h] at h2; push_cast at h2; exact absurd this (not_le.2 h2)
    · exact absurd h h2.ne
  | c :: C, lo, h, h1, _ => by
    rw [cellsOK, forceN_eq, Bool.and_eq_true] at h
    rcases le_or_gt (2 ^ s * w) (lo + 2 * c.v) with k | k
    · exact ⟨lo, c, h.1, h1, k⟩
    · exact cells_spec w1 C _ h.2 (by push_cast; exact k.le) (.inl (by push_cast; exact k))


end Mathri.Special.BesselN.F32
