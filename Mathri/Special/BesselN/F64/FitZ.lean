/-
The rows of the table of the two functions of `Z = (x² - n²)/(x² + n²)` against Langer's variable (`zmOK_spec`): with `Z = σ·K(σ)`, `z` the place
of `Z` in the cell `i` and `κ` near `2^(1/3)`, the first half of the row is `H = κ·(1 - Z)/(2K)` and the second half is `φ`, `φ² = κ²·S`, both to
within a bound. Everything is expanded over a cell of `σ`, `N` coefficients and an error (`Ta`), and the differences are bounded on tiles.
-/
module

public import Mathri.Special.BesselN.TayLine
public import Mathri.Special.BesselN.F64.BorderCell
public import Mathri.Special.BesselN.F64.ProgData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta
open Border (kk)

/-- `⌊2^100·2^(1/3)⌋`. -/
def kap : ℤ := 1597139675139416931391658226011

/-- The words of the cell `i`: `H` from 0 on, `φ` from 16 on. -/
def zmRow (i o : ℕ) : List ℕ := ((ProgData.Zm.drop (32 * i + o)).take 16).map BitVec.toNat

/-- `Z'`. -/
noncomputable def kk₁ (σ : ℝ) : ℝ := ev1 σ (deriv (0 :: TransData.kZ)) / 2 ^ 100

/-- The place of `Z` in the cell `i`; the scale is that of the program. -/
noncomputable def zPl (i : ℕ) (σ : ℝ) : ℝ := (σ * kk σ - (286 * i - 1097) / 2048) * (8062388144103825 / 2 ^ 49)

/-- `|T| ≤ e` on tiles of `[0, 1]` with the edges `E/999`. -/
def tileOK (T : Ta) (e : ℕ) (E : List ℤ) : Bool := T.frc fun F => forceZ (e - F.e) fun B => tiles 999 F.p B 0 999 E

theorem tile_ok {P : ℕ} {T : Ta} {y v : ℝ} (h : TIn P T y v) {e : ℕ} {E : List ℤ} (H : tileOK T e E = true) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    |2 ^ P * v| ≤ e := by
  rw [tileOK, Ta.frc_eq, forceZ_eq] at H
  have t := tiles_spec H (by norm_num) (x := y) (by push_cast; linarith only [y0]) (by push_cast; linarith only [y1])
  rw [TIn, ev1_eq] at h
  have q := abs_add_le (2 ^ P * v - ev T.p y) (ev T.p y)
  rw [sub_add_cancel] at q
  push_cast at t
  linarith only [q, h, t]

/-- The check on `σ ∈ [l, h]/2^20`. -/
def zmOK (i eH eP : ℕ) (l h : ℤ) (EH EP : List ℤ) : Bool :=
  decide (l < h) && decide (l.natAbs + (h - l).natAbs ≤ 2 ^ 20) && force ((zmRow i 0).map (wz 128)) fun W => force ((zmRow i 16).map (wz 128)) fun W' =>
    wordsOK 128 (zmRow i 0) W && wordsOK 128 (zmRow i 16) W' &&
    force [l * 2 ^ 80, (h - l) * 2 ^ 80] fun s => (Ta.line 20 l (h - l) 26 TransData.kZ).frc fun K => (Ta.line 20 l (h - l) 26 (deriv (0 :: TransData.kZ))).frc fun K₁ =>
      (Ta.mul 100 26 ⟨s, 0⟩ K).frc fun Z => (Ta.mul 100 26 (Z.sub (Ta.con 100 (286 * i - 1097) 2048)) (Ta.con 100 8062388144103825 (2 ^ 49))).frc fun z =>
        tileOK ((Ta.mul 100 26 (Ta.ev 100 26 z (mrg 1 W)) (K.smul 2)).sub
            ((Ta.mul 100 26 (Ta.con 100 kap (2 ^ 100)) ((Ta.con 100 1 1).sub Z)).smul (2 ^ 28))) eH EH &&
          (Ta.ev 100 26 z (mrg 1 W')).frc fun p =>
            tileOK ((Ta.mul 100 26 (Ta.mul 100 26 p p) ((Ta.con 100 1 1).sub (Ta.mul 100 26 Z Z))).sub
              ((Ta.mul 100 26 (Ta.mul 100 26 (Ta.con 100 kap (2 ^ 100)) (Ta.con 100 kap (2 ^ 100))) K₁).smul (2 ^ 56))) eP EP

theorem zmOK_spec {i eH eP : ℕ} {l h : ℤ} {EH EP : List ℤ} (H : zmOK i eH eP l h EH EP = true) {σ : ℝ} (h0 : (l : ℝ) / 2 ^ 20 ≤ σ) (h1 : σ ≤ (h : ℝ) / 2 ^ 20) :
    |rv 1 (zmRow i 0) (zPl i σ) * (2 * kk σ) - kap / 2 ^ 100 * (1 - σ * kk σ)| ≤ (eH : ℝ) / 2 ^ 128 ∧
      |rv 1 (zmRow i 16) (zPl i σ) ^ 2 * (1 - (σ * kk σ) ^ 2) - (kap / 2 ^ 100) ^ 2 * kk₁ σ| ≤ (eP : ℝ) / 2 ^ 156 := by
  simp only [zmOK, force_eq, Ta.frc_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨hl, b1⟩, ⟨hw, hw'⟩, H, H'⟩ := H
  have d0 : (0 : ℝ) < h - l := by have : (l : ℝ) < h := by exact_mod_cast hl
                                  linarith only [this]
  rw [div_le_iff₀ (by positivity)] at h0
  rw [le_div_iff₀ (by positivity)] at h1
  obtain ⟨y, hy⟩ : ∃ y, y = (σ * 2 ^ 20 - l) / (h - l) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith only [h0]) d0.le
  have y1 : y ≤ 1 := by rw [hy, div_le_one d0]; linarith only [h1]
  have ew : σ * 2 ^ 20 = l + (h - l) * y := by rw [hy]; field_simp; ring
  have S := TIn.pt 100 (l * 2 ^ 80) ((h - l) * 2 ^ 80) y
  rw [show (((l * 2 ^ 80 : ℤ) : ℝ) + ((h - l) * 2 ^ 80 : ℤ) * y) / 2 ^ 100 = σ by push_cast; linear_combination (-(1 / 2 ^ 20 : ℝ)) * ew] at S
  have eσ : ((l : ℝ) + ((h - l : ℤ) : ℝ) * y) / 2 ^ 20 = σ := by push_cast; linear_combination (-(1 / 2 ^ 20 : ℝ)) * ew
  have K := TIn.line 100 b1 26 y0 y1 TransData.kZ
  have K₁ := TIn.line 100 b1 26 y0 y1 (deriv (0 :: TransData.kZ))
  rw [eσ] at K K₁
  rw [← ev1_eq] at K₁
  change TIn 100 _ y (kk σ) at K
  change TIn 100 _ y (kk₁ σ) at K₁
  have Z := S.mul 26 y0 y1 K
  have C1 := TIn.con 100 1 (b := 1) one_pos y
  have Ck := TIn.con 100 kap (b := 2 ^ 100) (by positivity) y
  have z := (Z.sub (TIn.con 100 (286 * i - 1097) (b := 2048) (by norm_num) y)).mul 26 y0 y1 (TIn.con 100 8062388144103825 (b := 2 ^ 49) (by positivity) y)
  push_cast at C1 Ck z
  rw [div_one] at C1
  have e : zPl i σ = (σ * kk σ - (286 * i - 1097) / 2048) * (8062388144103825 / 562949953421312) := by rw [zPl]; norm_num
  rw [← e] at z
  have h := z.ev 26 y0 y1 (mrg 1 ((zmRow i 0).map (wz 128)))
  have p := z.ev 26 y0 y1 (mrg 1 ((zmRow i 16).map (wz 128)))
  rw [ev1_eq, mrg_ev 1 hw] at h
  rw [ev1_eq, mrg_ev 1 hw'] at p
  have F := tile_ok ((h.mul 26 y0 y1 (K.smul 2)).sub ((Ck.mul 26 y0 y1 (C1.sub Z)).smul (2 ^ 28))) H y0 y1
  have G := tile_ok (((p.mul 26 y0 y1 p).mul 26 y0 y1 (C1.sub (Z.mul 26 y0 y1 Z))).sub (((Ck.mul 26 y0 y1 Ck).mul 26 y0 y1 K₁).smul (2 ^ 56))) H' y0 y1
  constructor
  · rw [le_div_iff₀ (by positivity), show ∀ a : ℝ, |a| * 2 ^ 128 = |2 ^ 128 * a| from fun a => by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), mul_comm]]
    refine (le_of_eq (congrArg _ ?_)).trans F
    push_cast; ring
  · rw [le_div_iff₀ (by positivity), show ∀ a : ℝ, |a| * 2 ^ 156 = |2 ^ 156 * a| from fun a => by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 156), mul_comm]]
    refine (le_of_eq (congrArg _ ?_)).trans G
    push_cast; ring

end Mathri.Special.BesselN.F64
