/-
The rows of the table of Airy's functions against `aJ` and `aY` (`airOK_spec`): the row `i`, whose cell has the center `p/64`, is within `e/2^128` of
`isp/2^90·a(t)` at `t = p/64 + w`, where `isp/2^90` is `1/√π` rounded down. Both are expanded over the cell, `N` coefficients and an error (`Ta`), and
the difference is bounded on tiles.
-/
module

public import Mathri.Special.BesselN.Tay
public import Mathri.Special.BesselN.F64.Fit
public import Mathri.Special.BesselN.F64.ProgData
public import Mathri.Special.BesselN.F64.TransForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta

/-- `⌊2^90/√π⌋`. -/
def isp : ℤ := 698432875221511754675081769

/-- The words of a row. -/
def airRow (i : ℕ) : List ℕ := ((ProgData.Airy.drop (16 * i)).take 16).map BitVec.toNat

/-- The check on `w ∈ [l, h]/2^20`, in tiles of `(w - l)/(h - l)` at the edges `E/999`. -/
def airOK (a : List ℤ) (i : ℕ) (p : ℤ) (e : ℕ) (l h : ℤ) (E : List ℤ) : Bool :=
  force ((airRow i).map (wz 128)) fun W => wordsOK 128 (airRow i) W && decide (l < h) &&
    (Ta.ev 100 30 ⟨[p * 2 ^ 91 + l * 2 ^ 77, (h - l) * 2 ^ 77], 0⟩ a).frc fun A => force (mrg 2 W) fun W₂ =>
      (Ta.ev 100 30 ⟨[l * 2 ^ 80, (h - l) * 2 ^ 80], 0⟩ W₂).frc fun R => ((R.smul (2 ^ 90)).sub (A.smul (2 ^ 28 * isp))).frc fun F =>
        forceZ (e * 2 ^ 90 - F.e) fun B => tiles 999 F.p B 0 999 E

theorem airOK_spec {a : List ℤ} {i : ℕ} {p : ℤ} {e : ℕ} {l h : ℤ} {E : List ℤ} (H : airOK a i p e l h E = true) {w : ℝ}
    (h0 : (l : ℝ) / 2 ^ 20 ≤ w) (h1 : w ≤ (h : ℝ) / 2 ^ 20) :
    |rv 2 (airRow i) w - isp / 2 ^ 90 * (ev a ((p / 64 + w) / 8) / 2 ^ 100)| ≤ (e : ℝ) / 2 ^ 128 := by
  simp only [airOK, force_eq, Ta.frc_eq, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨hw, hl⟩, H⟩ := H
  have d0 : (0 : ℝ) < h - l := by have : (l : ℝ) < h := by exact_mod_cast hl
                                  linarith only [this]
  rw [div_le_iff₀ (by positivity)] at h0
  rw [le_div_iff₀ (by positivity)] at h1
  obtain ⟨y, hy⟩ : ∃ y, y = (w * 2 ^ 20 - l) / (h - l) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith only [h0]) d0.le
  have y1 : y ≤ 1 := by rw [hy, div_le_one d0]; linarith only [h1]
  have ew : w * 2 ^ 20 = l + (h - l) * y := by rw [hy]; field_simp; ring
  have hA := (TIn.pt 100 (p * 2 ^ 91 + l * 2 ^ 77) ((h - l) * 2 ^ 77) y).ev 30 y0 y1 a
  have hR := (TIn.pt 100 (l * 2 ^ 80) ((h - l) * 2 ^ 80) y).ev 30 y0 y1 (mrg 2 ((airRow i).map (wz 128)))
  have a1 : (((p * 2 ^ 91 + l * 2 ^ 77 : ℤ) : ℝ) + ((h - l) * 2 ^ 77 : ℤ) * y) / 2 ^ 100 = (p / 64 + w) / 8 := by
    push_cast; linear_combination (-(1 / 2 ^ 23 : ℝ)) * ew
  have a2 : (((l * 2 ^ 80 : ℤ) : ℝ) + ((h - l) * 2 ^ 80 : ℤ) * y) / 2 ^ 100 = w := by
    push_cast; linear_combination (-(1 / 2 ^ 20 : ℝ)) * ew
  rw [a1, ev1_eq] at hA
  rw [a2, ev1_eq, mrg_ev 2 hw] at hR
  have F := (hR.smul (2 ^ 90)).sub (hA.smul (2 ^ 28 * isp))
  have t := tiles_spec H (by norm_num) (x := y) (by push_cast; linarith only [y0]) (by push_cast; linarith only [y1])
  rw [TIn, ev1_eq] at F
  set G := (((Ta.ev 100 30 ⟨[l * 2 ^ 80, (h - l) * 2 ^ 80], 0⟩ (mrg 2 ((airRow i).map (wz 128)))).smul (2 ^ 90)).sub
    ((Ta.ev 100 30 ⟨[p * 2 ^ 91 + l * 2 ^ 77, (h - l) * 2 ^ 77], 0⟩ a).smul (2 ^ 28 * isp)))
  push_cast at F t
  set r := rv 2 (airRow i) w
  set s := ev a ((p / 64 + w) / 8)
  rw [show (2 : ℝ) ^ 100 * (1237940039285380274899124224 * (2 ^ 128 * r / 2 ^ 100) - 268435456 * isp * (s / 2 ^ 100)) =
    2 ^ 90 * (2 ^ 128 * (r - isp / 2 ^ 90 * (s / 2 ^ 100))) by ring] at F
  have q := abs_add_le (2 ^ 90 * (2 ^ 128 * (r - isp / 2 ^ 90 * (s / 2 ^ 100))) - ev G.p y) (ev G.p y)
  rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)] at q
  have q2 : 2 ^ 90 * |2 ^ 128 * (r - isp / 2 ^ 90 * (s / 2 ^ 100))| ≤ 2 ^ 90 * (e : ℝ) := by linarith only [q, F, t]
  have q3 := le_of_mul_le_mul_left q2 (by positivity)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)] at q3
  rwa [le_div_iff₀ (by positivity), mul_comm]

end Mathri.Special.BesselN.F64
