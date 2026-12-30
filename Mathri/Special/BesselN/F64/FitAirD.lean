/-
The derivatives of the rows of the table of Airy's functions against those of `aJ` and `aY` (`airDK_spec`), as in `FitAir`, to about `2^-50`.
-/
module

public import Mathri.Special.BesselN.TayLine
public import Mathri.Special.BesselN.F64.FitAir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta

/-- The derivative of the row `i`. -/
noncomputable def rD (i : ℕ) (w : ℝ) : ℝ := ev (Mathri.Poly.deriv (mrg 2 ((airRow i).map (wz 128)))) w / 2 ^ 128

/-- The check on `w ∈ [l, h]/2^20`, in tiles of `(w - l)/(h - l)` at the edges `E/999`. -/
def airDK (a : List ℤ) (i : ℕ) (p : ℤ) (e : ℕ) (l h : ℤ) (E : List ℤ) : Bool :=
  force ((airRow i).map (wz 128)) fun W => wordsOK 128 (airRow i) W && decide (l < h) &&
    decide ((2 * (p * 2 ^ 14 + l)).natAbs + (2 * (h - l)).natAbs ≤ 2 ^ 24) && decide (l.natAbs + (h - l).natAbs ≤ 2 ^ 20) &&
    (Ta.line 24 (2 * (p * 2 ^ 14 + l)) (2 * (h - l)) 30 (Mathri.Poly.deriv a)).frc fun A => force (Mathri.Poly.deriv (mrg 2 W)) fun W₂ =>
      (Ta.line 20 l (h - l) 30 W₂).frc fun R => ((R.smul (2 ^ 90)).sub (A.smul (2 ^ 25 * isp))).frc fun F =>
        forceZ (e * 2 ^ 90 - F.e) fun B => tiles 999 F.p B 0 999 E

theorem airDK_spec {a : List ℤ} {i : ℕ} {p : ℤ} {e : ℕ} {l h : ℤ} {E : List ℤ} (H : airDK a i p e l h E = true) {w : ℝ}
    (h0 : (l : ℝ) / 2 ^ 20 ≤ w) (h1 : w ≤ (h : ℝ) / 2 ^ 20) :
    |rD i w - isp / 2 ^ 90 * (ev (Mathri.Poly.deriv a) ((p / 64 + w) / 8) / 2 ^ 100 / 8)| ≤ (e : ℝ) / 2 ^ 128 := by
  simp only [airDK, force_eq, Ta.frc_eq, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨-, hl⟩, b1⟩, b2⟩, H⟩ := H
  have d0 : (0 : ℝ) < h - l := by have : (l : ℝ) < h := by exact_mod_cast hl
                                  linarith only [this]
  rw [div_le_iff₀ (by positivity)] at h0
  rw [le_div_iff₀ (by positivity)] at h1
  obtain ⟨y, hy⟩ : ∃ y, y = (w * 2 ^ 20 - l) / (h - l) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith only [h0]) d0.le
  have y1 : y ≤ 1 := by rw [hy, div_le_one d0]; linarith only [h1]
  have ew : w * 2 ^ 20 = l + (h - l) * y := by rw [hy]; field_simp; ring
  have hA := TIn.line 100 b1 30 y0 y1 (Mathri.Poly.deriv a)
  have hR := TIn.line 100 b2 30 y0 y1 (Mathri.Poly.deriv (mrg 2 ((airRow i).map (wz 128))))
  have a1 : (((2 * (p * 2 ^ 14 + l) : ℤ) : ℝ) + ((2 * (h - l) : ℤ) : ℝ) * y) / 2 ^ 24 = (p / 64 + w) / 8 := by
    push_cast; linear_combination (-(1 / 2 ^ 23 : ℝ)) * ew
  have a2 : ((l : ℝ) + ((h - l : ℤ) : ℝ) * y) / 2 ^ 20 = w := by
    push_cast; linear_combination (-(1 / 2 ^ 20 : ℝ)) * ew
  rw [a1] at hA
  rw [a2, show ev (Mathri.Poly.deriv (mrg 2 ((airRow i).map (wz 128)))) w = 2 ^ 128 * rD i w by rw [rD]; field_simp] at hR
  have F := (hR.smul (2 ^ 90)).sub (hA.smul (2 ^ 25 * isp))
  have t := tiles_spec H (by norm_num) (x := y) (by push_cast; linarith only [y0]) (by push_cast; linarith only [y1])
  rw [TIn, ev1_eq] at F
  set G := (((Ta.line 20 l (h - l) 30 (Mathri.Poly.deriv (mrg 2 ((airRow i).map (wz 128))))).smul (2 ^ 90)).sub
    ((Ta.line 24 (2 * (p * 2 ^ 14 + l)) (2 * (h - l)) 30 (Mathri.Poly.deriv a)).smul (2 ^ 25 * isp)))
  push_cast at F t
  set r := rD i w
  set s := ev (Mathri.Poly.deriv a) ((p / 64 + w) / 8)
  rw [show (2 : ℝ) ^ 100 * (1237940039285380274899124224 * (2 ^ 128 * r / 2 ^ 100) - 33554432 * isp * (s / 2 ^ 100)) =
    2 ^ 90 * (2 ^ 128 * (r - isp / 2 ^ 90 * (s / 2 ^ 100 / 8))) by ring] at F
  have q := abs_add_le (2 ^ 90 * (2 ^ 128 * (r - isp / 2 ^ 90 * (s / 2 ^ 100 / 8))) - ev G.p y) (ev G.p y)
  rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 90)] at q
  have q2 : 2 ^ 90 * |2 ^ 128 * (r - isp / 2 ^ 90 * (s / 2 ^ 100 / 8))| ≤ 2 ^ 90 * (e : ℝ) := by linarith only [q, F, t]
  have q3 := le_of_mul_le_mul_left q2 (by positivity)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)] at q3
  rwa [le_div_iff₀ (by positivity), mul_comm]

end Mathri.Special.BesselN.F64
