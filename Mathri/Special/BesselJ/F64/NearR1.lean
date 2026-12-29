/-
The errors of the binary64 `Y₁` below 1/2 (`Mathri.Special.BesselJ.F64.NearY1`) added up, in the reals (`real1`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64

set_option exponentiation.threshold 2000

private theorem mb {a b A B : ℝ} (h1 : |a| ≤ A) (h2 : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The parts, each with its rounding error, against `V`. -/
theorem real1 {S R M Z z h X y r c g P P0 w v t l T V η : ℝ} (M0 : 809 / 1000 ≤ M) (M1 : M ≤ 710) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1 / 16) (ZM : Z * M ≤ 507 / 10000)
    (h0 : 0 < h) (h1 : h ≤ 1 / 4) (hM : h * M ≤ 1 / 4 - 19 / 100 * h) (X1 : 4 - 8 * h ≤ X) (hη : η ≤ 1 / 2 ^ 200)
    (hSR : |S + R - M| ≤ (M + 1) / 2 ^ 60) (hR : |R| ≤ M / 2 ^ 10) (hz : |z - Z| ≤ 1 / 2 ^ 58) (hP0 : |P0| ≤ M * (55 / 100) + 70 / 100)
    (hP : |P - P0| ≤ (M + 1) * 4 / 2 ^ 53) (hc : |c - (S + 1 / 2)| ≤ 1 / 2 ^ 53 * |S + 1 / 2| + η) (hg : |g - h * c| ≤ 1 / 2 ^ 53 * |h * c| + η)
    (hr : |r| ≤ X / 2 ^ 52) (hy : |y + r - X| ≤ X / 2 ^ 94)
    (hw : |w - (z * P + R)| ≤ |z * P + R| / 2 ^ 53 + |z * P| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η)
    (hv : |v - (h * w + r)| ≤ |h * w + r| / 2 ^ 53 + |h * w| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η)
    (hT : T + t = y + g) (ht : |t| ≤ 1 / 2 ^ 53 * |y + g| + η)
    (hl : |l - (t + v)| ≤ 1 / 2 ^ 53 * |t + v| + η) (hV : |V - (X + h * (M + 1 / 2 + Z * P0))| ≤ h * (M / 2 ^ 61 + 1 / 2 ^ 60)) :
    |T + l - V| ≤ 54 / 2 ^ 60 * V ∧ |l| ≤ 1 / 64 * V ∧ 1 / 2 ≤ V ∧ V ≤ X + 1 := by
  have M0' : 0 ≤ M := by linarith only [M0]
  have hm := mul_nonneg h0.le M0'
  have hm0 := mul_le_mul_of_nonneg_left M0 h0.le
  have X2 : 2 ≤ X := by linarith only [X1, h1]
  have ah : |h| = h := abs_of_pos h0
  have az : |z| ≤ 1 / 16 + 1 / 2 ^ 58 := (abs_le_of_sub hz).trans (by rw [abs_of_nonneg Z0]; linarith only [Z1])
  have zM : |z| * M ≤ 508 / 10000 + M / 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right (abs_le_of_sub hz) M0'
    rw [abs_of_nonneg Z0] at this; linarith only [this, ZM]
  have zz := abs_nonneg z
  -- the parts
  have hS1 : |S + 1 / 2| ≤ (M + 1 / 2) * (1 + 1 / 2 ^ 9) := by
    have a := abs_le.1 hSR; have b := abs_le.1 hR
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, M0]
  have aP : |P| ≤ M * (56 / 100) + 71 / 100 := (abs_le_of_sub hP).trans (by norm_num; linarith only [hP0, M0])
  have zP : |z * P| ≤ 74 / 1000 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left aP zz).trans ?_
    rw [show |z| * (M * (56 / 100) + 71 / 100) = |z| * M * (56 / 100) + |z| * (71 / 100) by ring]
    norm_num at zM az ⊢; linarith only [zM, az, M1]
  have wd := hw.trans (show _ ≤ (15 / 100 + M / 2 ^ 10) / 2 ^ 53 by
    have := abs_add_le (z * P) R
    generalize |z * P + R| = a₁ at *
    generalize |z * P| = a₂ at *
    norm_num at hη hR ⊢; linarith only [hη, this, zP, hR])
  have hw' : |h * (w - (z * P + R))| ≤ 1 / 20 / 2 ^ 53 := by
    rw [abs_mul, ah]
    refine (mul_le_mul_of_nonneg_left wd h0.le).trans ?_
    rw [show h * ((15 / 100 + M / 2 ^ 10) / 2 ^ 53) = (h * (15 / 100) + h * M / 2 ^ 10) / 2 ^ 53 by ring]
    norm_num; linarith only [hM, h1, h0]
  have hhR : |h * R| ≤ 1 / 2 ^ 12 := by
    rw [abs_mul, ah]
    refine (mul_le_mul_of_nonneg_left hR h0.le).trans ?_
    rw [show h * (M / 2 ^ 10) = h * M / 2 ^ 10 by ring]
    norm_num; linarith only [hM, h0]
  have hzP : |h * (z * P)| ≤ 19 / 1000 := by
    rw [abs_mul, ah]; exact (mul_le_mul h1 zP (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hhw : |h * w| ≤ 1 / 50 := by
    rw [show h * w = h * (w - (z * P + R)) + h * (z * P) + h * R by ring]
    have a := abs_add_le (h * (w - (z * P + R)) + h * (z * P)) (h * R)
    have b := abs_add_le (h * (w - (z * P + R))) (h * (z * P))
    norm_num [-abs_mul] at a b hw' hhR ⊢; linarith only [a, b, hw', hhR, hzP]
  have vd := hv.trans (show _ ≤ (1 / 24 + X / 2 ^ 50) / 2 ^ 53 by
    have := abs_add_le (h * w) r
    generalize |h * w + r| = a₁ at *
    generalize |h * w| = a₂ at *
    norm_num at hη hr ⊢; linarith only [hη, this, hhw, hr, X2])
  have av : |v| ≤ 1 / 48 + X / 2 ^ 50 := by
    have := abs_le_of_sub vd
    have b := abs_add_le (h * w) r
    norm_num [-abs_mul] at this hr ⊢; linarith only [this, b, hhw, hr, X2]
  have hδ : |h * (c - (S + 1 / 2))| ≤ (h * M + h / 2) * (1 + 1 / 2 ^ 9) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [abs_mul, ah]
    refine (mul_le_mul_of_nonneg_left hc h0.le).trans ?_
    have a := mul_le_mul_of_nonneg_left hS1 h0.le
    have b := mul_le_mul_of_nonneg_left hη h0.le
    norm_num at a b ⊢; linarith only [a, b, h1]
  have hSRh : |h * (S + R - M)| ≤ (h * M + h) / 2 ^ 60 := by
    rw [abs_mul, ah]; exact (mul_le_mul_of_nonneg_left hSR h0.le).trans (le_of_eq (by ring))
  have hS : |h * (S + 1 / 2)| ≤ (h * M + h / 2) * (1 + 1 / 2 ^ 9) := by
    rw [abs_mul, ah]; exact (mul_le_mul_of_nonneg_left hS1 h0.le).trans (le_of_eq (by ring))
  have hhc : |h * c| ≤ (h * M + h / 2) * (1 + 1 / 2 ^ 8) + 1 / 2 ^ 199 := by
    rw [show h * c = h * (S + 1 / 2) + h * (c - (S + 1 / 2)) by ring]
    have := abs_add_le (h * (S + 1 / 2)) (h * (c - (S + 1 / 2)))
    norm_num [-abs_mul] at this hδ hS ⊢; linarith only [this, hδ, hS, hm0, h0, hη]
  have hg' : |g - h * c| ≤ (h * M + h / 2) * (1 + 1 / 2 ^ 7) / 2 ^ 53 + 1 / 2 ^ 198 := by
    norm_num [-abs_mul] at hg hhc hη ⊢; linarith only [hg, hhc, hη, hm, h0]
  have hzPP : |h * (z * (P - P0))| ≤ h / 2 / 2 ^ 53 := by
    rw [abs_mul, ah, abs_mul]
    have a := mul_le_mul_of_nonneg_left hP zz
    have b : |z| * ((M + 1) * 4 / 2 ^ 53) ≤ 1 / 2 / 2 ^ 53 := by
      rw [show |z| * ((M + 1) * 4 / 2 ^ 53) = (|z| * M + |z|) * 4 / 2 ^ 53 by ring]
      norm_num at zM az ⊢; linarith only [zM, az, M1]
    exact (mul_le_mul_of_nonneg_left (a.trans b) h0.le).trans (le_of_eq (by ring))
  have hdz : |h * ((z - Z) * P0)| ≤ (h * M + h) / 2 ^ 58 := by
    rw [abs_mul, ah, abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hz hP0 (abs_nonneg _) (by positivity)) h0.le).trans ?_
    norm_num; linarith only [hm, h0]
  have sP : |h * (Z * P0)| ≤ h * (73 / 1000) := by
    rw [abs_mul, ah]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [abs_mul, abs_of_nonneg Z0]
    refine (mul_le_mul_of_nonneg_left hP0 Z0).trans ?_
    linarith only [ZM, Z1]
  have eh : h * (M + 1 / 2 + Z * P0) = h * M + h / 2 + h * (Z * P0) := by ring
  rw [eh, show h * (M / 2 ^ 61 + 1 / 2 ^ 60) = h * M / 2 ^ 61 + h / 2 ^ 60 by ring] at hV
  have V1 : X + h * M + h / 2 - h * (74 / 1000) - 1 / 1000 ≤ V := by
    have a := (abs_le.1 hV).1; have b := (abs_le.1 sP).1
    norm_num at a b ⊢; linarith only [a, b, h1, h0, hM]
  have V2 : V ≤ X + 1 := by
    have a := (abs_le.1 hV).2; have b := (abs_le.1 sP).2
    norm_num at a b ⊢; linarith only [a, b, h1, h0, hM]
  have ag : |g| ≤ 1 := by
    have a := abs_le_of_sub hg'
    norm_num [-abs_mul] at a hhc ⊢; linarith only [a, hhc, hM, h1, h0]
  have ay : |y| ≤ 2 * X := by
    have a := abs_le.1 hy; have b := abs_le.1 hr
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, X2]
  have td := ht.trans (show _ ≤ X * 4 / 2 ^ 53 by
    have := abs_add_le y g
    norm_num at hη this ⊢; linarith only [hη, this, ag, ay, X2])
  have ld := hl.trans (show _ ≤ (1 / 24 + X / 2 ^ 49) / 2 ^ 53 by
    have := abs_add_le t v
    norm_num at hη this td av ⊢; linarith only [hη, this, td, av, X2])
  refine ⟨?_, ?_, by linarith only [V1, X2, hm, h0, h1], V2⟩
  · rw [show T + l - V = (l - (t + v)) + (v - (h * w + r)) + h * (w - (z * P + R)) + (g - h * c) + h * (c - (S + 1 / 2)) + h * (S + R - M) + h * (z * (P - P0)) +
      h * ((z - Z) * P0) + (y + r - X) - (V - (X + (h * M + h / 2 + h * (Z * P0)))) by linear_combination hT]
    clear hl hv hw hg hc ht hP hP0 wd aP zz M0' hR hz hS1 zP hhR hzP hhw av hhc ag ay td V2 hT sP zM az hSR hS eh
    generalize X + (h * M + h / 2 + h * (Z * P0)) = V' at *
    generalize h * M = N at *
    generalize h * (z * (P - P0)) = a₁ at *
    generalize h * ((z - Z) * P0) = a₂ at *
    generalize h * (S + R - M) = a₃ at *
    generalize h * (c - (S + 1 / 2)) = a₄ at *
    generalize h * (w - (z * P + R)) = a₅ at *
    generalize g - h * c = a₆ at *
    simp only [abs_le] at *
    norm_num at *
    constructor <;> linarith only [ld, vd, hw', hg', hδ, hSRh, hzPP, hdz, hy, hV, V1, X1, X2, h0, h1, hM, hm, hm0]
  · have a := abs_le_of_sub ld
    have b := abs_add_le t v
    norm_num at a td av ⊢; linarith only [a, b, td, av, V1, X2, hm, h0, h1]

end Mathri.Special.BesselJ.F64
