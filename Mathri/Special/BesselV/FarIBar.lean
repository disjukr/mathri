/-
The barrier for `I_v`: `w = c²·m`, `m = p + s(1-s)`, `-x·(p+s)' = w`, satisfies `R·w·I² ≤ 2x·(w·I²)'` (`wI_ge`), from
`x·I_v'/I_v ≥ √(x²+(v+1)²) - 1 ≥ R + p/2 - 1 + c²s/8`. What is left is a polynomial in `R` and `p`, `≥ 0` on `p·R ≥ 1/2`, `R ≤ 2`, by 52
boxes (`main_ge`); its least value over `(1+R)³` is 0.17, at `v = 0`, `x = 0.98`.
-/
module

public import Mathri.Special.BesselV.Pre
import Mathri.Special.BesselV.Cover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

variable {v x : ℝ}

/-- `((6R + 4p - 12 + 12p²)(1+R)·J + (1-p²)(J + 8R)`, `J = p(1+R)² + R`, in `R/2` and `p`. -/
private def bP : List (List ℤ) := [[0, -11, 4, 11], [-6, -48, 30, 68], [-24, -52, 96, 140], [48, 48, 32, 96], [0, 96, 0, 0]]

private def bC : List (ℤ × ℤ × List (ℤ × ℤ)) :=
  [(1, 7, [(4, 5)]), (6, 21, [(2, 3)]), (7, 21, [(7, 11), (2, 3)]), (8, 21, [(4, 7), (2, 3)]), (27, 63, [(5, 9), (2, 3)]),
   (28, 63, [(7, 13), (3, 5), (2, 3)]), (29, 63, [(11, 21), (4, 7), (2, 3)]), (30, 63, [(26, 53), (27, 53), (10, 19), (4, 7), (2, 3)]),
   (31, 63, [(11, 23), (12, 23), (5, 9), (2, 3)]), (32, 63, [(7, 15), (8, 15), (3, 5), (2, 3)]), (33, 63, [(5, 11), (6, 11), (3, 5), (2, 3)]),
   (34, 63, [(4, 9), (5, 9), (2, 3)]), (35, 63, [(3, 7), (4, 7), (2, 3)]), (12, 21, [(23, 57), (8, 19), (3, 7), (4, 7), (2, 3)]),
   (13, 21, [(4, 11), (2, 5), (3, 5), (2, 3)]), (14, 21, [(1, 3), (2, 3)]), (5, 7, [(2, 7), (1, 3), (2, 3)]), (6, 7, [(0, 1)])]

/-- `p ≥ 1/(2R)` in the column. -/
private def bl (l A : ℤ) : ℚ := A / (4 * (l + 1))

private theorem bP_ok : colsOK 5 4 bC bP = true := by decide +kernel

private theorem bcol_ok : chn (1 / 4) (colI bC) = true ∧ 1 ≤ fin (1 / 4) (colI bC) := by decide +kernel

private theorem bchn_ok : (bC.all fun c => chn (bl c.1 c.2.1) c.2.2 && !c.2.2.isEmpty) = true := by decide +kernel

private theorem bend_ok : (bC.all fun c => decide (0 ≤ c.1 ∧ 1 ≤ fin (bl c.1 c.2.1) c.2.2)) = true := by decide +kernel

private theorem main_ge {R p : ℝ} (h : 1 / 2 ≤ p * R) (hR : 0 < R) (h1 : p ≤ 1) :
    0 ≤ (6 * R + 4 * p - 12 + 12 * p ^ 2) * (1 + R) * (p * (1 + R) ^ 2 + R) + (1 - p ^ 2) * (p * (1 + R) ^ 2 + R + 8 * R) := by
  have p0 : 0 < p := pos_of_mul_pos_left (by linarith only [h]) hR.le
  rcases le_or_gt 2 R with h2 | h2
  · have a : 0 ≤ 6 * R + 4 * p - 12 + 12 * p ^ 2 := by linarith only [h2, p0, sq_nonneg p]
    have b : 0 ≤ 1 - p ^ 2 := sub_nonneg.2 (pow_le_one₀ p0.le h1)
    positivity
  · have R1 : 1 / 2 ≤ R := h.trans (mul_le_of_le_one_left hR.le h1)
    obtain ⟨⟨l, A, L⟩, hc, ⟨r, B⟩, hq, ⟨a0, a1⟩, b0, b1⟩ := cover_spec (lb := bl) (a := R / 2) (b := p) bcol_ok.1 (by decide) bchn_ok
      (by push_cast; linarith only [R1]) (le_trans (by linarith only [h2]) (by exact_mod_cast bcol_ok.2 : (1 : ℝ) ≤ _)) fun c hc A0 _ c1 => by
        have k := List.all_eq_true.1 bend_ok c hc
        simp only [decide_eq_true_eq] at k
        refine ⟨?_, h1.trans (by exact_mod_cast k.2)⟩
        have l0 : (0 : ℝ) ≤ c.1 := by exact_mod_cast k.1
        have A0' : (0 : ℝ) < c.2.1 := by exact_mod_cast A0
        rw [bl]; push_cast
        rw [div_le_iff₀ (by linarith only [l0])]
        have t1 := mul_le_mul_of_nonneg_left c1 p0.le
        have t2 := mul_le_mul_of_nonneg_left h A0'.le
        linarith only [t1, t2]
    have := colsOK_spec bP_ok hc hq a0 a1 b0 b1
    simp only [bP, ev2, ev1] at this
    push_cast at this
    linarith only [this]

/-- `p + s(1-s)`. -/
noncomputable def iM (v x : ℝ) : ℝ := aP v x + aS v x * (1 - aS v x)

theorem iM_pos (hv : 0 ≤ v) (hx : 0 < x) : 0 < iM v x :=
  add_pos (aP_pos hv hx) (mul_pos (aS_pos v hx) (sub_pos.2 (aS_lt v hx)))

theorem ps_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x => aP v x + aS v x) (-(aC v x ^ 2 * iM v x / x)) x :=
  ((aP_has v hx).add (aS_has v hx)).congr_deriv (by rw [iM]; ring)

/-- `x·w'`. -/
noncomputable def iW' (v x : ℝ) : ℝ :=
  aC v x ^ 2 * (2 * aP v x ^ 2 * iM v x - aC v x ^ 2 * (aP v x + aS v x * (1 - aS v x) * (1 - 2 * aS v x)))

theorem iw_has (v : ℝ) (hx : 0 < x) : HasDerivAt (fun x => aC v x ^ 2 * iM v x) (iW' v x / x) x := by
  refine (((aC_has v hx).pow 2).mul ((aP_has v hx).add ((aS_has v hx).mul ((aS_has v hx).const_sub 1)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, iM, iW']; push_cast; ring

private theorem root_ge' (hv : 0 ≤ v) (hx : 0 < x) :
    aR v x + aP v x / 2 + aC v x ^ 2 * aS v x / 8 ≤ √(x ^ 2 + (v + 1) ^ 2) := by
  have hR := aR_pos v hx
  have hP := aP_pos hv hx
  have hP1 := aP_lt v hx
  have s0 := aS_pos v hx
  have s1 := aS_lt v hx
  have hc := cp_sq v hx
  have sR := aS_mul v hx
  have c1 : aC v x ^ 2 ≤ 1 := by linarith only [hc, sq_nonneg (aP v x)]
  have c0 := sq_nonneg (aC v x)
  refine Real.le_sqrt_of_sq_le ?_
  have e : x ^ 2 + (v + 1) ^ 2 = aR v x ^ 2 + aP v x * aR v x + 1 / 4 := by linear_combination -(aR_sq v x) + v_eq v hx
  rw [e]
  have d1 : aC v x ^ 2 * aS v x ≤ 1 := (mul_le_of_le_one_left s0.le c1).trans s1.le
  have d0 : 0 ≤ aC v x ^ 2 * aS v x := mul_nonneg c0 s0.le
  have k := mul_le_mul_of_nonneg_left (by linarith only [d1, hP1] : 2 * aR v x + aP v x + aC v x ^ 2 * aS v x / 8 ≤ 2 * aR v x + 2) d0
  have e2 : aC v x ^ 2 * aS v x * (2 * aR v x + 2) = 2 * aC v x ^ 2 := by linear_combination 2 * aC v x ^ 2 * sR
  rw [e2] at k
  linarith only [k, hc]

theorem wI_ge (hv : 0 ≤ v) (hx : 0 < x) :
    aR v x * (aC v x ^ 2 * iM v x) * iV v x ^ 2 ≤ 2 * (iW' v x * iV v x ^ 2 + 2 * (aC v x ^ 2 * iM v x) * iV v x * iD v x) := by
  have hR := aR_pos v hx
  have hm := iM_pos hv hx
  have hc := cp_sq v hx
  have c0 := pow_pos (aC_pos v hx) 2
  have hI := iV_pos (by linarith only [hv] : -1 < v) hx
  have k1 := main_ge (R := aR v x) (p := aP v x) (by linarith only [v_eq v hx, hv]) hR (aP_lt v hx).le
  have k2 : aR v x * iM v x ≤ 2 * (2 * aP v x ^ 2 * iM v x - aC v x ^ 2 * (aP v x + aS v x * (1 - aS v x) * (1 - 2 * aS v x)))
      + 4 * iM v x * (aR v x + aP v x / 2 + aC v x ^ 2 * aS v x / 8 - 1) := by
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_right (k1.trans (le_of_eq ?_)) (by positivity : 0 < 2 * (1 + aR v x) ^ 3)
    rw [iM, show aC v x ^ 2 = 1 - aP v x ^ 2 by linear_combination hc, aS]
    field_simp
    ring
  have k3 := (mul_le_mul_of_nonneg_right (sub_le_sub_right (root_ge' hv hx) 1) hI.le).trans (iD_ge hv hx)
  have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 4 * (aC v x ^ 2 * iM v x) * iV v x)
  have k5 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ aC v x ^ 2 * iV v x ^ 2)
  rw [iW']
  linarith only [k4, k5]

end Mathri.Special.BesselV
