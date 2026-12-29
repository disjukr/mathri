/-
**`I_v` on the whole domain**: for `v ≥ 0` and `x > 0`, `e^E/√(2πR)·T(3s/2, p)`, `T` in three pieces over `3^36`, is within
`2(p+s)/(7·10^8 - 3)` of `I_v(x)`, relative (`iFar`), so within `4.8·10^-9` (`iFar_num`). The boxes `iC00`, `iC10`, `iC20` cover the
domain (`icov`): there `p ≥ 1/(2R)`, as `v ≥ 0`.
-/
module

public import Mathri.Special.BesselV.FarIErr
import Mathri.Special.BesselV.Cover
import Mathri.Special.BesselV.Cert.I0
import Mathri.Special.BesselV.Cert.I1
import Mathri.Special.BesselV.Cert.I2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

variable {v x : ℝ}

/-- A lower end of `p` in the column `[l, l+1]/A` of `3s/2`. -/
private def ilb (l A : ℤ) : ℚ := l / (3 * A - 2 * l)

/-- The columns `C` cover `[lo, hi]`, and each its interval of `p`. -/
private def cvOK (lo hi : ℚ) (C : List (ℤ × ℤ × List (ℤ × ℤ))) : Bool :=
  decide (chn lo (colI C) = true ∧ C ≠ [] ∧ hi ≤ fin lo (colI C)) && (C.all fun c => chn (ilb c.1 c.2.1) c.2.2 && !c.2.2.isEmpty) &&
    C.all fun c => decide (0 ≤ c.1 ∧ c.1 < c.2.1 ∧ 1 ≤ fin (ilb c.1 c.2.1) c.2.2)

private theorem cv0 : cvOK 0 (1 / 9) iC00 = true := by decide +kernel
private theorem cv1 : cvOK (1 / 9) (1 / 3) iC10 = true := by decide +kernel
private theorem cv2 : cvOK (1 / 3) 1 iC20 = true := by decide +kernel

private theorem icov {lo hi : ℚ} {C : List (ℤ × ℤ × List (ℤ × ℤ))} (h : cvOK lo hi C = true) (hv : 0 ≤ v) (hx : 0 < x)
    (h0 : (lo : ℝ) ≤ 3 / 2 * aS v x) (h1 : 3 / 2 * aS v x ≤ hi) : ∃ c ∈ C, ∃ q ∈ c.2.2,
    ((c.1 : ℝ) ≤ c.2.1 * (3 / 2 * aS v x) ∧ c.2.1 * (3 / 2 * aS v x) ≤ c.1 + 1) ∧ (q.1 : ℝ) ≤ q.2 * aP v x ∧ q.2 * aP v x ≤ q.1 + 1 := by
  simp only [cvOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := h
  refine cover_spec (lb := ilb) k1 k2 k4 h0 (h1.trans (by exact_mod_cast k3)) fun c hc _ c0 _ => ?_
  have k := List.all_eq_true.1 k5 c hc
  simp only [decide_eq_true_eq] at k
  obtain ⟨l0, lA, k⟩ := k
  refine ⟨?_, (aP_lt v hx).le.trans (by exact_mod_cast k)⟩
  have l0' : (0 : ℝ) ≤ c.1 := by exact_mod_cast l0
  have lA' : (c.1 : ℝ) < c.2.1 := by exact_mod_cast lA
  have s0 := aS_pos v hx
  have p0 := aP_pos hv hx
  -- `s ≤ 2p(1-s)`
  have a1 : 1 / 2 ≤ aP v x * aR v x := by linarith only [v_eq v hx, hv]
  have a4 := mul_le_mul_of_nonneg_left a1 s0.le
  rw [mul_left_comm, aS_mul v hx] at a4
  rw [ilb]; push_cast
  rw [div_le_iff₀ (by linarith only [lA', l0'])]
  have a5 := mul_le_mul_of_nonneg_left c0 (by linarith only [p0] : 0 ≤ 1 + 2 * aP v x)
  have a6 := mul_le_mul_of_nonneg_left a4 (l0'.trans lA'.le)
  linarith only [a5, a6]

private theorem piece {lo hi : ℚ} {C : List (ℤ × ℤ × List (ℤ × ℤ))} {T : List (List ℤ)} {n m : ℕ} (h : cvOK lo hi C = true)
    (hp : colsOK n m C ((ad2 700000001 (iW T) (iL T)).map (pad m)) = true)
    (hm : colsOK n m C ((ad2 (-700000001) (iW T) (iL T)).map (pad m)) = true) (hv : 0 ≤ v) (hx : 0 < x)
    (h0 : (lo : ℝ) ≤ 3 / 2 * aS v x) (h1 : 3 / 2 * aS v x ≤ hi) :
    |700000001 * ev2 (3 / 2 * aS v x) (aP v x) (iL T)| ≤ ev2 (3 / 2 * aS v x) (aP v x) (iW T) := by
  obtain ⟨⟨l, A, L⟩, hc, ⟨r, B⟩, hq, ⟨a0, a1⟩, b0, b1⟩ := icov h hv hx h0 h1
  have p := colsOK_spec hp hc hq a0 a1 b0 b1
  have m := colsOK_spec hm hc hq a0 a1 b0 b1
  rw [pad2_ev, ad2_ev] at p m
  push_cast at p m
  exact abs_le.2 ⟨by linarith only [p], by linarith only [m]⟩

/-- The residual polynomial is small on the domain. -/
theorem ires_ok (hv : 0 ≤ v) (hx : 0 < x) : |700000001 * iJ iL v x| ≤ iJ iW v x := by
  rw [iJ, iJ, iKx]
  split_ifs with h h'
  · exact piece cv0 Cert.I0.p00 Cert.I0.m00 hv hx (by push_cast; linarith only [aS_pos v hx]) (by push_cast; exact h)
  · exact piece cv1 Cert.I1.p10 Cert.I1.m10 hv hx (by push_cast; exact (not_le.1 h).le) (by push_cast; exact h')
  · exact piece cv2 Cert.I2.p20 Cert.I2.m20 hv hx (by push_cast; exact (not_le.1 h').le) (by push_cast; exact ia_le hv hx)

theorem iQ0_zero : ev2 0 0 iQ0 = 3 ^ 36 := by
  simp only [iQ0, ev2, ev1, zero_mul, add_zero]; norm_num

/-- **The error of the approximation.** -/
theorem iFar (hv : 0 ≤ v) (hx : 0 < x) : |iT v x / 3 ^ 36 - iV v x| ≤ 2 * (aP v x + aS v x) / (7 * 10 ^ 8 - 3) * iV v x := by
  have k := iT_err (N := 700000001) hv (by norm_num) (by rw [iQ0_zero]; positivity) (fun y hy => ires_ok hv hy) hx
  rw [iQ0_zero] at k
  have I0 := iV_pos (by linarith only [hv] : -1 < v) hx
  have := add_pos (aP_pos hv hx) (aS_pos v hx)
  exact k.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by linarith only [this]) (by norm_num) (by norm_num)) I0.le)

theorem iFar_num (hv : 0 ≤ v) (hx : 0 < x) : |iT v x / 3 ^ 36 - iV v x| ≤ 48 / 10 ^ 10 * iV v x := by
  refine (iFar hv hx).trans (mul_le_mul_of_nonneg_right ?_ (iV_pos (by linarith only [hv]) hx).le)
  rw [div_le_iff₀ (by norm_num)]
  have := aP_lt v hx
  have := ia_le hv hx
  norm_num
  linarith

end Mathri.Special.BesselV
