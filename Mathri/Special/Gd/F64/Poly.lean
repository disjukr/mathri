/-
`arctan(sinh a) ≈ a + a³·P(a²)` on `0 ≤ a ≤ 1/2`, within `2^-56·a` (`approx`), with the polynomial of
`Mathri.Special.Gd.F64.Data`: the derivative of the difference is `1/cosh a - Q(a²) = (1 - Q(a²)·cosh a)/cosh a`,
and `1 - Q(a²)·cosh a` is, up to Taylor's remainder of `cosh`, the polynomial whose Chebyshev certificate
bounds it.
-/
module

public import Mathri.Special.Gd.F64.Data
public import Mathri.Special.Gd.Spec
public import Mathri.Special.Logcosh.F64.Poly
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Gd.F64

open Mathri.Real Mathri.Real.Cheb Finset Mathri.Special.Logcosh.F64

/-- `P`. -/
def Pc : List ℚ := [Data.q0, Data.q1, Data.q2, Data.q3, Data.q4, Data.q5, Data.q6, Data.q7, Data.q8,
  Data.q9, Data.q10, Data.q11]

private theorem Qc_eq (w : ℝ) : pv Data.Qc w = 1 + 3 * w * pv Pc w + 2 * w ^ 2 * pv (pd Pc) w := by
  simp only [Data.Qc, Pc, pd, padd, pv_cons, pv_nil]; push_cast; ring

private theorem res_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) :
    |1 - pv Data.Qc w * pv Data.Cs w| ≤ 3 / 2 ^ 58 := by
  have ht : |8 * w - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h := cheb_bound _ _ Data.chebOK ht
  rw [pv_pshift, pv_pdil] at h
  rw [show ((1 / 8 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + (8 * w - 1)) = w by push_cast; ring] at h
  rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, one_mul, Data.res, pv_psub, pv_pmul] at h
  rw [show pv [1] w = 1 by simp [pv]] at h
  refine h.trans ?_
  have := (Rat.cast_le (K := ℝ)).2 Data.phi_le
  push_cast at this ⊢
  exact this

private theorem Qc_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) : |pv Data.Qc w| ≤ 2 := by
  have h := abs_pv_le (r := 1 / 4) (s := w) (by rw [abs_of_nonneg h0]; push_cast; exact h1) Data.Qc
  have c : pabs Data.Qc (1 / 4) ≤ 2 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 c
  push_cast at this
  exact h.trans this

/-- The derivative of the difference. -/
private theorem deriv_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    |1 / Real.cosh a - pv Data.Qc (a ^ 2)| ≤ 1 / 2 ^ 56 := by
  have hw0 : 0 ≤ a ^ 2 := sq_nonneg a
  have hw1 : a ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
  obtain ⟨-, t2⟩ := sinh_cosh18 h0 (h1.trans (by norm_num))
  have r := res_le hw0 hw1
  have q := Qc_le hw0 hw1
  have hc : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have hc0 : 0 < Real.cosh a := Real.cosh_pos a
  have e : 1 / Real.cosh a - pv Data.Qc (a ^ 2) =
      (1 - pv Data.Qc (a ^ 2) * Real.cosh a) / Real.cosh a := by field_simp
  rw [e, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hc)
  have e2 : 1 - pv Data.Qc (a ^ 2) * Real.cosh a =
      (1 - pv Data.Qc (a ^ 2) * pv Data.Cs (a ^ 2)) -
      pv Data.Qc (a ^ 2) * (Real.cosh a - pv Data.Cs (a ^ 2)) := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have a18 : a ^ 18 ≤ 1 / 2 ^ 18 := (pow_le_pow_left₀ h0 h1 18).trans (by norm_num)
  have b : |pv Data.Qc (a ^ 2)| * |Real.cosh a - pv Data.Cs (a ^ 2)| ≤ 2 * (1 / 2 ^ 70) := by
    refine mul_le_mul q (t2.trans (by linarith only [a18])) (abs_nonneg _) (by norm_num)
  linarith only [r, b]

/-- **The approximation.** -/
theorem approx {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    |Mathri.Special.Gd.gd a - (a + a ^ 3 * pv Pc (a ^ 2))| ≤ a / 2 ^ 56 := by
  set g : ℝ → ℝ := fun x => Real.arctan (Real.sinh x) - (x + x ^ 3 * pv Pc (x ^ 2)) with hg
  have hd : ∀ x : ℝ, HasDerivAt g (1 / Real.cosh x - pv Data.Qc (x ^ 2)) x := by
    intro x
    have h1 := (Real.hasDerivAt_sinh x).arctan
    have h2 := (hasDerivAt_pv Pc (x ^ 2)).comp x (hasDerivAt_pow 2 x)
    have h3 := (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).mul h2)
    have h4 := h1.sub h3
    refine h4.congr_deriv ?_
    have c : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by rw [Real.cosh_sq]; ring
    have c0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have e : 1 / (1 + Real.sinh x ^ 2) * Real.cosh x = 1 / Real.cosh x := by
      rw [c]; field_simp
    rw [e, Qc_eq]
    simp only [Function.comp_apply]
    push_cast; ring
  have g0 : g 0 = 0 := by simp [hg]
  have mono : ∀ s : ℝ, |s| = 1 → MonotoneOn (fun x => x / 2 ^ 56 + s * g x) (Set.Icc 0 (1 / 2)) := by
    intro s hs
    have hh : ∀ x : ℝ, HasDerivAt (fun x => x / 2 ^ 56 + s * g x)
        (1 / 2 ^ 56 + s * (1 / Real.cosh x - pv Data.Qc (x ^ 2))) x := by
      intro x
      exact ((hasDerivAt_id x).div_const (2 ^ 56)).add ((hd x).const_mul s)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hh x).continuousAt.continuousWithinAt)
      (fun x _ => (hh x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hh x).deriv]
    have d := deriv_le hx.1.le hx.2.le
    have : |s * (1 / Real.cosh x - pv Data.Qc (x ^ 2))| ≤ 1 / 2 ^ 56 := by
      rw [abs_mul, hs, one_mul]; exact d
    have := (abs_le.1 this).1
    linarith only [this]
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_refl _, by norm_num⟩
  have p := mono 1 (by norm_num) m0 ⟨h0, h1⟩ h0
  have n := mono (-1) (by norm_num) m0 ⟨h0, h1⟩ h0
  simp only [g0] at p n
  change |g a| ≤ _
  rw [abs_le]; constructor <;> linarith only [p, n]

end Mathri.Special.Gd.F64
