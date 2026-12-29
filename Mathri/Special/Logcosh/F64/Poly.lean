/-
`log(cosh a) ≈ a²/2 + a⁴·P(a²)` on `0 ≤ a ≤ 1/2`, within `2^-56` of `a²/2` (`approx`), with the polynomial
of `Mathri.Special.Logcosh.F64.Data`: the derivative of the difference is `(sinh a - a·Q(a²)·cosh a)/cosh a`,
and `sinh a / a - Q(a²)·cosh a` is, up to Taylor's remainders, the polynomial whose Chebyshev certificate
bounds it.
-/
module

public import Mathri.Special.Logcosh.F64.Data
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Logcosh.F64

open Mathri.Real Mathri.Real.Cheb Finset

/-- `P`. -/
def Pc : List ℚ := [Data.q0, Data.q1, Data.q2, Data.q3, Data.q4, Data.q5, Data.q6, Data.q7, Data.q8,
  Data.q9, Data.q10]

/-- The derivative of a polynomial. -/
def pd : List ℚ → List ℚ
  | [] => []
  | _ :: cs => padd cs (0 :: pd cs)

theorem hasDerivAt_pv : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (pv p) (pv (pd p) x) x
  | [], x => by
    have : pv [] = fun _ => (0 : ℝ) := by funext y; rfl
    rw [this]; exact hasDerivAt_const x 0
  | c :: cs, x => by
    have ih := hasDerivAt_pv cs x
    have h := ((hasDerivAt_id x).mul ih).const_add (c : ℝ)
    have e : pv (c :: cs) = fun y => (c : ℝ) + id y * pv cs y := by funext y; rfl
    have e' : pv (pd (c :: cs)) x = 1 * pv cs x + id x * pv (pd cs) x := by
      simp only [pd, pv_padd, pv_cons, id_eq]; push_cast; ring
    rw [e, e']
    exact h

private theorem Qc_eq (w : ℝ) : pv Data.Qc w = 1 + 4 * w * pv Pc w + 2 * w ^ 2 * pv (pd Pc) w := by
  simp only [Data.Qc, Pc, pd, padd, pv_cons, pv_nil]; push_cast; ring

/-- Taylor's polynomials of `sinh` and `cosh`, degrees below 18. -/
theorem sinh_cosh18 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.sinh a - a * pv Data.Sd (a ^ 2)| ≤ a ^ 18 / 2 ^ 52 ∧
      |Real.cosh a - pv Data.Cs (a ^ 2)| ≤ a ^ 18 / 2 ^ 52 := by
  have key : ∀ x : ℝ, |x| ≤ 1 →
      |Real.exp x - (pv Data.Cs (x ^ 2) + x * pv Data.Sd (x ^ 2))| ≤ |x| ^ 18 / 2 ^ 52 := by
    intro x h
    have e := Real.exp_bound h (n := 18) (by norm_num)
    have s1 : ∑ i ∈ range 18, x ^ i / (i.factorial : ℝ) =
        pv Data.Cs (x ^ 2) + x * pv Data.Sd (x ^ 2) := by
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, Data.Cs, Data.Sd, pv_cons, pv_nil]
      push_cast; ring
    rw [s1] at e
    refine e.trans ?_
    have hf : ((Nat.succ 18 : ℕ) : ℝ) / ((Nat.factorial 18 : ℕ) * ((18 : ℕ) : ℝ)) ≤ 1 / 2 ^ 52 := by
      rw [show Nat.factorial 18 = 6402373705728000 from rfl]; norm_num
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring)
  have e1 := key a (by rw [abs_of_nonneg h0]; exact h1)
  have e2 := key (-a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at e1
  rw [abs_neg, abs_of_nonneg h0, neg_sq] at e2
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [Real.sinh_eq, Real.cosh_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [l1, l2, r1, r2]

private theorem res_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) :
    |pv Data.Sd w - pv Data.Qc w * pv Data.Cs w| ≤ 3 / 2 ^ 58 := by
  have ht : |8 * w - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h := cheb_bound _ _ Data.chebOK ht
  rw [pv_pshift, pv_pdil] at h
  rw [show ((1 / 8 : ℚ) : ℝ) * (((1 : ℚ) : ℝ) + (8 * w - 1)) = w by push_cast; ring] at h
  rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, one_mul, Data.res, pv_psub, pv_pmul] at h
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
    |Real.sinh a / Real.cosh a - a * pv Data.Qc (a ^ 2)| ≤ a / 2 ^ 56 := by
  have hw0 : 0 ≤ a ^ 2 := sq_nonneg a
  have hw1 : a ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
  obtain ⟨t1, t2⟩ := sinh_cosh18 h0 (h1.trans (by norm_num))
  have r := res_le hw0 hw1
  have q := Qc_le hw0 hw1
  have hc : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have hc0 : 0 < Real.cosh a := Real.cosh_pos a
  have e : Real.sinh a / Real.cosh a - a * pv Data.Qc (a ^ 2) =
      (Real.sinh a - a * pv Data.Qc (a ^ 2) * Real.cosh a) / Real.cosh a := by field_simp
  rw [e, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hc)
  have e2 : Real.sinh a - a * pv Data.Qc (a ^ 2) * Real.cosh a =
      a * (pv Data.Sd (a ^ 2) - pv Data.Qc (a ^ 2) * pv Data.Cs (a ^ 2)) +
      (Real.sinh a - a * pv Data.Sd (a ^ 2)) -
      a * pv Data.Qc (a ^ 2) * (Real.cosh a - pv Data.Cs (a ^ 2)) := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul a, abs_mul (a * _), abs_mul a, abs_of_nonneg h0]
  have a17 : a ^ 17 ≤ 1 / 2 ^ 17 := by
    refine (pow_le_pow_left₀ h0 h1 17).trans (by norm_num)
  have a18 : a ^ 18 ≤ a / 2 ^ 17 := by
    rw [show a ^ 18 = a * a ^ 17 by ring, show a / 2 ^ 17 = a * (1 / 2 ^ 17) by ring]
    exact mul_le_mul_of_nonneg_left a17 h0
  have b1 := mul_le_mul_of_nonneg_left r h0
  have b2 : |Real.sinh a - a * pv Data.Sd (a ^ 2)| ≤ a / 2 ^ 69 := by
    refine t1.trans ?_
    linarith only [a18]
  have b3 : a * |pv Data.Qc (a ^ 2)| * |Real.cosh a - pv Data.Cs (a ^ 2)| ≤ a * 2 * (a / 2 ^ 69) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left q h0) (t2.trans (by linarith only [a18]))
      (abs_nonneg _) (by positivity)
  have b4 : a * 2 * (a / 2 ^ 69) ≤ a / 2 ^ 69 := by
    rw [show a * 2 * (a / 2 ^ 69) = (2 * a) * (a / 2 ^ 69) by ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [h1])
  linarith only [b1, b2, b3, b4, h0]

/-- **The approximation.** -/
theorem approx {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    |Real.log (Real.cosh a) - (a ^ 2 / 2 + a ^ 4 * pv Pc (a ^ 2))| ≤ a ^ 2 / 2 ^ 57 := by
  set g : ℝ → ℝ := fun x => Real.log (Real.cosh x) - (x ^ 2 / 2 + x ^ 4 * pv Pc (x ^ 2)) with hg
  have hd : ∀ x : ℝ, HasDerivAt g (Real.sinh x / Real.cosh x - x * pv Data.Qc (x ^ 2)) x := by
    intro x
    have h1 := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
    have h2 := (hasDerivAt_pv Pc (x ^ 2)).comp x (hasDerivAt_pow 2 x)
    have h3 := ((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 4 x).mul h2)
    have h4 := h1.sub h3
    refine h4.congr_deriv ?_
    rw [Qc_eq]
    simp only [Function.comp_apply]
    push_cast; ring
  have g0 : g 0 = 0 := by simp [hg]
  have mono : ∀ s : ℝ, |s| = 1 → MonotoneOn (fun x => x ^ 2 / 2 ^ 57 + s * g x) (Set.Icc 0 (1 / 2)) := by
    intro s hs
    have hh : ∀ x : ℝ, HasDerivAt (fun x => x ^ 2 / 2 ^ 57 + s * g x)
        (x / 2 ^ 56 + s * (Real.sinh x / Real.cosh x - x * pv Data.Qc (x ^ 2))) x := by
      intro x
      refine (((hasDerivAt_pow 2 x).div_const (2 ^ 57)).add ((hd x).const_mul s)).congr_deriv ?_
      push_cast; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hh x).continuousAt.continuousWithinAt)
      (fun x _ => (hh x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hh x).deriv]
    have d := deriv_le hx.1.le hx.2.le
    have : |s * (Real.sinh x / Real.cosh x - x * pv Data.Qc (x ^ 2))| ≤ x / 2 ^ 56 := by
      rw [abs_mul, hs, one_mul]; exact d
    have := (abs_le.1 this).1
    linarith only [this]
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_refl _, by norm_num⟩
  have p := mono 1 (by norm_num) m0 ⟨h0, h1⟩ h0
  have n := mono (-1) (by norm_num) m0 ⟨h0, h1⟩ h0
  simp only [g0] at p n
  change |g a| ≤ _
  rw [abs_le]; constructor <;> linarith only [p, n]

end Mathri.Special.Logcosh.F64
