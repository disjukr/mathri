/-
`Q` and `P` for `a < 1 ≤ x`: `Q = a·C·x^(a-1)·e^(-x) = C·(a/x)·e^(-W)`, `W = x - a·ln x`, with `C` from its polynomial (`qK_near`).
-/
module

public import Mathri.Special.GammaInc.Tem
public import Mathri.Special.GammaInc.ExpS
public import Mathri.Special.GammaInc.Quot
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `C·(a/x)·e^(-(E + El))`, `ix ≈ 1/x`. -/
def qK (b : Bool) (K : Ker64) (E El a x ix Ch Cl : Binary64) : Binary64 :=
  let g := quot b a x ix
  let m := pMul b Ch Cl g.1 g.2
  tailE b K E El m.1 m.2

/-- `x ≤ 2·(x - a·ln x)`. -/
theorem half_le_W {a x : ℝ} (a1 : a ≤ 1) (x1 : 1 ≤ x) : x / 2 ≤ x - a * Real.log x := by
  have l0 := Real.log_nonneg x1
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 2)
  rw [Real.log_div (by positivity) two_ne_zero] at h
  have := Real.log_two_lt_d9
  have m := mul_le_mul_of_nonneg_right a1 l0
  linarith only [h, this, m]

theorem qK_near (b : Bool) {K : Ker64} (hK : ChKerGood K) {E El a x ix Ch Cl : Binary64} {W C Q η ρ : ℝ} (H : ENear E El W) (hE : val E ≤ 745)
    (fa : Fin64 a) (fx : Fin64 x) (fi : Fin64 ix) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (x1 : 1 ≤ val x) (hi : val ix = Model.roundAt fmt (1 / val x))
    (hW : W = val x - val a * Real.log (val x)) (fC : Fin64 Ch) (fc : Fin64 Cl)
    (sC : |val Cl| ≤ 5 / 4 / 2 ^ 49 * C) (hC : |val Ch + val Cl - C| ≤ η / 2 ^ 53) (C0 : 1 / 4 ≤ C) (C1 : C ≤ 5 / 4) (hρ : η ≤ ρ * C)
    (ρ7 : ρ + W * (33 / 16384) + 575 / 1000 ≤ 6999 / 1000) (Q0 : 0 < Q)
    (hQ : |val a * (val x ^ (val a - 1) * Real.exp (-val x) * C) - Q| ≤ 1 / 2 ^ 57 * Q) :
    Close64 (qK b K E El a x ix Ch Cl) Q 3 ∧ Close64 (comp (qK b K E El a x ix Ch Cl)) (1 - Q) 3 ∧
      (1 / 2 ^ 900 ≤ Q → |val (qK b K E El a x ix Ch Cl) - Q| ≤ 81 / 10 / 2 ^ 53 * Q) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val x := by linarith only [x1]
  have Cp : 0 < C := by linarith only [C0]
  have W2 : val x / 2 ≤ W := by rw [hW]; exact half_le_W a1 x1
  have W0 : 0 ≤ W := by linarith only [W2, x1]
  have x2 : val x ≤ 2 ^ 11 := by
    have h := (abs_le.1 H.hi).1
    have n : 101 / 100 * (1 / 2 ^ 53) * W ≤ 1 / 100 * W := mul_le_mul_of_nonneg_right (by norm_num) W0
    linarith only [h, n, W2, hE]
  -- the factor `a/x`
  have g0 : 1 / 2 ^ 471 ≤ val a / val x := by
    rw [le_div_iff₀ xp]
    exact (mul_le_mul_of_nonneg_left x2 (by positivity)).trans (le_trans (by norm_num) a0)
  have gp : 0 < val a / val x := div_pos ap xp
  have g1 : val a / val x ≤ 1 := (div_le_one xp).2 (a1.trans x1)
  obtain ⟨q1, q2, -, q3, q4⟩ := quot_near b fa fx fi x1 (x2.trans (by norm_num)) hi (by
      rw [abs_of_pos ap]; exact (mul_le_mul_of_nonneg_left x2 (by positivity)).trans (le_trans (by norm_num) a0)) (by
      rw [abs_of_pos ap]; exact a1.trans (by norm_num))
  have hg : PNear (quot b (a) x ix).1 (quot b a x ix).2 (val a / val x) (1 / 2 ^ 102 * (val a / val x)) := by
    rw [abs_of_pos gp] at q3 q4
    refine ⟨q1, q2, q4.trans ?_, ?_⟩
    · rw [abs_of_pos gp]; exact mul_le_mul_of_nonneg_right (by norm_num) gp.le
    · rw [show val (quot b a x ix).1 + val (quot b a x ix).2 - val a / val x = val (quot b a x ix).2 - (val a / val x - val (quot b a x ix).1) by ring]
      exact q3.trans (mul_le_mul_of_nonneg_right (by norm_num) gp.le)
  clear q1 q2 q3 q4
  unfold qK
  generalize quot b a x ix = g at *
  have ρ1 : ρ ≤ 7 := by have := mul_nonneg W0 (by norm_num : (0 : ℝ) ≤ 33 / 16384); linarith only [this, ρ7]
  have hη : η / 2 ^ 53 ≤ ρ / 2 ^ 53 * C := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hρ (by positivity)
  have k7 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ρ1 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) Cp.le
  have n7 := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 50) Cp.le
  have G1 : 1 / 2 ^ 473 ≤ C * (val a / val x) := le_trans (by norm_num) (mul_le_mul C0 g0 (by positivity) Cp.le)
  have G0 : 0 < C * (val a / val x) := mul_pos Cp gp
  obtain ⟨f1, f2, -, h2, h3⟩ := pMul_low' b fC fc (by rw [abs_of_pos Cp]; exact sC) hC hg ⟨by rw [abs_of_pos Cp]; exact le_trans (by norm_num) C0, by rw [abs_of_pos Cp]; exact C1.trans (by norm_num)⟩
    ⟨by rw [abs_of_pos gp]; exact le_trans (by norm_num) g0, by rw [abs_of_pos gp]; exact g1.trans (by norm_num)⟩
    (by rw [abs_of_pos Cp, abs_of_pos gp]; exact le_trans (by norm_num) G1) (by rw [abs_of_pos Cp]; linarith only [hη, k7, n7])
    (by rw [abs_of_pos gp]; exact mul_le_mul_of_nonneg_right (by norm_num) gp.le)
  rw [abs_of_pos G0] at h2 h3
  rw [abs_of_pos gp, abs_of_pos Cp] at h3
  have hY : |C * (val a / val x) * Real.exp (-W) - Q| ≤ 1 / 16 / 2 ^ 53 * Q := by
    have e : C * (val a / val x) * Real.exp (-W) = val a * (val x ^ (val a - 1) * Real.exp (-val x) * C) := by
      rw [hW, show -(val x - val a * Real.log (val x)) = Real.log (val x) * val a + -val x by ring, Real.exp_add, ← Real.rpow_def_of_pos xp,
        Real.rpow_sub_one xp.ne']
      ring
    rw [e]; exact hQ.trans (le_of_eq (by ring))
  -- `Q ≤ 1/2`
  have Q1 : Q ≤ 1 / 2 := by
    have e : Real.exp (-val x) ≤ 3679 / 10000 := (Real.exp_le_exp.2 (by linarith only [x1])).trans (Real.exp_neg_one_lt_d9.le.trans (by norm_num))
    have r : val x ^ (val a - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith only [a1])
    have r0 : 0 ≤ val x ^ (val a - 1) := by positivity
    have m := mul_le_mul (mul_le_mul r e (Real.exp_pos _).le zero_le_one) C1 Cp.le (by norm_num)
    have m0 : 0 ≤ val x ^ (val a - 1) * Real.exp (-val x) * C := by positivity
    have m2 := mul_le_mul a1 m m0 zero_le_one
    have := (abs_le.1 hQ).1
    have n : 1 / 2 ^ 57 * Q ≤ 1 / 100 * Q := mul_le_mul_of_nonneg_right (by norm_num) Q0.le
    linarith only [m2, this, n]
  obtain ⟨r1, r2⟩ := finishW b hK (C := ρ + 1 / 100) (τ := 1 / 16) H W0 hE (le_trans (by norm_num) G1)
    ((mul_le_mul C1 g1 gp.le (by norm_num)).trans (by norm_num)) f1 f2 (h2.trans (mul_le_mul_of_nonneg_right (by norm_num) G0.le)) (by
      have k := mul_le_mul_of_nonneg_right hη gp.le
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 94 ≤ 1 / 100 / 2 ^ 53) G0.le
      have e : (ρ + 1 / 100) / 2 ^ 53 * (C * (val a / val x)) = ρ / 2 ^ 53 * C * (val a / val x) + 1 / 100 / 2 ^ 53 * (C * (val a / val x)) := by ring
      rw [e]; linarith only [h3, k, n]) (by norm_num) (by norm_num) hY (by linarith only [ρ7])
  refine ⟨r1, ?_, fun h => (r2 h).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [ρ7]) (by positivity)) Q0.le)⟩
  obtain ⟨f, k⟩ := abs_close (e := 5) Q0 (Q1.trans (by norm_num)) r1 r2 (by
    have := mul_le_mul (show ρ + 1 / 100 + W * (33 / 16384) + 1 / 16 + 1511 / 1000 ≤ 9 by linarith only [ρ7]) Q1 Q0.le (by norm_num); linarith only [this]) (by norm_num)
  exact comp_near f Q0.le k (.inl ⟨Q1, by norm_num⟩)

end Mathri.Special.GammaInc
