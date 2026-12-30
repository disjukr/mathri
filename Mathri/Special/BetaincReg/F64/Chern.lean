/-
`I_x(a, b) ≤ e^-Φ` below the mean (`inc_chern`), `Φ` the exponent `lPhi`: where the program gives 0 the function is below `2^-1480`.
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
public import Mathri.Special.BetaincReg.Cmp
public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Set FloatLib.Numerics Mathri.Special.BetaincReg

variable {a b x : ℝ}

/-- The density against its value at the mean. -/
theorem dn_lPhi (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) :
    dn a b x / dn a b (a / (a + b)) = Real.exp (-lPhi a b ((a + b) * x - a)) := by
  have s0 := add_pos ha hb
  have m0 : 0 < a / (a + b) := by positivity
  have m1 : a / (a + b) < 1 := by rw [div_lt_one s0]; linarith only [hb]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have n0 : 0 < 1 - a / (a + b) := by linarith only [m1]
  have p := dn_pos ha hb m0 m1
  have B : 0 < ProbabilityTheory.beta a b := by
    unfold ProbabilityTheory.beta; have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb; have := Real.Gamma_pos_of_pos s0; positivity
  have u : 1 + ((a + b) * x - a) / a = x / (a / (a + b)) := by field_simp; ring
  have v : 1 + -((a + b) * x - a) / b = (1 - x) / (1 - a / (a + b)) := by
    rw [show 1 - a / (a + b) = b / (a + b) by field_simp; ring]; field_simp; ring
  unfold lPhi
  rw [u, v, Real.log_div h0.ne' m0.ne', Real.log_div y0.ne' n0.ne',
    show -(a * (((a + b) * x - a) / a - (Real.log x - Real.log (a / (a + b)))) + b * (-((a + b) * x - a) / b - (Real.log (1 - x) - Real.log (1 - a / (a + b))))) =
      (Real.log x * a + Real.log (1 - x) * b) - (Real.log (a / (a + b)) * a + Real.log (1 - a / (a + b)) * b)
          by field_simp; ring, Real.exp_sub, Real.exp_add, Real.exp_add]
  unfold dn
  rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos y0, Real.rpow_def_of_pos m0, Real.rpow_def_of_pos n0]
  field_simp

theorem inc_chern (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : (a + b) * x ≤ a) : betainc a b x ≤ Real.exp (-lPhi a b ((a + b) * x - a)) := by
  have s0 := add_pos ha hb
  obtain ⟨m, hm⟩ : ∃ m, m = a / (a + b) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m < 1 := by rw [hm, div_lt_one s0]; linarith only [hb]
  have xm : x ≤ m := by rw [hm, le_div_iff₀ s0]; linarith only [hx]
  rw [← dn_lPhi ha hb h0 (xm.trans_lt m1), ← hm]
  have p := dn_pos ha hb m0 m1
  have hd : ∀ t ∈ Ioo 0 m, HasDerivAt (fun t => dn a b t / dn a b m - betainc a b t) (dn a b t / (t * (1 - t)) * ((a - (a + b) * t) / dn a b m - 1)) t := fun t ht => by
    have t1 : t < 1 := ht.2.trans m1
    refine (((dn_der ht.1 t1).div_const (dn a b m)).sub (inc_der (b := b) ha ht.1 t1)).congr_deriv ?_
    ring
  have cont : ContinuousOn (fun t => dn a b t / dn a b m - betainc a b t) (Icc 0 m) := ((dn_cont ha m1).div_const _).sub (inc_cont (b := b) ha m0.le m1)
  have pos : ∀ t ∈ Ioo 0 m, 0 ≤ dn a b t / (t * (1 - t)) := fun t ht => by
    have t1 : t < 1 := ht.2.trans m1
    have := dn_pos ha hb ht.1 t1
    have := ht.1
    have : 0 < 1 - t := by linarith only [t1]
    positivity
  rcases le_total 1 ((a - (a + b) * x) / dn a b m) with c | c
  · have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (cont.mono (Icc_subset_Icc_right xm))
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t ⟨ht.1, ht.2.trans_le xm⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ⟨ht.1, ht.2.trans_le xm⟩).deriv]
        refine mul_nonneg (pos t ⟨ht.1, ht.2.trans_le xm⟩) (sub_nonneg.2 (c.trans (div_le_div_of_nonneg_right ?_ p.le)))
        have := mul_le_mul_of_nonneg_left ht.2.le s0.le
        linarith only [this])
    have k := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
    simp only [betainc_zero, dn_zero ha, zero_div, sub_zero] at k
    linarith only [k]
  · have anti := antitoneOn_of_deriv_nonpos (convex_Icc x m) (cont.mono (Icc_subset_Icc_left h0.le))
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t ⟨h0.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ⟨h0.trans ht.1, ht.2⟩).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (pos t ⟨h0.trans ht.1, ht.2⟩) (sub_nonpos.2 (le_trans (div_le_div_of_nonneg_right ?_ p.le) c))
        have := mul_le_mul_of_nonneg_left ht.1.le s0.le
        linarith only [this])
    have k := anti (left_mem_Icc.2 xm) (right_mem_Icc.2 xm) xm
    simp only [div_self p.ne'] at k
    have := betainc_le_one ha hb m0.le m1.le
    linarith only [k, this]

/-- Where the exponent is above 1190 the value is below `2^-1480`. -/
theorem inc_far (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : (a + b) * x ≤ a) (h : 1190 ≤ lPhi a b ((a + b) * x - a)) : betainc a b x ≤ 1 / 2 ^ 1480 := by
  refine (inc_chern ha hb h0 hx).trans ?_
  have l2 := Real.log_two_lt_d9
  rw [show (1 : ℝ) / 2 ^ 1480 = Real.exp (-(1480 * Real.log 2)) by rw [Real.exp_neg, show (1480 : ℝ) * Real.log 2 = ((1480 : ℕ) : ℝ) * Real.log 2
      by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, one_div]]
  exact Real.exp_le_exp.2 (by linarith only [l2, h])

end Mathri.Special.BetaincReg.F64
