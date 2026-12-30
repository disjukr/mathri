/-
Just above the mean, `0 < D ≤ 2^-106`: the function is that at the mean to `2^-100`, at least `44/100`, and the exponent nearly 0 (`mean_near`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta
import Mathri.Special.BetaincReg.F64.LowStep
import Mathri.Special.BetaincReg.F64.SReal
import Mathri.Special.BetaincReg.F64.MeanBd
import Mathri.Special.BetaincReg.F64.UniChain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.Special.BetaincReg

variable {a c D X : ℝ}

theorem phi_small (a0 : 8 ≤ a) (c0 : 8 ≤ c) (h : |D| ≤ 1 / 2 ^ 106) : |lPhi a c D| ≤ 1 / 2 ^ 210 := by
  have sm : ∀ {z U : ℝ}, 8 ≤ z → |U| = |D| / z → |z * (U - Real.log (1 + U))| ≤ 1 / 2 ^ 211 := fun {z U} hz hU => by
    have zp : 0 < z := by linarith only [hz]
    have u1 : |U| ≤ 1 / 2 ^ 109 := by
      rw [hU, div_le_iff₀ zp]
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 109)
      norm_num at h this ⊢; linarith only [h, this]
    have u2 : |U| ≤ 4097 / 65536 := u1.trans (by norm_num)
    have n := phi_near u2
    have p := (phP_lip (x := -U) (y := 0) (by rw [abs_neg]; linarith only [u2]) (by norm_num)).1
    have n2 : |U - Real.log (1 + U)| ≤ U ^ 2 := by
      have t := (abs_sub_abs_le_abs_sub (U - Real.log (1 + U)) (U ^ 2 * phP (-U))).trans n
      rw [abs_mul, abs_of_nonneg (sq_nonneg U)] at t
      have m := mul_le_mul_of_nonneg_left p (sq_nonneg U)
      norm_num at t; linarith only [t, m, sq_nonneg U]
    rw [abs_mul, abs_of_pos zp]
    refine (mul_le_mul_of_nonneg_left n2 zp.le).trans ?_
    rw [← sq_abs, hU, show z * (|D| / z) ^ 2 = |D| * (|D| / z) by field_simp, ← hU]
    exact (mul_le_mul h u1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have m2 := sm a0 (U := D / a) (by rw [abs_div, abs_of_pos (show 0 < a by linarith only [a0])])
  have m4 := sm c0 (U := -D / c) (by rw [abs_div, abs_neg, abs_of_pos (show 0 < c by linarith only [c0])])
  unfold lPhi
  exact ((abs_add_le _ _).trans (add_le_add m2 m4)).trans (by norm_num)

theorem mean_near (a0 : 8 ≤ a) (c0 : 8 ≤ c) (x0 : 0 < X) (x1 : X < 1) (hD : D = (a + c) * X - a) (d0 : 0 ≤ D) (d1 : D ≤ 1 / 2 ^ 106) :
    betainc a c (a / (a + c)) ≤ betainc a c X ∧ betainc a c X - betainc a c (a / (a + c)) ≤ 1 / 2 ^ 106 ∧ 44 / 100 ≤ betainc a c (a / (a + c)) := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have Cp := c_pos ap cp
  have cX : 0 < c * X := mul_pos cp x0
  have aY : 0 < a * (1 - X) := mul_pos ap (sub_pos.2 x1)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = c * X + a * (1 - X) := ⟨_, rfl⟩
  have Yp : 0 < Y := by rw [hY]; linarith only [cX, aY]
  obtain ⟨sx, -⟩ := ue_split ap cp x0 x1 hD (w := D / (c * X + a * (1 - X))) rfl
  rw [← hY] at sx
  have C1 : uc a c ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) a0
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) c0
    unfold uc; linarith only [h1, h2]
  have hC : D / Y ≤ 1 / 2 ^ 106 * uc a c := by
    have iY : 1 / Y ≤ uc a c := by
      unfold uc
      rw [div_le_iff₀ Yp, hY, show (1 / a + 1 / c) * (c * X + a * (1 - X)) = X + (1 - X) + 1 / a * (c * X) + 1 / c * (a * (1 - X)) by field_simp; ring]
      have := mul_pos (one_div_pos.2 ap) cX
      have := mul_pos (one_div_pos.2 cp) aY
      linarith
    have := mul_le_mul d1 iY (by positivity) (by positivity)
    rwa [mul_one_div] at this
  obtain ⟨s1, s2⟩ := mean_step a0 c0 (w := D / Y) (div_nonneg d0 Yp.le) (hC.trans (by norm_num; linarith only [C1]))
  have e0 : ux a c 0 = a / (a + c) := by unfold ux; simp
  rw [sx, e0] at s1 s2
  have sC : D / Y / √(uc a c) ≤ 1 / 2 ^ 106 := by
    have q0 := Real.sqrt_pos.2 Cp
    have q1 : √(uc a c) ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; exact C1.trans (by norm_num)
    have q2 := Real.mul_self_sqrt Cp.le
    rw [div_le_iff₀ q0]
    refine hC.trans ?_
    nth_rw 1 [← q2]
    have := mul_le_mul_of_nonneg_right q1 q0.le
    norm_num at this ⊢; linarith only [this, q0]
  refine ⟨s1, s2.trans sC, ?_⟩
  -- the other side of the mean
  have h := mean_le c0 a0
  have m0 : 0 < a / (a + c) := by positivity
  have m1 : a / (a + c) < 1 := by rw [div_lt_one (by positivity)]; linarith only [cp]
  have s := betainc_add_betainc ap cp m0.le m1.le
  rw [show 1 - a / (a + c) = c / (c + a) by field_simp; ring] at s
  have : betainc c a (c / (c + a)) ≤ 55 / 100 := h.trans (by split_ifs <;> norm_num)
  linarith only [s, this]

end Mathri.Special.BetaincReg.F64
