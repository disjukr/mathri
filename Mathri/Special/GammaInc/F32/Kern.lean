/-
What the programs called give on what they are called with: `exp` (`ex_rt`) and `log` (`lg_ab`).
-/
module

public import Mathri.Special.GammaInc.F32.Fn
public import Mathri.Special.GammaInc.Rt
public import Mathri.Special.GammaInc.LoopsErr
public import Mathri.Special.GammaInc.Cmp
public import Mathri.Exp.Spec
public import Mathri.Expm1.Spec
public import Mathri.Log.Spec
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem nr_rt {n : ℕ} {X : Binary64} {x : ℝ} (h : Nr n X x) (hx : 0 ≤ x) (k : ℕ) : Rt (n / 2 ^ 52) k X x :=
  ⟨h.1, hx, h.2.2.trans (by linarith only [eta_pos k])⟩

/-- What is needed of the programs called. -/
structure KerOK (K : Ker) : Prop where
  ex : Exp.ExpSpec64 K.ex.run 0
  em : Expm1.Expm1Spec64 K.em.run 0
  lg : Log.LogSpec64 K.lg.run 0

private theorem small74 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `exp` of something within `d` of `t`. -/
theorem ex_rt {K : Ker} (hK : KerOK K) {T : Binary64} {t d : ℝ} (fT : Fin64 T) (h : |val T - t| ≤ d) (hd : d ≤ 1 / 2 ^ 25)
    (ht : t ≤ 600) : Rt (d + 1 / 2 ^ 48) 0 (K.ex.run T) (Real.exp t) := by
  have l2 := Real.log_two_gt_d9
  have d0 : 0 ≤ d := (abs_nonneg _).trans h
  have h1 := abs_le.1 h
  have hd' : d ≤ 1 := hd.trans (by norm_num)
  obtain ⟨f, g⟩ := hK.ex.1 T fT (by linarith only [h1.2, hd', ht, l2])
  have p := Real.exp_pos t
  have u := ulp64_le (Real.exp (val T))
  rw [abs_of_pos (Real.exp_pos _)] at u
  rw [zpow_zero, one_mul] at g
  have e : Real.exp (val T) = Real.exp t * Real.exp (val T - t) := by rw [← Real.exp_add]; ring_nf
  have k := Real.abs_exp_sub_one_le (x := val T - t) (h.trans hd')
  have k2 : |Real.exp (val T - t) - 1| ≤ d + d ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := val T - t) (h.trans hd')
    have q := abs_add_le (Real.exp (val T - t) - 1 - (val T - t)) (val T - t)
    rw [sub_add_cancel] at q
    have s := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at s
    linarith only [this, q, s, h]
  have k3 : d ^ 2 ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul hd hd d0 (by norm_num); norm_num at this ⊢; rw [pow_two]; exact this
  have m : |Real.exp (val T) - Real.exp t| ≤ (d + 1 / 2 ^ 50) * Real.exp t := by
    rw [e, show Real.exp t * Real.exp (val T - t) - Real.exp t = (Real.exp (val T - t) - 1) * Real.exp t by ring, abs_mul, abs_of_pos p]
    exact mul_le_mul_of_nonneg_right (by linarith only [k2, k3]) p.le
  refine ⟨f, p.le, ?_⟩
  have s := abs_sub_le (val (K.ex.run T)) (Real.exp (val T)) (Real.exp t)
  have m2 := (abs_le.1 m).2
  have n0 := eta_ge 0
  have n1 := eta_pos 0
  have m3 := mul_le_mul_of_nonneg_right hd' p.le
  have s74 := small74
  generalize Real.exp (val T) = E at *
  generalize Real.exp t = F at *
  generalize eta 0 = n at *
  generalize (1 : ℝ) / 2 ^ 1074 = z at *
  generalize (1 : ℝ) / 2 ^ 1000 = z' at *
  norm_num at g u s m m2 n0 ⊢
  linarith only [g, u, s, m, m2, m3, n0, n1, s74, p]

/-- `log`, on the arguments met. -/
theorem lg_ab {K : Ker} (hK : KerOK K) {X : Binary64} (fX : Fin64 X) (h0 : 0 < val X) :
    Fin64 (K.lg.run X) ∧ |val (K.lg.run X) - Real.log (val X)| ≤ 1 / 2 ^ 52 * |Real.log (val X)| + 1 / 2 ^ 1000 := by
  obtain ⟨f, g⟩ := hK.lg.1 X fX h0
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul] at g
  exact g.trans ((ulp64_le _).trans (add_le_add le_rfl small74))

/-- `log x` for `2^-150 ≤ x ≤ 2^128`. -/
theorem log104 {x : ℝ} (h1 : 1 / 2 ^ 150 ≤ x) (h2 : x ≤ 2 ^ 128) : |Real.log x| ≤ 104 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  have l2 := Real.log_two_lt_d9
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l2]
  · have := Real.log_le_log x0 h2
    rw [Real.log_pow] at this
    push_cast at this; linarith only [this, l2]

end Mathri.Special.GammaInc.F32
