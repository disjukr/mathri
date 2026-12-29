/-
`Π(ν, φ) = sin φ·T - X(m/ν, φ)` for `0 < φ < π/2`, with the `T` that `tauB` computes (`tR`, `piT`), and what `T` is at most:
`2 cos φ/(|1 - ν sin²φ|·Δ)` for `ν ≥ 1` (`T_le`); before the pole it is at least `1/(Δ cos φ)` (`T_ge`).
-/
module

public import Mathri.Special.Ellint3.F32.Tau
public import Mathri.Special.Real.EllPTau
public import Mathri.Special.Real.EllPErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.Real _root_.Real

/-- `T`. -/
noncomputable def tR (ν m σ C Δ : ℝ) : ℝ :=
  if ν < 1 then arctan (bR ν m σ / (Δ * C)) / bR ν m σ else if ν = 1 then 1 / (Δ * C) else tL (bR ν m σ) (Δ * C)

variable {ν m φ : ℝ}

/-- An angle in `(0, π/2)`. -/
structure In0 (m φ : ℝ) : Prop extends Ang m φ where
  S0 : 0 < sin φ
  C0 : 0 < cos φ

theorem In0.D0 (h : In0 m φ) : 0 < dl m φ := Real.sqrt_pos.2 h.d

theorem In0.hD (h : In0 m φ) : dl m φ ^ 2 = 1 - m * sin φ ^ 2 := Real.sq_sqrt h.d.le

theorem In0.hC (_ : In0 m φ) : cos φ ^ 2 = 1 - sin φ ^ 2 := cos_sq' φ

/-- `b = √|K|·sin φ`. -/
private theorem b_div (h : In0 m φ) : (bR ν m (sin φ ^ 2) / sin φ) ^ 2 = |(ν - 1) * (1 - m / ν)| := by
  have := h.S0
  unfold bR
  rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]

private theorem b_pos (h : In0 m φ) (hν : ν ≠ 1) (hN : m / ν < 1) : 0 < bR ν m (sin φ ^ 2) := by
  have := h.S0
  exact Real.sqrt_pos.2 (mul_pos (abs_pos.2 (mul_ne_zero (sub_ne_zero.2 hν) (by linarith only [hN]))) (by positivity))

/-- Before the pole. -/
private theorem T_kA (h : In0 m φ) (n0 : ν ≠ 0) (hN : m / ν < 1) (hb : ν * sin φ ^ 2 < 1) :
    kA (-((ν - 1) * (1 - m / ν))) (tT m φ) = sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) := by
  have E0 : 0 < dl m φ * cos φ := mul_pos h.D0 h.C0
  have N0 : 0 < 1 - m / ν := by linarith only [hN]
  unfold tR tT
  rcases lt_trichotomy ν 1 with q | q | q
  · rw [ite_eq_left q, show -((ν - 1) * (1 - m / ν)) = (bR ν m (sin φ ^ 2) / sin φ) ^ 2 by
      rw [b_div h, abs_of_neg (mul_neg_of_neg_of_pos (by linarith only [q]) N0)]]
    exact kA_atan (b_pos h q.ne hN) h.S0 E0
  · rw [ite_eq_right q.not_lt, ite_eq_left q, q, sub_self, zero_mul, neg_zero, kA_zero, mul_one_div]
  · rw [ite_eq_right q.not_gt, ite_eq_right q.ne', show -((ν - 1) * (1 - m / ν)) = -(bR ν m (sin φ ^ 2) / sin φ) ^ 2 by
      rw [b_div h, abs_of_pos (mul_pos (by linarith only [q]) N0)]]
    refine kA_log (b_pos h q.ne' hN) h.S0 ((sq_lt_sq₀ (Real.sqrt_nonneg _) E0.le).1 ?_)
    have e := sq_diff n0 h.hC h.hD
    have y0 : 0 < 1 - m / ν * sin φ ^ 2 := h.d.trans_le (dl_le_pN h.m0 q.le φ)
    have := mul_pos (by linarith only [hb] : 0 < 1 - ν * sin φ ^ 2) y0
    rw [Real.sq_sqrt (by positivity), abs_of_pos (mul_pos (by linarith only [q]) N0)]
    linarith only [e, this]

/-- Past it. -/
private theorem pvd (h : In0 m φ) (hν : 1 < ν) (hw : 1 < ν * sin φ ^ 2) : PVd ν m √((ν - 1) * (1 - m / ν)) φ := by
  have N0 : 0 < 1 - m / ν := by have := (div_lt_one (by linarith only [hν])).2 (h.m1.trans_lt hν); linarith only [this]
  have k := mul_pos (by linarith only [hν] : 0 < ν - 1) N0
  exact ⟨h.m0, h.m1.trans_lt hν, hν, h.p0, h.p1, h.d, Real.sqrt_pos.2 k, Real.sq_sqrt k.le, hw⟩

private theorem T_pL (h : In0 m φ) (hν : 1 < ν) (hw : 1 < ν * sin φ ^ 2) :
    pL m √((ν - 1) * (1 - m / ν)) φ = sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) := by
  have p := pvd h hν hw
  have E0 : 0 < dl m φ * cos φ := mul_pos h.D0 h.C0
  have n0 : ν ≠ 0 := by linarith only [hν]
  have N0 : 0 < 1 - m / ν := by have := (div_lt_one (by linarith only [hν])).2 p.mn; linarith only [this]
  have e : bR ν m (sin φ ^ 2) = √((ν - 1) * (1 - m / ν)) * sin φ := by
    unfold bR
    rw [abs_of_pos (mul_pos (by linarith only [hν]) N0), Real.sqrt_mul (mul_pos (by linarith only [hν]) N0).le, Real.sqrt_sq h.S0.le]
  unfold tR
  rw [ite_eq_right hν.not_gt, ite_eq_right hν.ne', e]
  refine pL_log p h.S0 E0 ((sq_lt_sq₀ E0.le (mul_nonneg p.p0.le h.S0.le)).1 ?_)
  have e := sq_diff n0 h.hC h.hD
  have y0 : 0 < 1 - m / ν * sin φ ^ 2 := h.d.trans_le (dl_le_pN h.m0 hν.le φ)
  have := mul_pos (by linarith only [hw] : 0 < ν * sin φ ^ 2 - 1) y0
  rw [mul_pow √_, Real.sq_sqrt (mul_pos (by linarith only [hν]) N0).le]
  linarith only [e, this]

/-- **The two parts.** -/
theorem piT (h : In0 m φ) (n0 : ν ≠ 0) (hN : m / ν < 1) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    incP ν m φ = sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) - incX (m / ν) m φ := by
  rcases lt_or_gt_of_ne hw with q | q
  · have w1 : 1 < ν * sin φ ^ 2 := by linarith only [q]
    have hν : 1 < ν := by
      by_contra t
      have a := mul_le_mul_of_nonneg_right (not_lt.1 t) (sq_nonneg (sin φ))
      linarith only [a, w1, sin_sq_le_one φ]
    rw [← T_pL h hν w1]; exact incP_L (pvd h hν w1)
  · rw [← T_kA h n0 hN (by linarith only [q])]; exact incP_T n0 hN (by linarith only [q]) h.toAng h.C0

theorem T_le (h : In0 m φ) (hν : 1 ≤ ν) (hN : m / ν < 1) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) ≤ 2 * (sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ)) := by
  have n0 : ν ≠ 0 := by linarith only [hν]
  rcases lt_or_gt_of_ne hw with q | q
  · have w1 : 1 < ν * sin φ ^ 2 := by linarith only [q]
    have hν : 1 < ν := lt_of_le_of_ne hν fun t => by rw [← t, one_mul] at w1; exact absurd (sin_sq_le_one φ) (not_le.2 w1)
    rw [← T_pL h hν w1, abs_of_neg q, neg_sub]; exact (pL_le (pvd h hν w1)).2
  · rw [← T_kA h n0 hN (by linarith only [q]), abs_of_pos q]
    have := kA_le hν hN (by linarith only [q]) h.toAng h.C0
    have p : 0 ≤ sin φ * cos φ / ((1 - ν * sin φ ^ 2) * dl m φ) := by have := h.S0; have := h.C0; have := h.D0; positivity
    linarith only [this, p]

theorem T_nn (h : In0 m φ) (hN : m / ν < 1) : 0 ≤ tR ν m (sin φ ^ 2) (cos φ) (dl m φ) := by
  have E0 : 0 < dl m φ * cos φ := mul_pos h.D0 h.C0
  unfold tR
  split_ifs with a b
  · have := b_pos h a.ne hN
    exact div_nonneg (arctan_nonneg.2 (by positivity)) this.le
  · positivity
  · have := b_pos h b hN
    refine div_nonneg (log_nonneg ?_) (by positivity)
    have : 0 ≤ 2 * min (bR ν m (sin φ ^ 2)) (dl m φ * cos φ) * (max (bR ν m (sin φ ^ 2)) (dl m φ * cos φ) + min (bR ν m (sin φ ^ 2)) (dl m φ * cos φ)) /
        |(dl m φ * cos φ) ^ 2 - bR ν m (sin φ ^ 2) ^ 2| := by
      have := le_min this.le E0.le
      have := this.trans min_le_max
      positivity
    linarith only [this]

theorem T_ge (h : In0 m φ) (hν : 1 ≤ ν) (hN : m / ν < 1) (hb : ν * sin φ ^ 2 < 1) : sin φ / (dl m φ * cos φ) ≤ sin φ * tR ν m (sin φ ^ 2) (cos φ) (dl m φ) := by
  have n0 : ν ≠ 0 := by linarith only [hν]
  have D0 := h.D0
  have C0 := h.C0
  rw [← T_kA h n0 hN hb]
  have t0 : 0 ≤ tT m φ := div_nonneg h.S0.le (by positivity)
  have K0 : 0 ≤ (ν - 1) * (1 - m / ν) := mul_nonneg (by linarith only [hν]) (by linarith only [hN])
  have y0 : 0 < 1 - m / ν * sin φ ^ 2 := h.d.trans_le (dl_le_pN h.m0 hν φ)
  have kp : 0 < 1 + -((ν - 1) * (1 - m / ν)) * tT m φ ^ 2 := by
    rw [tT_k n0 h.toAng C0]; exact div_pos (mul_pos (by linarith only [hb]) y0) (by positivity)
  have c1 : IntervalIntegrable (fun u : ℝ => (1 + -((ν - 1) * (1 - m / ν)) * u ^ 2)⁻¹) MeasureTheory.volume 0 (tT m φ) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_)
    rw [Set.uIcc_of_le t0] at hu
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) K0
    exact (show 0 < 1 + -((ν - 1) * (1 - m / ν)) * u ^ 2 by linarith only [this, kp]).ne'
  have := intervalIntegral.integral_mono_on t0 (intervalIntegrable_const (c := (1 : ℝ))) c1 fun u hu => by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) K0
    refine (one_le_inv₀ (by linarith only [a, kp])).2 ?_
    have := mul_nonneg K0 (sq_nonneg u)
    linarith only [this]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at this
  exact this

/-- `Π` is the limit it is defined by. -/
theorem lim0 (h : In0 m φ) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    Filter.Tendsto (cutP ν m φ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m φ)) := by
  rcases lt_or_gt_of_ne hw with q | q
  · have w1 : 1 < ν * sin φ ^ 2 := by linarith only [q]
    have hν : 1 < ν := by
      by_contra t
      have a := mul_le_mul_of_nonneg_right (not_lt.1 t) (sq_nonneg (sin φ))
      linarith only [a, w1, sin_sq_le_one φ]
    have p := pvd h hν w1
    rw [p.incP]; exact p.cutP
  · exact (incP_int h.toAng (by linarith only [q])).2.2

end Mathri.Special.Ellint3.F32
