/-
The uniform form of `I_x(a, b)`, `a, b ≥ 8`: with `c = 1/a + 1/b`, `m = (b-a)/(a+b)`, `x = a(1+w)/(a(1+w) + b(1-w))`, `-1/3 ≤ w ≤ 0`,

    E = (a+b)·log(1-m·w) - a·log(1+w) - b·log(1-w),      I ≈ erfc(√E)/2 + e^(-E)·√(c/2π)·sR(c, w, m),

within `2^-26·I` (`unif`). The derivatives in `w` of both sides are `2·e^(-E)/√(2πc)/(1-w²)` times `G = Γ*(a+b)/(Γ*(a)·Γ*(b))` and
its approximation, near each other by `s_spec`; at `w = -1/3` the fraction of 8 terms (`acc8`) and `edge_j` compare the two sides. For
`0 ≤ w ≤ 1/3` the same for `1 - I` (`unif'`), since `sR` is odd in `(w, m)`.
-/
module

public import Mathri.Special.BetaincReg.UniG
public import Mathri.Special.BetaincReg.Cmp
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Special.BetaincReg.Edge
import Mathri.Special.GammaInc.Uniform
import Mathri.Real.Erfcx
import Mathri.Real.Stirling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set Mathri.Special.GammaInc

/-- `1/a + 1/b`. -/
noncomputable def uc (a b : ℝ) : ℝ := 1 / a + 1 / b
/-- `(b-a)/(a+b)`. -/
noncomputable def um (a b : ℝ) : ℝ := (b - a) / (a + b)
/-- `x` from `w`. -/
noncomputable def ux (a b w : ℝ) : ℝ := a * (1 + w) / (a * (1 + w) + b * (1 - w))
/-- The exponent. -/
noncomputable def ue (a b w : ℝ) : ℝ := (a + b) * Real.log (1 - w * um a b) - a * Real.log (1 + w) - b * Real.log (1 - w)
/-- The approximation. -/
noncomputable def ua (a b w : ℝ) : ℝ :=
  erfc √(ue a b w) / 2 + Real.exp (-ue a b w) * √(uc a b / (2 * Real.pi)) * sR (uc a b) w (um a b)

section
variable {a b w : ℝ}

private theorem c_pos (ha : 0 < a) (hb : 0 < b) : 0 < uc a b := by unfold uc; positivity
private theorem m_bd (ha : 0 < a) (hb : 0 < b) : -1 < um a b ∧ um a b < 1 := by
  have r0 : 0 < a + b := by positivity
  unfold um
  exact ⟨by rw [lt_div_iff₀ r0]; linarith only [hb], by rw [div_lt_iff₀ r0]; linarith only [ha]⟩

/-- `1 - m·w ≥ 1 - |w|`. -/
private theorem d_lo (ha : 0 < a) (hb : 0 < b) (h0 : w ≤ 0) : 1 + w ≤ 1 - w * um a b := by
  obtain ⟨m0, m1⟩ := m_bd ha hb
  nlinarith only [mul_nonneg (neg_nonneg.2 h0) (by linarith only [m0] : 0 ≤ 1 + um a b)]

private theorem den_eq (ha : 0 < a) (hb : 0 < b) (w : ℝ) : a * (1 + w) + b * (1 - w) = (a + b) * (1 - w * um a b) := by
  unfold um; field_simp; ring

private theorem ue_zero (a b : ℝ) : ue a b 0 = 0 := by simp [ue]

private theorem ue_der (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w ≤ 0) :
    HasDerivAt (ue a b) (4 * w / (uc a b * ((1 - w * um a b) * (1 - w * w)))) w := by
  have p : 0 < 1 + w := by linarith only [h1]
  have q : 0 < 1 - w := by linarith only [h0]
  have d : 0 < 1 - w * um a b := p.trans_le (d_lo ha hb h0)
  have d1 := (((hasDerivAt_id w).mul_const (um a b)).const_sub 1).log d.ne'
  have d2 := ((hasDerivAt_id w).const_add 1).log p.ne'
  have d3 := ((hasDerivAt_id w).const_sub 1).log q.ne'
  refine (((d1.const_mul (a + b)).sub (d2.const_mul a)).sub (d3.const_mul b)).congr_deriv ?_
  simp only [id]
  have e : 1 - w * w = (1 + w) * (1 - w) := by ring
  have D : 1 - w * um a b = (a * (1 + w) + b * (1 - w)) / (a + b) := by rw [den_eq ha hb]; field_simp
  have D0 : 0 < a * (1 + w) + b * (1 - w) := by positivity
  rw [e, D]
  unfold uc um
  field_simp
  ring

/-- A function that decreases to 0 is not negative. -/
private theorem cmp0 {f f' : ℝ → ℝ} (hd : ∀ t ∈ Icc (-(1 / 3)) 0, HasDerivAt f (f' t) t) (hf : ∀ t ∈ Icc (-(1 / 3) : ℝ) 0, f' t ≤ 0)
    (h : f 0 = 0) (hw : w ∈ Icc (-(1 / 3)) 0) : 0 ≤ f w := by
  have := antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 3) : ℝ) 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hf t (interior_subset ht))
  rw [← h]; exact this hw ⟨by norm_num, le_rfl⟩ hw.2

/-- `E ≥ w²/(2c·(1-mw)²)`. -/
private theorem ue_lo (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Icc (-(1 / 3)) 0) :
    w ^ 2 / (2 * uc a b * (1 - w * um a b) ^ 2) ≤ ue a b w := by
  have c0 := c_pos ha hb
  have dd : ∀ t ∈ Icc (-(1 / 3) : ℝ) 0, 2 / 3 ≤ 1 - t * um a b := fun t ht => by
    linarith only [ht.1, d_lo ha hb ht.2]
  have := cmp0 (w := w) (f := fun t => ue a b t - t ^ 2 / (2 * uc a b * (1 - t * um a b) ^ 2))
    (f' := fun t => 4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t))) - t / (uc a b * (1 - t * um a b) ^ 3)) ?_ ?_ ?_ hw
  · linarith only [this]
  · intro t ht
    have d0 : 0 < 1 - t * um a b := by linarith only [dd t ht]
    have d1 := (((hasDerivAt_id t).mul_const (um a b)).const_sub 1).pow 2
    have d2 := ((hasDerivAt_id t).pow 2).div (d1.const_mul (2 * uc a b)) (by simp only [Pi.pow_apply, id]; positivity)
    refine ((ue_der ha hb (by linarith only [ht.1]) ht.2).sub d2).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    push_cast
    have e : 1 - t * um a b ≠ 0 := d0.ne'
    field_simp
    ring
  · intro t ht
    have d0 := dd t ht
    have e0 : 0 < 1 - t * t := by nlinarith only [ht.1, ht.2]
    have d3 : 0 < 1 - t * um a b := by linarith only [d0]
    have k : 1 / (uc a b * (1 - t * um a b) ^ 3) ≤ 4 / (uc a b * ((1 - t * um a b) * (1 - t * t))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 - t * t ≤ 4 * (1 - t * um a b) ^ 2 := by nlinarith only [d0, mul_self_nonneg t]
      have := mul_le_mul_of_nonneg_left h1 (mul_pos c0 d3).le
      linarith only [this]
    have := mul_le_mul_of_nonpos_left k ht.2
    have e1 : t * (4 / (uc a b * ((1 - t * um a b) * (1 - t * t)))) = 4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t))) := by ring
    have e2 : t * (1 / (uc a b * (1 - t * um a b) ^ 3)) = t / (uc a b * (1 - t * um a b) ^ 3) := by ring
    rw [e1, e2] at this
    linarith only [this]
  · simp [ue_zero]

private theorem ue_pos (ha : 0 < a) (hb : 0 < b) (h1 : -(1 / 3) ≤ w) (h0 : w < 0) : 0 < ue a b w := by
  have c0 := c_pos ha hb
  have : 0 < 1 - w * um a b := by linarith only [h1, d_lo ha hb h0.le]
  have h2 : 0 < w ^ 2 := by have := h0.ne; positivity
  exact lt_of_lt_of_le (by positivity) (ue_lo ha hb ⟨h1, h0.le⟩)

/-- **The exponent as the program has it.** -/
theorem ue_near (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Icc (-(1 / 3)) 0) :
    |2 * w ^ 2 / (uc a b * yR w (um a b) ^ 2) - ue a b w| ≤ 1 / 2 ^ 30 * ue a b w := by
  have c0 := c_pos ha hb
  obtain ⟨m0, m1⟩ := m_bd ha hb
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ 1 / 2 ^ 30 * ue a b w - s * (2 * w ^ 2 / (uc a b * yR w (um a b) ^ 2) - ue a b w) := by
    intro s hs
    have H : ∀ t ∈ Icc (-(1 / 3) : ℝ) 0, ∃ y', HasDerivAt (fun w => yR w (um a b)) y' t ∧
      |(yR t (um a b) - t * y') * ((1 - t * um a b) * (1 - t * t)) - yR t (um a b) ^ 3| ≤ yR t (um a b) ^ 3 / 2 ^ 30 ∧ 0 < yR t (um a b) :=
      fun t ht => y_spec ht.2 ht.1 m0 m1
    choose! y' hy H1 y0 using H
    refine cmp0 (w := w) (f := fun w => 1 / 2 ^ 30 * ue a b w - s * (2 * w ^ 2 / (uc a b * yR w (um a b) ^ 2) - ue a b w))
      (f' := fun t => 1 / 2 ^ 30 * (4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t)))) -
      s * (4 * t * (yR t (um a b) - t * y' t) / (uc a b * yR t (um a b) ^ 3) - 4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t))))) ?_ ?_ ?_ hw
    · intro t ht
      have d := ue_der ha hb (by linarith only [ht.1]) ht.2
      have yp := y0 t ht
      have d2 := (((hasDerivAt_id t).pow 2).const_mul 2).div (((hy t ht).pow 2).const_mul (uc a b)) (by simp only [Pi.pow_apply]; positivity)
      refine ((d.const_mul _).sub ((d2.sub d).const_mul s)).congr_deriv ?_
      simp only [id, Pi.pow_apply]
      push_cast
      generalize yR t (um a b) = y at *
      field_simp
      ring
    · intro t ht
      have yp := y0 t ht
      have d3 : 0 < 1 - t * um a b := by linarith only [ht.1, d_lo ha hb ht.2]
      have e0 : 0 < 1 - t * t := by nlinarith only [ht.1, ht.2]
      have h := H1 t ht
      set M := (1 - t * um a b) * (1 - t * t) with hM
      have M0 : 0 < M := by positivity
      generalize yR t (um a b) = y at *
      have e : 1 / 2 ^ 30 * (4 * t / (uc a b * M)) - s * (4 * t * (y - t * y' t) / (uc a b * y ^ 3) - 4 * t / (uc a b * M)) =
          4 * t / (uc a b * M * y ^ 3) * (y ^ 3 / 2 ^ 30 - s * ((y - t * y' t) * M - y ^ 3)) := by
        field_simp
      rw [e]
      have k := le_abs_self (s * ((y - t * y' t) * M - y ^ 3))
      rw [abs_mul, hs, one_mul] at k
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) (by positivity)) (by linarith only [k, h])
    · simp [ue_zero]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

/-- **The density.** -/
theorem dn_ux (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w ≤ 0) :
    dn a b (ux a b w) = Real.exp (-ue a b w) * Real.exp (lg a b) / √(2 * Real.pi * uc a b) := by
  have p : 0 < 1 + w := by linarith only [h1]
  have q : 0 < 1 - w := by linarith only [h0]
  have d : 0 < 1 - w * um a b := p.trans_le (d_lo ha hb h0)
  have r0 : 0 < a + b := by positivity
  have pi0 := Real.pi_pos
  have ga := Real.Gamma_pos_of_pos ha
  have gb := Real.Gamma_pos_of_pos hb
  have gr := Real.Gamma_pos_of_pos r0
  have ex : ux a b w = a * (1 + w) / ((a + b) * (1 - w * um a b)) := by rw [ux, den_eq ha hb]
  have ey : 1 - ux a b w = b * (1 - w) / ((a + b) * (1 - w * um a b)) := by
    rw [ex, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), ← den_eq ha hb]; ring
  have ec : uc a b = (a + b) / (a * b) := by unfold uc; field_simp; ring
  have sq : √(2 * Real.pi * uc a b) = Real.exp ((Real.log (2 * Real.pi) + (Real.log (a + b) - (Real.log a + Real.log b))) / 2) := by
    rw [ec, Real.exp_half, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log ha, Real.exp_log hb,
      Real.exp_log r0]
  unfold dn ProbabilityTheory.beta
  rw [ey, ex, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), sq,
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' p.ne',
    Real.log_mul hb.ne' q.ne', Real.log_mul r0.ne' d.ne']
  have g : Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) =
      Real.exp (Real.log (Real.Gamma a) + Real.log (Real.Gamma b) - Real.log (Real.Gamma (a + b))) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log ga, Real.exp_log gb, Real.exp_log gr]
  rw [g, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_sub]
  congr 1
  unfold lg lnG ue Mathri.Real.stirMain
  ring

private theorem ux_mem (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w ≤ 0) : 0 < ux a b w ∧ ux a b w < 1 := by
  have p : 0 < 1 + w := by linarith only [h1]
  have q : 0 < 1 - w := by linarith only [h0]
  unfold ux
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith only [mul_pos hb q]⟩

/-- `e^(-E)/√(2πc)`. -/
private noncomputable def ud (a b w : ℝ) : ℝ := Real.exp (-ue a b w) / √(2 * Real.pi * uc a b)

private theorem ud_pos (ha : 0 < a) (hb : 0 < b) : 0 < ud a b w := by
  have := c_pos ha hb
  have := Real.pi_pos
  unfold ud; positivity

private theorem inc_ux (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w ≤ 0) :
    HasDerivAt (fun w => betainc a b (ux a b w))
      (ud a b w / ((1 - w * um a b) * (1 - w * w)) * (2 * Real.exp (lg a b) * (1 - w * um a b))) w := by
  have p : 0 < 1 + w := by linarith only [h1]
  have q : 0 < 1 - w := by linarith only [h0]
  have d : 0 < 1 - w * um a b := p.trans_le (d_lo ha hb h0)
  obtain ⟨x0, x1⟩ := ux_mem ha hb h1 h0
  have D0 : 0 < a * (1 + w) + b * (1 - w) := by positivity
  have n1 := ((hasDerivAt_id w).const_add 1).const_mul a
  have n2 := ((hasDerivAt_id w).const_sub 1).const_mul b
  have dx := n1.div (n1.add n2) D0.ne'
  have h := (inc_der (b := b) ha x0 x1).comp w dx
  refine h.congr_deriv ?_
  rw [dn_ux ha hb h1 h0]
  have ey : 1 - ux a b w = b * (1 - w) / (a * (1 + w) + b * (1 - w)) := by unfold ux; field_simp; ring
  have e : 1 - w * w = (1 + w) * (1 - w) := by ring
  rw [ey, ux, e]
  simp only [id, Pi.add_apply]
  unfold ud
  have s0 : 0 < √(2 * Real.pi * uc a b) := Real.sqrt_pos.2 (by have := c_pos ha hb; have := Real.pi_pos; positivity)
  generalize √(2 * Real.pi * uc a b) = S at *
  generalize Real.exp (-ue a b w) = X
  generalize Real.exp (lg a b) = Y
  generalize 1 - w * um a b = d at *
  field_simp
  ring

/-- `|w|·√(2/(cE))`, for `w < 0`. -/
private noncomputable def uy (a b w : ℝ) : ℝ := -w * √2 / (√(ue a b w) * √(uc a b))

private theorem ua_der (ha : 0 < a) (hb : 0 < b) (h1 : -(1 / 3) < w) (h0 : w < 0) {s' : ℝ}
    (hs : HasDerivAt (fun w => sR (uc a b) w (um a b)) s' w) :
    HasDerivAt (ua a b) (ud a b w / ((1 - w * um a b) * (1 - w * w)) *
      (2 * uy a b w + uc a b * ((1 - w * um a b) * (1 - w * w) * s') - 4 * (w * sR (uc a b) w (um a b)))) w := by
  have c0 := c_pos ha hb
  have pi0 := Real.pi_pos
  have e0 := ue_pos ha hb h1.le h0
  have d := ue_der ha hb (by linarith only [h1]) h0.le
  have d3 : 0 < 1 - w * um a b := by linarith only [h1, d_lo ha hb h0.le]
  have f0 : 0 < 1 - w * w := by nlinarith only [h1, h0]
  have k1 := ((hasDerivAt_erfc √(ue a b w)).comp w (d.sqrt e0.ne')).div_const 2
  have k2 := ((d.neg.exp).mul_const √(uc a b / (2 * Real.pi))).mul hs
  refine (k1.add k2).congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [Real.sq_sqrt e0.le]
  have a1 : √(uc a b / (2 * Real.pi)) = √(uc a b) / (√2 * √Real.pi) := by rw [Real.sqrt_div c0.le, Real.sqrt_mul (by norm_num)]
  have a2 : √(2 * Real.pi * uc a b) = √2 * √Real.pi * √(uc a b) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  unfold ud uy
  rw [a1, a2]
  have q1 : 0 < √(ue a b w) := Real.sqrt_pos.2 e0
  have q2 : 0 < √(uc a b) := Real.sqrt_pos.2 c0
  have q3 : 0 < √Real.pi := Real.sqrt_pos.2 pi0
  have q4 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have r2 : √(uc a b) ^ 2 = uc a b := Real.sq_sqrt c0.le
  have r4 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M := (1 - w * um a b) * (1 - w * w) with hM
  have M0 : 0 < M := by positivity
  generalize √(ue a b w) = q at *
  generalize √(uc a b) = k at *
  generalize √Real.pi = p at *
  generalize √(2 : ℝ) = t at *
  generalize Real.exp (-ue a b w) = X at *
  generalize sR (uc a b) w (um a b) = S at *
  rw [← r2]
  field_simp
  ring

/-- `Y` against `yR`, and its size. -/
private theorem uy_near (ha : 0 < a) (hb : 0 < b) (h1 : -(1 / 3) ≤ w) (h0 : w < 0) :
    |uy a b w - yR w (um a b)| ≤ 1 / 2 ^ 30 * yR w (um a b) ∧ yR w (um a b) ≤ 201 / 100 * (1 - w * um a b) := by
  have c0 := c_pos ha hb
  have e0 := ue_pos ha hb h1 h0
  obtain ⟨m0, m1⟩ := m_bd ha hb
  obtain ⟨-, -, -, y0⟩ := y_spec h0.le h1 m0 m1
  have hn := ue_near ha hb ⟨h1, h0.le⟩
  have hl := ue_lo ha hb ⟨h1, h0.le⟩
  have d0 : 0 < 1 - w * um a b := by linarith only [h1, d_lo ha hb h0.le]
  have Y0 : 0 < uy a b w := by
    have : 0 < -w := by linarith only [h0]
    unfold uy; positivity
  have e : uy a b w ^ 2 * (uc a b * ue a b w) = 2 * w ^ 2 := by
    unfold uy
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt e0.le, Real.sq_sqrt c0.le, Real.sq_sqrt (by norm_num)]
    field_simp
  generalize uy a b w = Y at *
  generalize yR w (um a b) = y at *
  generalize ue a b w = E at *
  generalize uc a b = c at *
  generalize 1 - w * um a b = d at *
  have hY : Y ≤ 2 * d := by
    have : Y ^ 2 ≤ (2 * d) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hl
      have cE : 0 < c * E := by positivity
      refine le_of_mul_le_mul_right ?_ cE
      rw [e]; linarith only [hl]
    exact (pow_le_pow_iff_left₀ Y0.le (by positivity) two_ne_zero).1 this
  have h2 : |Y ^ 2 - y ^ 2| ≤ 1 / 2 ^ 30 * y ^ 2 := by
    have e2 : Y ^ 2 - y ^ 2 = y ^ 2 / E * (2 * w ^ 2 / (c * y ^ 2) - E) := by rw [← e]; field_simp
    rw [e2, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h3 : |Y - y| ≤ 1 / 2 ^ 30 * y := by
    have e3 : Y ^ 2 - y ^ 2 = (Y - y) * (Y + y) := by ring
    rw [e3, abs_mul, abs_of_pos (by positivity : 0 < Y + y)] at h2
    have h4 := mul_le_mul_of_nonneg_left (by linarith only [Y0] : y ≤ Y + y) (abs_nonneg (Y - y))
    refine le_of_mul_le_mul_right ?_ y0
    linarith only [h2, h4]
  refine ⟨h3, ?_⟩
  have := (abs_le.1 h3).1
  linarith only [this, hY, d0, y0]

/-- The derivatives. -/
private theorem der_near (ha : 8 ≤ a) (hb : 8 ≤ b) (h1 : -(1 / 3) < w) (h0 : w < 0) : ∃ A I, HasDerivAt (ua a b) A w ∧
    HasDerivAt (fun w => betainc a b (ux a b w)) I w ∧ |A - I| ≤ 1 / 2 ^ 26 * I := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  obtain ⟨m0, m1⟩ := m_bd a0 b0
  have c0 := c_pos a0 b0
  have c1 : uc a b ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num) ha
    have h2 := one_div_le_one_div_of_le (by norm_num) hb
    unfold uc; linarith only [h1, h2]
  obtain ⟨s', hs, H⟩ := s_spec h0.le h1 m0 m1 c0.le c1
  refine ⟨_, _, ua_der a0 b0 h1 h0 hs, inc_ux a0 b0 (by linarith only [h1]) h0.le, ?_⟩
  obtain ⟨y1, y2⟩ := uy_near a0 b0 h1.le h0
  obtain ⟨g1, g2⟩ := g_near ha hb
  have d3 : 0 < 1 - w * um a b := by linarith only [h1, d_lo a0 b0 h0.le]
  have f0 : 0 < 1 - w * w := by nlinarith only [h1, h0]
  have u0 : 0 < ud a b w / ((1 - w * um a b) * (1 - w * w)) := div_pos (ud_pos a0 b0) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_pos u0]
  suffices h : |2 * uy a b w + uc a b * ((1 - w * um a b) * (1 - w * w) * s') - 4 * (w * sR (uc a b) w (um a b)) -
      2 * Real.exp (lg a b) * (1 - w * um a b)| ≤ 1 / 2 ^ 26 * (2 * Real.exp (lg a b) * (1 - w * um a b)) from
    (mul_le_mul_of_nonneg_left h u0.le).trans (le_of_eq (by ring))
  change |gR (uc a b) (um a b) - _| ≤ _ at g1
  generalize gR (uc a b) (um a b) = g at *
  generalize Real.exp (lg a b) = G at *
  generalize uc a b * ((1 - w * um a b) * (1 - w * w) * s') = P at *
  generalize 4 * (w * sR (uc a b) w (um a b)) = Q at *
  generalize uy a b w = Y at *
  generalize yR w (um a b) = y at *
  generalize 1 - w * um a b = d at *
  have l : ∀ {z e : ℝ}, |z| ≤ e → -e ≤ z ∧ z ≤ e := fun h => abs_le.1 h
  obtain ⟨H1, H2⟩ := l H
  obtain ⟨y3, y4⟩ := l y1
  obtain ⟨g3, g4⟩ := l g1
  have t1 := mul_le_mul_of_nonneg_right g3 d3.le
  have t2 := mul_le_mul_of_nonneg_right g4 d3.le
  have t3 := mul_le_mul_of_nonneg_right g2 d3.le
  norm_num at *
  rw [abs_le]; constructor <;> linarith

private theorem at_edge (ha : 8 ≤ a) (hb : 8 ≤ b) :
    |ua a b (-(1 / 3)) - betainc a b (ux a b (-(1 / 3)))| ≤ 1 / 2 ^ 26 * betainc a b (ux a b (-(1 / 3))) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  obtain ⟨m0, m1⟩ := m_bd a0 b0
  have c0 := c_pos a0 b0
  have pi0 := Real.pi_pos
  have c1 : uc a b ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num) ha
    have h2 := one_div_le_one_div_of_le (by norm_num) hb
    unfold uc; linarith only [h1, h2]
  have ex : ux a b (-(1 / 3)) = a / (a + 2 * b) := by unfold ux; field_simp; ring
  have e0 := ue_pos a0 b0 (w := -(1 / 3)) le_rfl (by norm_num)
  obtain ⟨i1, q0⟩ := acc8 ha hb rfl
  obtain ⟨fr, -⟩ := frac_eq (by linarith only [ha] : 1 < a) b0
  -- the denominators for smaller `c` at the same `m`
  have hQ : ∀ t ∈ Ioc 0 (uc a b), 0 < (eR t (um a b) 7).2.2.2 := fun t ht => by
    have t0 := ht.1
    have p1 : 0 < 1 + um a b := by linarith only [m0]
    have p2 : 0 < 1 - um a b := by linarith only [m1]
    have e1 : uc a b * (1 + um a b) = 2 / a := by unfold uc um; field_simp; ring
    have e2 : uc a b * (1 - um a b) = 2 / b := by unfold uc um; field_simp; ring
    have A8 : 8 ≤ 2 / (t * (1 + um a b)) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 p1.le
      rw [e1, le_div_iff₀ a0] at this
      nlinarith only [this, mul_le_mul_of_nonneg_left ha (mul_pos t0 p1).le]
    have B8 : 8 ≤ 2 / (t * (1 - um a b)) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right ht.2 p2.le
      rw [e2, le_div_iff₀ b0] at this
      nlinarith only [this, mul_le_mul_of_nonneg_left hb (mul_pos t0 p2).le]
    have h := (frac_eq (by linarith only [A8]) (by linarith only [B8] : (0 : ℝ) < 2 / (t * (1 - um a b)))).2 (acc8 A8 B8 rfl).2
    have k1 : 1 / (2 / (t * (1 + um a b))) + 1 / (2 / (t * (1 - um a b))) = t := by field_simp; ring
    have k2 : (2 / (t * (1 - um a b)) - 2 / (t * (1 + um a b))) / (2 / (t * (1 + um a b)) + 2 / (t * (1 - um a b))) = um a b := by
      field_simp; ring
    simp only [k1, k2] at h
    exact h
  obtain ⟨j1, j2⟩ := edge_j m0 m1 c0 c1 hQ
  obtain ⟨g1, g2⟩ := g_near ha hb
  change |gR (uc a b) (um a b) - _| ≤ _ at g1
  change _ = uc a b * ((eR (uc a b) (um a b) 7).2.1 / (eR (uc a b) (um a b) 7).2.2.2) at fr
  obtain ⟨-, -, -, y0⟩ := y_spec (w := -(1 / 3)) (by norm_num) le_rfl m0 m1
  have yb := (uy_near a0 b0 (w := -(1 / 3)) le_rfl (by norm_num)).2
  have en := ue_near a0 b0 (w := -(1 / 3)) ⟨le_rfl, by norm_num⟩
  have w3 : (-1 / 3 : ℝ) = -(1 / 3) := by norm_num
  rw [w3] at j1
  -- the error function
  have k0 : 0 < 2 / (9 * yR (-(1 / 3)) (um a b) ^ 2) := by positivity
  have jn := jj_near (a := 1 / uc a b) (κ := uc a b * ue a b (-(1 / 3))) (κ' := 2 / (9 * yR (-(1 / 3)) (um a b) ^ 2)) (η := 1 / 2 ^ 30)
    (by positivity) k0 (by positivity) (by norm_num) (by norm_num) (by
      have e : 2 / (9 * yR (-(1 / 3)) (um a b) ^ 2) - uc a b * ue a b (-(1 / 3)) =
        uc a b * (2 * (-(1 / 3)) ^ 2 / (uc a b * yR (-(1 / 3)) (um a b) ^ 2) - ue a b (-(1 / 3))) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos c0]
      have := mul_le_mul_of_nonneg_left en c0.le
      linarith only [this])
  have jl := (jj_le k0 (one_div_pos.2 c0)).2
  have je : √(1 / (2 * (2 / (9 * yR (-(1 / 3)) (um a b) ^ 2)))) = 3 / 2 * yR (-(1 / 3)) (um a b) := by
    rw [show 1 / (2 * (2 / (9 * yR (-(1 / 3)) (um a b) ^ 2))) = (3 / 2 * yR (-(1 / 3)) (um a b)) ^ 2 by field_simp; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [je] at jl
  -- both sides in units of `U = e^(-E)·√(c/2π)`
  set U := Real.exp (-ue a b (-(1 / 3))) * √(uc a b / (2 * Real.pi)) with hU
  have U0 : 0 < U := by positivity
  have eA : ua a b (-(1 / 3)) = U * (jj (uc a b * ue a b (-(1 / 3))) (1 / uc a b) + sR (uc a b) (-(1 / 3)) (um a b)) := by
    have x1 : uc a b * ue a b (-(1 / 3)) * (1 / uc a b) = ue a b (-(1 / 3)) := by field_simp
    have x2 : √(uc a b / (2 * Real.pi)) * √(2 * Real.pi * (1 / uc a b)) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show uc a b / (2 * Real.pi) * (2 * Real.pi * (1 / uc a b)) = 1 by field_simp, Real.sqrt_one]
    unfold ua jj
    rw [x1, Mathri.Real.erfc_eq_exp_mul_erfcx, Real.sq_sqrt e0.le, hU]
    linear_combination -(Real.exp (-ue a b (-(1 / 3))) * erfcx √(ue a b (-(1 / 3))) / 2) * x2
  have eD : dn a b (ux a b (-(1 / 3))) * (pn a b (a / (a + 2 * b)) 8 / qn a b (a / (a + 2 * b)) 8) =
      U * (Real.exp (lg a b) * ((eR (uc a b) (um a b) 7).2.1 / (eR (uc a b) (um a b) 7).2.2.2)) := by
    have x2 : √(uc a b / (2 * Real.pi)) * √(2 * Real.pi * uc a b) = uc a b := by
      rw [← Real.sqrt_mul (by positivity), show uc a b / (2 * Real.pi) * (2 * Real.pi * uc a b) = uc a b ^ 2 by field_simp,
        Real.sqrt_sq c0.le]
    have s0 : 0 < √(2 * Real.pi * uc a b) := Real.sqrt_pos.2 (by positivity)
    rw [fr, dn_ux a0 b0 (by norm_num) (by norm_num), hU]
    generalize (eR (uc a b) (um a b) 7).2.1 / (eR (uc a b) (um a b) 7).2.2.2 = R
    rw [div_mul_eq_mul_div, div_eq_iff s0.ne']
    linear_combination -(Real.exp (-ue a b (-(1 / 3))) * Real.exp (lg a b) * R) * x2
  rw [← ex] at i1 eD
  rw [eA]
  rw [eD] at i1
  have d3 : 1 - -(1 / 3) * um a b = (3 + um a b) / 3 := by ring
  rw [d3] at yb
  have t0 : 0 < 3 + um a b := by linarith only [m0]
  clear eA eD ex fr hQ en k0 je w3 q0 e0
  have G0 := Real.exp_pos (lg a b)
  generalize betainc a b (ux a b (-(1 / 3))) = I at *
  generalize jj (uc a b * ue a b (-(1 / 3))) (1 / uc a b) = J at *
  generalize jj (2 / (9 * yR (-(1 / 3)) (um a b) ^ 2)) (1 / uc a b) = J' at *
  generalize sR (uc a b) (-(1 / 3)) (um a b) = S at *
  generalize (eR (uc a b) (um a b) 7).2.1 / (eR (uc a b) (um a b) 7).2.2.2 = R at *
  generalize gR (uc a b) (um a b) = g at *
  generalize Real.exp (lg a b) = G at *
  generalize yR (-(1 / 3)) (um a b) = y at *
  generalize 3 + um a b = t at *
  have l : ∀ {z e : ℝ}, |z| ≤ e → -e ≤ z ∧ z ≤ e := fun h => abs_le.1 h
  obtain ⟨g3, g4⟩ := l g1
  have R0 : 0 < R := by
    have : 0 < g := by linarith only [g3, G0, g2]
    exact (mul_pos_iff_of_pos_left this).1 (lt_of_lt_of_le (by positivity) j2)
  have h1 := mul_le_mul_of_nonneg_right g3 R0.le
  have h2 := mul_le_mul_of_nonneg_right g4 R0.le
  obtain ⟨j3, j4⟩ := l j1
  obtain ⟨n3, n4⟩ := l jn
  have key : |J + S - G * R| ≤ 138 / 10 / 2 ^ 30 * (G * R) := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith
  have k2 := mul_le_mul_of_nonneg_left key U0.le
  rw [← abs_of_pos U0, ← abs_mul, abs_of_pos U0, mul_sub] at k2
  obtain ⟨k3, k4⟩ := l k2
  obtain ⟨i3, i4⟩ := l i1
  have p := mul_pos U0 (mul_pos G0 R0)
  norm_num at *
  rw [abs_le]; constructor <;> linarith

/-- **The uniform form**, `x ≤ a/(a+b)`. -/
theorem unif (ha : 8 ≤ a) (hb : 8 ≤ b) (h1 : -(1 / 3) ≤ w) (h0 : w ≤ 0) :
    |ua a b w - betainc a b (ux a b w)| ≤ 1 / 2 ^ 26 * betainc a b (ux a b w) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have cA : ContinuousOn (ua a b) (Icc (-(1 / 3)) 0) := by
    have cE : ContinuousOn (ue a b) (Icc (-(1 / 3)) 0) := fun t ht =>
      (ue_der a0 b0 (by linarith only [ht.1]) ht.2).continuousAt.continuousWithinAt
    have ce : Continuous erfc := continuous_iff_continuousAt.2 fun x => (hasDerivAt_erfc x).continuousAt
    exact ((ce.comp_continuousOn cE.sqrt).div_const 2).add
      ((cE.neg.rexp.mul_const _).mul ((sR_diff 0 (um a b)).2 (uc a b)).continuous.continuousOn)
  have cI : ContinuousOn (fun w => betainc a b (ux a b w)) (Icc (-(1 / 3)) 0) := fun t ht =>
    (inc_ux a0 b0 (by linarith only [ht.1]) ht.2).continuousAt.continuousWithinAt
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ 1 / 2 ^ 26 * betainc a b (ux a b w) - s * (ua a b w - betainc a b (ux a b w)) := by
    intro s hs
    have H : ∀ t ∈ interior (Icc (-(1 / 3) : ℝ) 0), ∃ A I, HasDerivAt (ua a b) A t ∧
        HasDerivAt (fun w => betainc a b (ux a b w)) I t ∧ |A - I| ≤ 1 / 2 ^ 26 * I := fun t ht => by
      rw [interior_Icc] at ht; exact der_near ha hb ht.1 ht.2
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 3) : ℝ) 0)
      (f := fun w => 1 / 2 ^ 26 * betainc a b (ux a b w) - s * (ua a b w - betainc a b (ux a b w)))
      ((cI.const_mul _).sub ((cA.sub cI).const_mul s))
      (fun t ht => by
        obtain ⟨A, I, d1, d2, -⟩ := H t ht
        exact ((d2.const_mul _).sub ((d1.sub d2).const_mul s)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨A, I, d1, d2, h⟩ := H t ht
        have d : HasDerivAt (fun w => 1 / 2 ^ 26 * betainc a b (ux a b w) - s * (ua a b w - betainc a b (ux a b w)))
          (1 / 2 ^ 26 * I - s * (A - I)) t := (d2.const_mul _).sub ((d1.sub d2).const_mul s)
        rw [d.deriv]
        have k := le_abs_self (s * (A - I))
        rw [abs_mul, hs, one_mul] at k
        linarith only [k, h])
    have m := mono ⟨le_rfl, by norm_num⟩ ⟨h1, h0⟩ h1
    simp only at m
    have k := le_abs_self (s * (ua a b (-(1 / 3)) - betainc a b (ux a b (-(1 / 3)))))
    rw [abs_mul, hs, one_mul] at k
    have e := at_edge ha hb
    linarith only [m, k, e]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

private theorem sR_odd (c w m : ℝ) : sR c (-w) (-m) = -sR c w m := by
  simp only [sR, t3, t2, t1, tab, sT, re_add, re_mul, re_c, re_fo]
  ring

/-- **The uniform form**, `x ≥ a/(a+b)`. -/
theorem unif' (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) :
    |erfc √(ue a b w) / 2 - Real.exp (-ue a b w) * √(uc a b / (2 * Real.pi)) * sR (uc a b) w (um a b) - (1 - betainc a b (ux a b w))| ≤
      1 / 2 ^ 26 * (1 - betainc a b (ux a b w)) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have h := unif hb ha (w := -w) (by linarith only [h1]) (by linarith only [h0])
  have ec : uc b a = uc a b := by unfold uc; ring
  have em : um b a = -um a b := by unfold um; rw [add_comm b a, ← neg_div]; congr 1; ring
  have ee : ue b a (-w) = ue a b w := by
    unfold ue; rw [em, neg_mul_neg, add_comm b a, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have p : 0 < 1 + w := by linarith only [h0]
  have q : 0 < 1 - w := by linarith only [h1]
  have ex : ux b a (-w) = 1 - ux a b w := by
    unfold ux; rw [sub_neg_eq_add, ← sub_eq_add_neg]; field_simp; ring
  have x0 : 0 ≤ ux a b w := by unfold ux; positivity
  have x1 : ux a b w ≤ 1 := by unfold ux; rw [div_le_one (by positivity)]; linarith only [mul_pos b0 q]
  have ei := betainc_add_betainc a0 b0 x0 x1
  have eI : betainc b a (1 - ux a b w) = 1 - betainc a b (ux a b w) := by linarith only [ei]
  rw [ex, eI] at h
  unfold ua at h
  rw [ee, ec, em, sR_odd, mul_neg, ← sub_eq_add_neg] at h
  exact h

end

end Mathri.Special.BetaincReg
