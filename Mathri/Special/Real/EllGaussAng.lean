/-
The angle of a state of Gauss's transformation from the angle `r'` it started from (`Mathri.Real.ang_diff`):

    θ - r' = 2·arctan t,   t = s(ac - C)/(ρU + cC + as²)

with `|t| ≤ 1/8` once `C ≤ 1.64·a·c` (`t_le`), as after two steps from `b² ≥ 0.2` (`C_two`), and what errors of `U` and `C` do
to `t` (`t_near`).
-/
module

public import Mathri.Special.Real.EllGaussSz
import Mathri.Real.Atan
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

variable {s c a b U V C ρ : ℝ}

/-- The tangent of half the shift. -/
noncomputable def gT (s c ρ a U C : ℝ) : ℝ := s * (a * c - C) / (ρ * U + c * C + a * s ^ 2)

/-- `arctan` is Lipschitz. -/
theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  rcases le_total 0 (x * y) with h | h
  · refine (abs_arctan_sub_le (by linarith only [h])).trans (div_le_self (abs_nonneg _) (by linarith only [h]))
  · refine (abs_sub _ _).trans ((add_le_add (abs_arctan_le x) (abs_arctan_le y)).trans ?_)
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · have e : x * y = 0 := le_antisymm h (mul_nonneg hx hy)
      rcases mul_eq_zero.1 e with e | e <;> simp [e]
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_sub_comm]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
    · have e : x * y = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos hx hy)
      rcases mul_eq_zero.1 e with e | e <;> simp [e]

theorem ang_diff (h : GSt s a b U V C) {r' : ℝ} (ρ0 : 0 < ρ) (h1 : Real.sin r' = s / ρ) (h2 : Real.cos r' = c / ρ) (r0 : 0 ≤ r')
    (r1 : r' ≤ π / 2) (D0 : 0 < c * C + a * s ^ 2) : gAng s a U - r' = 2 * arctan (gT s c ρ a U C) := by
  obtain ⟨e1, e2⟩ := h.tan_half ρ0 h1 h2
  have U0 := h.U0
  have p := h.ang_nonneg
  have q := h.ang_le
  set δ := gAng s a U - r' with hδ
  have hp : 0 < π := pi_pos
  have cd : 0 < Real.cos δ := by rw [e2]; positivity
  have half : Real.cos (δ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith only [p, q, r0, r1, hδ, hp], by linarith only [p, q, r0, r1, hδ, hp]⟩).ne'
  have e : gT s c ρ a U C = Real.tan (δ / 2) := by
    have t : Real.tan (δ / 2) = Real.sin δ / (1 + Real.cos δ) := by
      rw [tan_eq_sin_div_cos, show Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) by rw [← sin_two_mul]; congr 1; ring,
        show Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 - 1 by rw [← cos_two_mul]; congr 1; ring]
      field_simp; ring
    rw [t, e1, e2]; unfold gT
    have : 0 < ρ * U := by positivity
    rw [show 1 + (c * C + a * s ^ 2) / (ρ * U) = (ρ * U + c * C + a * s ^ 2) / (ρ * U) by field_simp; ring, div_div_div_cancel_right₀ this.ne']
  rw [e, arctan_tan (by linarith only [p, q, r0, r1, hδ, hp]) (by linarith only [p, q, r0, r1, hδ, hp])]; ring

/-- What the last state satisfies. -/
structure GLast (s c ρ a U C : ℝ) : Prop where
  s0 : 0 < s
  c0 : 0 < c
  a0 : 0 < a
  U0 : 0 < U
  hρ : ρ ^ 2 = s ^ 2 + c ^ 2
  ρ0 : 0 < ρ
  ρ1 : |ρ - 1| ≤ 1 / 2 ^ 58
  hU : U ^ 2 = a ^ 2 * s ^ 2 + C ^ 2
  Cl : a * c ≤ C
  Cu : C ≤ 41 / 25 * (a * c)

/-- The denominator is at least `2(as² + cC)`. -/
theorem GLast.D_ge (h : GLast s c ρ a U C) : a * s ^ 2 + c * C ≤ ρ * U := by
  refine le_of_sq_le_sq ?_ (mul_pos h.ρ0 h.U0).le
  rw [mul_pow, h.hρ, h.hU]
  linarith only [sq_nonneg (s * C - c * (a * s))]

theorem GLast.D_ge' (h : GLast s c ρ a U C) : 2 * (1 - 1 / 2 ^ 50) * a ≤ ρ * U + c * C + a * s ^ 2 := by
  have h1 := h.D_ge
  have h2 := mul_le_mul_of_nonneg_left h.Cl h.c0.le
  have r := abs_le.1 h.ρ1
  have h3 : 1 - 1 / 2 ^ 50 ≤ ρ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (show 1 - 1 / 2 ^ 58 ≤ ρ by linarith only [r.1]) 2
    exact le_trans (by norm_num) this
  rw [h.hρ] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 h.a0.le
  linarith only [h1, h2, h4]

theorem GLast.t_le (h : GLast s c ρ a U C) : |gT s c ρ a U C| ≤ 1 / 8 ∧ |gT s c ρ a U C| ≤ 321 / 1000 * (s * c) := by
  have D1 := h.D_ge
  have D2 := h.D_ge'
  have a0 := h.a0; have s0 := h.s0; have c0 := h.c0
  have D0 : 0 < ρ * U + c * C + a * s ^ 2 := lt_of_lt_of_le (by have := h.a0; positivity) D2
  have e : |s * (a * c - C)| = s * (C - a * c) := by
    rw [abs_mul, abs_of_pos s0, abs_of_nonpos (by linarith only [h.Cl])]; ring
  unfold gT
  rw [abs_div, abs_of_pos D0, e, div_le_iff₀ D0, div_le_iff₀ D0]
  constructor
  · have k1 : 0 ≤ (41 / 25 * (a * c) - C) * (C - a * c) := mul_nonneg (by linarith only [h.Cu]) (by linarith only [h.Cl])
    have ac := mul_pos a0 c0
    have k2 : 0 ≤ (41 / 25 * (a * c) - C) * (a * c) := mul_nonneg (by linarith only [h.Cu]) ac.le
    have k3 : 0 ≤ (C - a * c) * (a * c) := mul_nonneg (by linarith only [h.Cl]) ac.le
    have k : 0 ≤ a * (a * s ^ 2 - 4 * s * (C - a * c) + c * C) := by
      rw [show a * (a * s ^ 2 - 4 * s * (C - a * c) + c * C) = (a * s - 2 * (C - a * c)) ^ 2 + (a * c * C - 4 * (C - a * c) ^ 2) by ring]
      have : 0 ≤ a * c * C - 4 * (C - a * c) ^ 2 := by linarith only [k1, k2, k3]
      positivity
    have := nonneg_of_mul_nonneg_right k a0
    linarith only [this, D1]
  · have k1 := mul_le_mul_of_nonneg_left h.Cu s0.le
    have k2 := mul_le_mul_of_nonneg_left D2 (mul_pos s0 c0).le
    have := mul_pos (mul_pos s0 c0) a0
    linarith only [k1, k2, this]

/-- `s²c ≤ 0.386`. -/
theorem GLast.ssc (h : GLast s c ρ a U C) : s ^ 2 * c ≤ 386 / 1000 := by
  have r := abs_le.1 h.ρ1
  have c0 := h.c0
  have h3 : ρ ^ 2 ≤ 1 + 1 / 2 ^ 50 := by
    have := pow_le_pow_left₀ h.ρ0.le (show ρ ≤ 1 + 1 / 2 ^ 58 by linarith only [r.2]) 2
    exact this.trans (by norm_num)
  rw [h.hρ] at h3
  have c1 : c ≤ 1001 / 1000 := by
    by_contra hc
    have := pow_le_pow_left₀ (by norm_num) (not_le.1 hc).le 2
    norm_num at h3 this; linarith only [h3, this, sq_nonneg s]
  have e : s ^ 2 * c ≤ (1 + 1 / 2 ^ 50 - c ^ 2) * c := mul_le_mul_of_nonneg_right (by linarith only [h3]) c0.le
  have k := mul_nonneg (sq_nonneg (c - 577 / 1000)) (show 0 ≤ c + 1154 / 1000 by linarith only [c0])
  linarith only [e, k, c1, c0]

/-- **Errors of `U` and `C`.** -/
theorem GLast.t_near (h : GLast s c ρ a U C) {Û Ĉ p q ε : ℝ} (ha : 7 / 10 ≤ a) (a1 : a ≤ 1) (U1 : U ≤ 9 / 8) (s1 : s ≤ 9 / 8) (c1 : c ≤ 1001 / 1000)
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (ε0 : 0 ≤ ε) (p1 : p ≤ 1 / 2 ^ 40) (q1 : q ≤ 1 / 2 ^ 40) (ε1 : ε ≤ 1 / 2 ^ 57)
    (hU : |Û - U| ≤ p * a * s ^ 2 + ε) (hC : |Ĉ - C| ≤ (q * s ^ 2 + ε) * C) :
    2 * (1 - 1 / 2 ^ 30) * a ≤ Û + c * Ĉ + a * s ^ 2 ∧
      |s * (a * c - Ĉ) / (Û + c * Ĉ + a * s ^ 2) - gT s c ρ a U C| ≤ s * ((164 / 1000 * p + 1115 / 1000 * q) * (s ^ 2 * c) + 2 * ε + 9 / 1000 / 2 ^ 53) := by
  have s0 := h.s0; have c0 := h.c0; have a0 := h.a0
  have D2 := h.D_ge'
  obtain ⟨-, t1⟩ := h.t_le
  have ssc := h.ssc
  obtain ⟨Z, hZ⟩ : ∃ x, x = s ^ 2 * c := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hZ] at ssc ⊢
  have r := abs_le.1 h.ρ1
  have ac : a * c ≤ 1001 / 1000 := (mul_le_mul a1 c1 c0.le (by norm_num)).trans (by norm_num)
  have ac0 := mul_pos a0 c0
  have C0 : 0 < C := ac0.trans_le h.Cl
  have Cu := h.Cu
  have s2 : s ^ 2 ≤ 81 / 64 := (pow_le_pow_left₀ s0.le s1 2).trans (by norm_num)
  have s20 : 0 < s ^ 2 := by positivity
  -- the change of `C`
  have hq : (q * s ^ 2 + ε) * C ≤ 41 / 25 * a * (q * Z + ε * c) := by
    have k1 := mul_le_mul_of_nonneg_left Cu (show 0 ≤ q * s ^ 2 + ε by positivity)
    rw [hZ]; linarith only [k1]
  have hC' := hC.trans hq
  obtain ⟨dC, hdC⟩ : ∃ x, x = 41 / 25 * a * (q * Z + ε * c) := ⟨_, rfl⟩
  rw [← hdC] at hC'
  have dC0 : 0 ≤ dC := by rw [hdC]; positivity
  have εc : ε * c ≤ 1001 / 1000 * ε := by have := mul_le_mul_of_nonneg_left c1 ε0; linarith only [this]
  have dC1 : dC ≤ 1 / 2 ^ 39 := by
    have k : dC ≤ 41 / 25 * 1 * (q * Z + ε * c) := by
      rw [hdC]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 (by norm_num)) (by positivity)
    have k3 := mul_le_mul q1 ssc Z0 (by positivity)
    linarith only [k, k3, ε1, εc, (by norm_num : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 ^ 45)]
  have cd : c * dC ≤ 1001 / 1000 * dC := mul_le_mul_of_nonneg_right c1 dC0
  have pas : p * a * s ^ 2 ≤ 2 * p := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left a1 p0) s2 s20.le (by linarith only [p0]); linarith only [this, p0]
  have hc : |c * (Ĉ - C)| ≤ c * dC := by rw [abs_mul, abs_of_pos c0]; exact mul_le_mul_of_nonneg_left hC' c0.le
  have hr : |(1 - ρ) * U| ≤ 1 / 2 ^ 58 * (9 / 8) := by
    rw [abs_mul, abs_of_pos h.U0]
    exact mul_le_mul (by rw [abs_sub_comm]; exact h.ρ1) U1 h.U0.le (by positivity)
  obtain ⟨D, hD⟩ : ∃ x, x = ρ * U + c * C + a * s ^ 2 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ x, x = Û + c * Ĉ + a * s ^ 2 := ⟨_, rfl⟩
  rw [← hD] at D2
  rw [← hD']
  have eD : D' - D = (Û - U) + (1 - ρ) * U + c * (Ĉ - C) := by rw [hD, hD']; ring
  have bD : |D' - D| ≤ (p * a * s ^ 2 + ε) + 1 / 2 ^ 58 * (9 / 8) + c * dC := by
    rw [eD]; exact (abs_add_three _ _ _).trans (add_le_add (add_le_add hU hr) hc)
  have bD' := abs_le.1 bD
  have Dl : 2 * (1 - 1 / 2 ^ 30) * a ≤ D' := by
    linarith only [bD'.1, D2, pas, p1, ε1, dC1, cd, ha, (by norm_num : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 ^ 45), (by norm_num : (1 : ℝ) / 2 ^ 58 ≤ 1 / 2 ^ 45)]
  have D0' : 0 < D' := lt_of_lt_of_le (mul_pos (by norm_num) a0) Dl
  have D0 : 0 < D := lt_of_lt_of_le (mul_pos (by norm_num) a0) D2
  refine ⟨Dl, ?_⟩
  have tD : gT s c ρ a U C * D = s * (a * c - C) := by unfold gT; rw [← hD]; exact div_mul_cancel₀ _ D0.ne'
  generalize gT s c ρ a U C = t at *
  have e : s * (a * c - Ĉ) / D' - t = (-(s * (Ĉ - C)) - t * (D' - D)) / D' := by
    rw [eq_div_iff D0'.ne', sub_mul, div_mul_cancel₀ _ D0'.ne']; linear_combination -tD
  rw [e, abs_div, abs_of_pos D0', div_le_iff₀ D0']
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos s0]
  have k1 := mul_le_mul_of_nonneg_left hC' s0.le
  have k2 := mul_le_mul t1 bD (abs_nonneg _) (by positivity)
  -- the three parts of `t·(D' - D)`
  have sc0 := mul_pos s0 c0
  have j1 : 321 / 1000 * (s * c) * (p * a * s ^ 2) ≤ s * (321 / 1000 * Z * (p * a)) := by
    rw [hZ]; exact le_of_eq (by ring)
  have j2 : 321 / 1000 * (s * c) * (ε + 1 / 2 ^ 58 * (9 / 8)) ≤ s * (3214 / 10000 * (ε + 1 / 2 ^ 58 * (9 / 8))) := by
    have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 321 / 1000 * s * (ε + 1 / 2 ^ 58 * (9 / 8)) by positivity)
    linarith only [this, mul_nonneg s0.le ε0, s0]
  have j3 : 321 / 1000 * (s * c) * (c * dC) ≤ s * (3221 / 10000 * dC) := by
    have cc : c * c ≤ 10021 / 10000 := (mul_le_mul c1 c1 c0.le (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left cc (show 0 ≤ 321 / 1000 * s * dC by positivity)
    linarith only [this, mul_nonneg s0.le dC0]
  have j4 : s * dC ≤ s * (41 / 25 * (a * (q * Z)) + 41 / 25 * (1001 / 1000 * (a * ε))) := by
    refine mul_le_mul_of_nonneg_left ?_ s0.le
    have := mul_le_mul_of_nonneg_left εc a0.le
    rw [hdC]; linarith only [this]
  have aε : 7 / 10 * ε ≤ a * ε := mul_le_mul_of_nonneg_right ha ε0
  have j5 : 0 ≤ s * (p * a) * Z := by positivity
  have j6 : 0 ≤ s * (a * q) * Z := by positivity
  have j7 : s * (7 / 10 * ε) ≤ s * (a * ε) := mul_le_mul_of_nonneg_left aε s0.le
  have j8 : s * (7 / 10) ≤ s * a := mul_le_mul_of_nonneg_left ha s0.le
  have R := mul_le_mul_of_nonneg_left Dl (show 0 ≤ s * ((164 / 1000 * p + 1115 / 1000 * q) * Z + 2 * ε + 9 / 1000 / 2 ^ 53) by positivity)
  refine le_trans ?_ R
  have j9 : 0 ≤ s * ε := mul_nonneg s0.le ε0
  linarith only [k1, k2, j1, j2, j3, j4, j5, j6, j7, j8, j9, s0]

/-- `C/a` after two steps from `a = 1`, `b² ≥ 0.2067`. -/
theorem C_two {β b₁ C₁ C₂ : ℝ} (β0 : 674 / 1000 ≤ β) (h1 : C₁ * β ≤ c * ((1 + β ^ 2) / 2))
    (hb : b₁ ^ 2 = (1 + β ^ 2) / 2 * β) (b0 : 0 < b₁) (c0 : 0 ≤ c) (h2 : C₂ * b₁ ≤ C₁ * a) (a0 : 0 < a) : C₂ ≤ 41 / 25 * (a * c) := by
  have βp : 0 < β := by linarith only [β0]
  -- `(1 + β²)/(2β) ≤ 1.64·b₁`
  have k : (1 + β ^ 2) / 2 ≤ 41 / 25 * (b₁ * β) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hb]
    have m1 : (1 + β ^ 2) / 2 ≤ (41 / 25) ^ 2 * β ^ 3 := by
      have q1 := mul_le_mul_of_nonneg_right β0 (sq_nonneg β)
      have q2 := pow_le_pow_left₀ (by norm_num) β0 2
      linarith only [q1, q2]
    have := mul_le_mul_of_nonneg_left m1 (show 0 ≤ (1 + β ^ 2) / 2 by positivity)
    linarith only [this]
  have h3 : C₂ * (b₁ * β) ≤ 41 / 25 * (a * c) * (b₁ * β) := by
    have i1 := mul_le_mul_of_nonneg_right h2 βp.le
    have i2 := mul_le_mul_of_nonneg_right h1 a0.le
    have i3 := mul_le_mul_of_nonneg_left k (mul_nonneg c0 a0.le)
    linarith only [i1, i2, i3]
  exact le_of_mul_le_mul_right h3 (mul_pos b0 βp)

end Mathri.Real
