/-
The uniform form near the mean where the program has it: its exponent is at most 16 (`ue_16`), and its two terms do not cancel, so that errors of
`1/7 + 1/500` in `erfcx/2` and of `6.23 √(c/2π)` in the other term, `S ≥ -0.366`, are at most `4.92` relative ones (`s_low`), `2.3` near the mean (`s_mid`).
-/
module

public import Mathri.Special.BetaincReg.Unif
import Mathri.Special.Real.ErfcxLip
import Mathri.Special.Gelu.Real
import Mathri.Real.ErfcxChk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set Mathri.Special.BetaincReg

variable {a b w : ℝ}

/-- **The exponent from above.** -/
theorem ue_hi (ha : 0 < a) (hb : 0 < b) (h1 : -(3 / 20) ≤ w) (h0 : w ≤ 0) : ue a b w ≤ (2 * w ^ 2 - 91 / 50 * w ^ 3) / uc a b := by
  have c0 := c_pos ha hb
  obtain ⟨m0, m1⟩ := m_bd ha hb
  have hd : ∀ t ∈ Icc (-(3 / 20) : ℝ) 0, HasDerivAt (fun t => (2 * t ^ 2 - 91 / 50 * t ^ 3) / uc a b - ue a b t)
      ((4 * t - 273 / 50 * t ^ 2) / uc a b - 4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t)))) t := fun t ht => by
    have d := ue_der ha hb (by linarith only [ht.1]) ht.2
    have d2 := ((((hasDerivAt_pow 2 t).const_mul 2).sub ((hasDerivAt_pow 3 t).const_mul (91 / 50))).div_const (uc a b)).sub d
    refine d2.congr_deriv ?_
    push_cast; ring
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc (-(3 / 20) : ℝ) 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => by
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      obtain ⟨u, hu⟩ : ∃ u, u = -t := ⟨_, rfl⟩
      have u0 : 0 ≤ u := by linarith only [hu, ht'.2]
      have u1 : u ≤ 3 / 20 := by linarith only [hu, ht'.1]
      have hD : (1 - u) * (1 - u * u) ≤ (1 - t * um a b) * (1 - t * t) := by
        have h1 : 1 - u ≤ 1 - t * um a b := by
          have := mul_le_mul_of_nonneg_left m0.le u0
          rw [show t = -u by linarith only [hu]]; linarith only [this]
        rw [show t * t = u * u by rw [show t = -u by linarith only [hu]]; ring]
        exact mul_le_mul_of_nonneg_right h1 (by nlinarith only [u0, u1])
      have D0 : 0 < (1 - u) * (1 - u * u) := mul_pos (by linarith only [u1]) (by nlinarith only [u0, u1])
      have key : 1 ≤ (1 + 273 / 200 * u) * ((1 - u) * (1 - u * u)) := by
        have e : (1 + 273 / 200 * u) * ((1 - u) * (1 - u * u)) - 1 = u * (73 / 200 - 473 / 200 * u - 73 / 200 * u ^ 2 + 273 / 200 * u ^ 3) := by ring
        have : 0 ≤ 73 / 200 - 473 / 200 * u - 73 / 200 * u ^ 2 + 273 / 200 * u ^ 3 := by
          have h2 : u ^ 2 ≤ 9 / 400 := by nlinarith only [u0, u1]
          have h3 : 0 ≤ u ^ 3 := by positivity
          linarith only [h2, h3, u1]
        have := mul_nonneg u0 this
        linarith only [e, this]
      have k2 : u / ((1 - t * um a b) * (1 - t * t)) ≤ u * (1 + 273 / 200 * u) := by
        rw [div_le_iff₀ (D0.trans_le hD)]
        have := mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left hD (by linarith only [u0]))) u0
        linarith only [this]
      generalize (1 - t * um a b) * (1 - t * t) = D at hD k2 ⊢
      rw [show (4 * t - 273 / 50 * t ^ 2) / uc a b - 4 * t / (uc a b * D) = 4 / uc a b * (u / D - u * (1 + 273 / 200 * u)) by
        rw [show t = -u by linarith only [hu], ← div_div]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [k2]))
  have := anti ⟨h1, h0⟩ ⟨by norm_num, le_rfl⟩ h0
  simp only [ue_zero] at this
  norm_num at this
  linarith only [this]

/-- The exponent and `c` on the path. -/
theorem ue_16 (ha : 0 < a) (hb : 0 < b) (h1 : -(3 / 20) ≤ w) (h0 : w ≤ 0) (hc : 2 * w ^ 2 ≤ 1392 / 100 * uc a b) :
    ue a b w ≤ 159 / 10 ∧ ue a b w * uc a b ≤ 9 / 400 * (2 + 273 / 1000) := by
  have c0 := c_pos ha hb
  have h := ue_hi ha hb h1 h0
  have w2 : w ^ 2 ≤ 9 / 400 := by nlinarith only [h1, h0]
  have s0 := sq_nonneg w
  have e : 2 * w ^ 2 - 91 / 50 * w ^ 3 ≤ w ^ 2 * (2 + 273 / 1000) := by
    have := mul_le_mul_of_nonneg_left (show -(91 / 50) * w ≤ 273 / 1000 by linarith only [h1]) s0
    linarith only [this]
  have h' := h.trans (div_le_div_of_nonneg_right e c0.le)
  rw [le_div_iff₀ c0] at h'
  refine ⟨?_, ?_⟩
  · refine le_of_mul_le_mul_right (h'.trans ?_) c0; linarith only [hc, c0]
  · refine h'.trans (mul_le_mul_of_nonneg_right w2 (by norm_num))

/-- **The exponent from the distance `d = (a + b) x - a`.** -/
theorem ue_split {x : ℝ} (ha : 0 < a) (hb : 0 < b) (x0 : 0 < x) (x1 : x < 1) {D : ℝ} (hD : D = (a + b) * x - a) (hw : w = D / (b * x + a * (1 - x))) :
    ux a b w = x ∧ ue a b w = a * (D / a - Real.log (1 + D / a)) + b * (-D / b - Real.log (1 + -D / b)) := by
  have y0 : 0 < 1 - x := by linarith only [x1]
  have M0 : 0 < b * x + a * (1 - x) := by positivity
  have s0 : 0 < a + b := by positivity
  have e1 : 1 + w = 2 * b * x / (b * x + a * (1 - x)) := by rw [hw, hD]; field_simp; ring
  have e2 : 1 - w = 2 * a * (1 - x) / (b * x + a * (1 - x)) := by rw [hw, hD]; field_simp; ring
  have e3 : 1 - w * um a b = 2 * a * b / ((a + b) * (b * x + a * (1 - x))) := by unfold um; rw [hw, hD]; field_simp; ring
  constructor
  · unfold ux; rw [e1, e2]; field_simp; ring
  · have u1 : 1 + D / a = (a + b) * x / a := by rw [hD]; field_simp; ring
    have u2 : 1 + -D / b = (a + b) * (1 - x) / b := by rw [hD]; field_simp; ring
    unfold ue
    rw [e1, e2, e3, u1, u2]
    generalize b * x + a * (1 - x) = M at M0
    generalize 1 - x = y at y0
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    field_simp; ring

/-! ## The two terms -/

private theorem rt : 564 / 1000 ≤ 1 / √Real.pi ∧ 1 / √(2 * Real.pi) ≤ 39895 / 100000 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos), ← le_div_iff₀' (by norm_num), Real.sqrt_le_left (by norm_num)]
    refine h2.le.trans (by norm_num)
  · rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity)), ← div_le_iff₀' (by norm_num)]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (mul_le_mul_of_nonneg_left h1.le zero_le_two))
    norm_num

theorem s_low {E c g : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 16) (hg : g = √(c / (2 * Real.pi))) (E0 : 0 ≤ E) (E1 : E ≤ 16) (hE : E * c ≤ 9 / 400 * (2 + 273 / 1000)) :
    0 < g ∧ g ≤ 1 / 10 ∧ 1 / 7 + 1 / 500 + 804 / 100 * g ≤ 492 / 100 * (erfcx √E / 2) := by
  obtain ⟨r1, r2⟩ := rt
  have g0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.2 (by positivity)
  have g1 : g = √c * (1 / √(2 * Real.pi)) := by rw [hg, Real.sqrt_div c0.le]; ring
  have q0 := Real.sqrt_nonneg c
  have q1 : √c ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact c1.trans (by norm_num)
  have g2 : g ≤ √c * (39895 / 100000) := by rw [g1]; exact mul_le_mul_of_nonneg_left r2 q0
  have s0 := Real.sqrt_nonneg E
  have s2 := Real.sq_sqrt E0
  have s4 : √E ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact E1.trans (by norm_num)
  have sc : √E * √c ≤ 9046 / 40000 := by
    rw [← Real.sqrt_mul E0, Real.sqrt_le_left (by norm_num)]; exact hE.trans (by norm_num)
  refine ⟨g0, by linarith only [g2, q1], ?_⟩
  generalize √E = s at *
  -- the lower bound at `t ≥ 9/10`
  have lo : ∀ t : ℝ, 9 / 10 ≤ t → 564 / 1000 * (t / (1 + 2 * t ^ 2)) ≤ erfcx t / 2 := fun t ht => by
    have h := Mathri.Real.erfcx_ge (c := t) (by linarith only [ht])
    have k : 0 ≤ t / (1 + 2 * t ^ 2) := div_nonneg (by linarith only [ht]) (by positivity)
    have := mul_le_mul_of_nonneg_right r1 k
    rw [show 2 / √Real.pi * (t / (1 + 2 * t ^ 2)) = 2 * (1 / √Real.pi * (t / (1 + 2 * t ^ 2))) by ring] at h
    linarith only [h, this]
  rcases le_total s (9 / 10) with h | h
  · have := lo (9 / 10) le_rfl
    have a := Gelu.erfcx_anti (mem_Ici.2 s0) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 9 / 10)) h
    norm_num at this; linarith only [this, a, g2, q1]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (lo s h) (by norm_num))
    have sg : s * g ≤ 9046 / 40000 * (39895 / 100000) := by
      have := mul_le_mul_of_nonneg_left g2 s0
      linarith only [this, sc]
    have p : 0 < s * (1 + 2 * s ^ 2) := by positivity
    refine le_of_mul_le_mul_left ?_ p
    rw [show s * (1 + 2 * s ^ 2) * (492 / 100 * (564 / 1000 * (s / (1 + 2 * s ^ 2)))) = 492 / 100 * (564 / 1000) * s ^ 2 by field_simp]
    have k := mul_le_mul_of_nonneg_left sg (show 0 ≤ 804 / 100 * (1 + 2 * s ^ 2) by positivity)
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 s4) (sub_nonneg.2 h)) (show 0 ≤ 2 / 7 * s + 1 / 10 by linarith only [s0])
    nlinarith only [k, this, h, s4]

/-- `erfcx(1/4)/2`. -/
private theorem q4 : 384 / 1000 ≤ erfcx (1 / 4) / 2 ∧ erfcx (1 / 4) / 2 ≤ 386 / 1000 := by
  have h : Mathri.Real.erfcxChk (1 / 4) (1 / 2 ^ 80) [77 / 100] 40 1 100 1 ≤ 1 / 1000 := by decide +kernel
  have k := Mathri.Real.abs_sub_erfcx_le_chk (c := 1 / 4) (r := 1 / 2 ^ 80) (by norm_num) (P := [77 / 100]) (n := 40) (N := 1) (k := 100) (m := 1) one_pos one_pos
    (h := 0) (by rw [abs_zero]; positivity)
  have k2 := k.trans ((Rat.cast_le (K := ℝ)).2 h)
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil, mul_zero, add_zero] at k2
  push_cast at k2
  have k3 := abs_le.1 k2
  constructor <;> linarith only [k3.1, k3.2]

theorem s_mid {s g : ℝ} (s0 : 0 ≤ s) (g1 : g ≤ 1 / 10) :
    (s ≤ 1 / 4 → 1 / 7 + 1 / 500 + 718 / 100 * g ≤ 23 / 10 * (erfcx s / 2)) ∧ (1 / 4 ≤ s → erfcx s / 2 ≤ 386 / 1000) := by
  obtain ⟨h1, h2⟩ := q4
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a := Gelu.erfcx_anti (mem_Ici.2 s0) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)) h
    linarith only [a, h1, g1]
  · have a := Gelu.erfcx_anti (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)) (mem_Ici.2 s0) h
    linarith only [a, h2]

end Mathri.Special.BetaincReg.F64
