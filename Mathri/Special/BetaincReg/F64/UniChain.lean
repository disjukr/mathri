/-
The uniform form of `I_x(a, b)` for `a, b ≥ 32` along a chain of cells in `w ≤ 0` (`Mathri.Special.BetaincReg.Unif`):

    UA = erfc(√E)/2 + e^(-E)·√(c/2π)·S(w)

for a function `S` on each cell. `y = |w|·√(2/(cE))` is compared from `w = 0` on (`y_step`, `y_jump`), `UA` with `I_x` from far away
(`u_step`, `u_jump`): there both are tiny relative to `I_x` for `w ≥ -3/20` (`far`), whatever `S` is. All sizes are in units of `UL`, a
lower bound of `I_x` for `w ≥ -3/20` (`ul_le`), and `e^(-E) ≤ UQ(w)·e^(-E(-1/5))` (`ue_gap`).
-/
module

public import Mathri.Special.BetaincReg.Unif
import Mathri.Special.BetaincReg.Expo
import Mathri.Real.Erfcx
import Mathri.Special.GammaInc.Uniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set Mathri.Special.GammaInc

/-- The uniform form with `S` for the correction. -/
noncomputable def UA (S : ℝ → ℝ) (a b w : ℝ) : ℝ :=
  erfc √(ue a b w) / 2 + Real.exp (-ue a b w) * √(uc a b / (2 * Real.pi)) * S w

/-- `y` gives `E` within `η·E`. -/
def YOK (y : ℝ → ℝ) (η a b w : ℝ) : Prop := |2 * w ^ 2 / (uc a b * y w ^ 2) - ue a b w| ≤ η * ue a b w

section
variable {a b w w0 w1 η ε : ℝ}

theorem ue_pos (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w < 0) : 0 < ue a b w := by
  have hd : ∀ t ∈ Icc w 0, HasDerivAt (ue a b) (4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t)))) t := fun t ht =>
    ue_der ha hb (h1.trans_le ht.1) ht.2
  have := strictAntiOn_of_deriv_neg (convex_Icc w 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => by
    rw [interior_Icc] at ht
    rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
    have p : 0 < 1 - t * um a b := (by linarith only [h1, ht.1] : 0 < 1 + t).trans_le (d_lo ha hb ht.2.le)
    have q : 0 < 1 - t * t := by nlinarith only [h1, ht.1, ht.2]
    exact div_neg_of_neg_of_pos (by linarith only [ht.2]) (mul_pos (c_pos ha hb) (mul_pos p q))) ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  rwa [ue_zero] at this

/-- **`y` along a cell**, away from `w = 0`. -/
theorem y_step (ha : 0 < a) (hb : 0 < b) (h0 : -1 < w0) (h01 : w0 ≤ w1) (h1 : w1 ≤ 0) {y y' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc w0 w1, ContinuousAt y t ∧ 0 < y t)
    (hd : ∀ t ∈ Ioo w0 w1, HasDerivAt y (y' t) t ∧ |(y t - t * y' t) * ((1 - t * um a b) * (1 - t * t)) - y t ^ 3| ≤ y t ^ 3 * η)
    (h : YOK y η a b w1) : YOK y η a b w0 := by
  have c0 := c_pos ha hb
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ η * ue a b w0 - s * (2 * w0 ^ 2 / (uc a b * y w0 ^ 2) - ue a b w0) := by
    intro s hs
    have D : ∀ t ∈ Ioo w0 w1, HasDerivAt (fun w => η * ue a b w - s * (2 * w ^ 2 / (uc a b * y w ^ 2) - ue a b w))
        (η * (4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t)))) -
          s * (4 * t * (y t - t * y' t) / (uc a b * y t ^ 3) - 4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t))))) t := by
      intro t ht
      have d := ue_der ha hb (h0.trans ht.1) (ht.2.le.trans h1)
      have yp := (hy t ⟨ht.1.le, ht.2.le⟩).2
      have d2 := (((hasDerivAt_id t).pow 2).const_mul 2).div (((hd t ht).1.pow 2).const_mul (uc a b)) (by simp only [Pi.pow_apply]; positivity)
      refine ((d.const_mul _).sub ((d2.sub d).const_mul s)).congr_deriv ?_
      simp only [id, Pi.pow_apply]
      push_cast
      generalize y t = y at *
      field_simp
      ring
    have anti : AntitoneOn (fun w => η * ue a b w - s * (2 * w ^ 2 / (uc a b * y w ^ 2) - ue a b w)) (Icc w0 w1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc w0 w1) (fun t ht => ?_)
        (fun t ht => by rw [interior_Icc] at ht; exact (D t ht).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      · obtain ⟨yc, yp⟩ := hy t ht
        have cE := (ue_der ha hb (h0.trans_le ht.1) (ht.2.trans h1)).continuousAt
        exact ((cE.const_mul η).sub ((((continuousAt_const.mul (continuousAt_id.pow 2)).div (continuousAt_const.mul (yc.pow 2))
          (mul_pos c0 (pow_pos yp 2)).ne').sub cE).const_mul s)).continuousWithinAt
      · rw [interior_Icc] at ht
        rw [(D t ht).deriv]
        have yp := (hy t ⟨ht.1.le, ht.2.le⟩).2
        have t0 : t ≤ 0 := ht.2.le.trans h1
        have t1 : -1 < t := h0.trans ht.1
        have d3 : 0 < 1 - t * um a b := (by linarith only [t1] : 0 < 1 + t).trans_le (d_lo ha hb t0)
        have e0 : 0 < 1 - t * t := by nlinarith only [t0, t1]
        have h := (hd t ht).2
        set M := (1 - t * um a b) * (1 - t * t) with hM
        have M0 : 0 < M := by positivity
        generalize y t = z at *
        have e : η * (4 * t / (uc a b * M)) - s * (4 * t * (z - t * y' t) / (uc a b * z ^ 3) - 4 * t / (uc a b * M)) =
            4 * t / (uc a b * M * z ^ 3) * (z ^ 3 * η - s * ((z - t * y' t) * M - z ^ 3)) := by
          field_simp
        rw [e]
        have k := le_abs_self (s * ((z - t * y' t) * M - z ^ 3))
        rw [abs_mul, hs, one_mul] at k
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith only [t0]) (by positivity)) (by linarith only [k, h])
    refine le_trans ?_ (anti ⟨le_rfl, h01⟩ ⟨h01, le_rfl⟩ h01)
    have k := le_abs_self (s * (2 * w1 ^ 2 / (uc a b * y w1 ^ 2) - ue a b w1))
    rw [abs_mul, hs, one_mul] at k
    unfold YOK at h
    change 0 ≤ η * ue a b w1 - s * (2 * w1 ^ 2 / (uc a b * y w1 ^ 2) - ue a b w1)
    linarith only [k, h]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  unfold YOK
  rw [abs_le]; constructor <;> linarith only [k1, k2]

/-- **From one `y` to the next.** -/
theorem y_jump {y z : ℝ → ℝ} {η' ζ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w < 0) (hy : 0 < y w) (hz : 0 < z w)
    (hj : |z w - y w| ≤ z w * ζ) (h : YOK y η a b w) (hη : η + (1 + η) * (2 * ζ + ζ ^ 2) ≤ η') : YOK z η' a b w := by
  have c0 := c_pos ha hb
  have E0 := ue_pos ha hb h1 h0
  unfold YOK at *
  set X := 2 * w ^ 2 / (uc a b * y w ^ 2) with hX
  have X0 : 0 ≤ X := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, y w = z w * (1 + θ) := ⟨y w / z w - 1, by field_simp; ring⟩
  have t1 : |θ| ≤ ζ := by
    rw [hθ, show z w - z w * (1 + θ) = z w * -θ by ring, abs_mul, abs_of_pos hz, abs_neg] at hj
    exact le_of_mul_le_mul_left hj hz
  have eX : 2 * w ^ 2 / (uc a b * z w ^ 2) = X * (1 + θ) ^ 2 := by rw [hX, hθ]; rw [hθ] at hy; have := (pos_of_mul_pos_right hy hz.le).ne'; field_simp
  rw [eX, show X * (1 + θ) ^ 2 - ue a b w = (X - ue a b w) + X * (2 * θ + θ ^ 2) by ring]
  have t2 : |2 * θ + θ ^ 2| ≤ 2 * ζ + ζ ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_two]; linarith only [t1]
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
  have t3 : X ≤ (1 + η) * ue a b w := by linarith only [(abs_le.1 h).2]
  have t4 : |X * (2 * θ + θ ^ 2)| ≤ (1 + η) * ue a b w * (2 * ζ + ζ ^ 2) := by
    rw [abs_mul, abs_of_nonneg X0]; exact mul_le_mul t3 t2 (abs_nonneg _) (X0.trans t3)
  refine (abs_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hη E0.le
  linarith only [this, t4, h]

theorem uy_near {y : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w < 0) (y0 : 0 < y w) (h : YOK y η a b w) :
    |uy a b w - y w| ≤ η * y w := by
  have c0 := c_pos ha hb
  have e0 := ue_pos ha hb h1 h0
  have Y0 : 0 < uy a b w := by
    have : 0 < -w := by linarith only [h0]
    unfold uy; positivity
  have e : uy a b w ^ 2 * (uc a b * ue a b w) = 2 * w ^ 2 := by
    unfold uy
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt e0.le, Real.sq_sqrt c0.le, Real.sq_sqrt (by norm_num)]
    field_simp
  unfold YOK at h
  generalize uy a b w = Y at *
  generalize y w = y at *
  generalize ue a b w = E at *
  generalize uc a b = c at *
  have h2 : |Y ^ 2 - y ^ 2| ≤ η * y ^ 2 := by
    have e2 : Y ^ 2 - y ^ 2 = y ^ 2 / E * (2 * w ^ 2 / (c * y ^ 2) - E) := by rw [← e]; field_simp
    rw [e2, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    field_simp
  have e3 : Y ^ 2 - y ^ 2 = (Y - y) * (Y + y) := by ring
  rw [e3, abs_mul, abs_of_pos (by positivity : 0 < Y + y)] at h2
  have h4 := mul_le_mul_of_nonneg_left (by linarith only [Y0] : y ≤ Y + y) (abs_nonneg (Y - y))
  refine le_of_mul_le_mul_right ?_ y0
  linarith only [h2, h4]

/-! `UA` against `I_x`. -/

theorem ua_der {S : ℝ → ℝ} {s' : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : -1 < w) (h0 : w < 0) (hs : HasDerivAt S s' w) :
    HasDerivAt (UA S a b) (ud a b w / ((1 - w * um a b) * (1 - w * w)) *
      (2 * uy a b w + uc a b * ((1 - w * um a b) * (1 - w * w) * s') - 4 * (w * S w))) w := by
  have c0 := c_pos ha hb
  have pi0 := Real.pi_pos
  have e0 := ue_pos ha hb h1 h0
  have d := ue_der ha hb h1 h0.le
  have d3 : 0 < 1 - w * um a b := (by linarith only [h1] : 0 < 1 + w).trans_le (d_lo ha hb h0.le)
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
  generalize S w = S at *
  rw [← r2]
  field_simp
  ring

/-- **`UA` along a cell.** `g` is near `G`, `y` near `Y`, and `S` solves its equation with them. -/
theorem u_step {S S' y : ℝ → ℝ} {g δ γ R : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : -1 < w0) (h01 : w0 ≤ w1) (h1 : w1 ≤ 0)
    (hS : ∀ t ∈ Icc w0 w1, ContinuousAt S t) (hg : |g - Real.exp (lg a b)| ≤ γ * Real.exp (lg a b)) (hG : 99 / 100 ≤ Real.exp (lg a b))
    (hd : ∀ t ∈ Ioo w0 w1, HasDerivAt S (S' t) t ∧ 0 < y t ∧ y t ≤ 3 * (1 - t * um a b) ∧ YOK y η a b t ∧
      |2 * g * (1 - t * um a b) - 2 * y t + (4 * (t * S t) - uc a b * ((1 - t * um a b) * (1 - t * t) * S' t))| ≤ 2 * g * (1 - t * um a b) * δ)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : δ * (1 + γ) + γ + 304 / 100 * η ≤ ε)
    (h : |UA S a b w0 - betainc a b (ux a b w0)| ≤ ε * betainc a b (ux a b w0) + R) :
    |UA S a b w1 - betainc a b (ux a b w1)| ≤ ε * betainc a b (ux a b w1) + R := by
  have H : ∀ t ∈ Ioo w0 w1, ∃ A I, HasDerivAt (UA S a b) A t ∧ HasDerivAt (fun w => betainc a b (ux a b w)) I t ∧ |A - I| ≤ ε * I := by
    intro t ht
    have t1 : -1 < t := h0.trans ht.1
    have t0 : t < 0 := ht.2.trans_le h1
    obtain ⟨ds, y0, y3, hy, hr⟩ := hd t ht
    refine ⟨_, _, ua_der ha hb t1 t0 ds, inc_ux ha hb t1 t0.le, ?_⟩
    have yn := uy_near ha hb t1 t0 y0 hy
    have d3 : 0 < 1 - t * um a b := (by linarith only [t1] : 0 < 1 + t).trans_le (d_lo ha hb t0.le)
    have f0 : 0 < 1 - t * t := by nlinarith only [t1, t0]
    have u0 : 0 < ud a b t / ((1 - t * um a b) * (1 - t * t)) := div_pos (ud_pos ha hb) (by positivity)
    rw [← mul_sub, abs_mul, abs_of_pos u0]
    suffices h : |2 * uy a b t + uc a b * ((1 - t * um a b) * (1 - t * t) * S' t) - 4 * (t * S t) -
        2 * Real.exp (lg a b) * (1 - t * um a b)| ≤ ε * (2 * Real.exp (lg a b) * (1 - t * um a b)) from
      (mul_le_mul_of_nonneg_left h u0.le).trans (le_of_eq (by ring))
    generalize Real.exp (lg a b) = G at *
    generalize uc a b * ((1 - t * um a b) * (1 - t * t) * S' t) = P at *
    generalize 4 * (t * S t) = Q at *
    generalize uy a b t = Y at *
    generalize y t = y at *
    generalize 1 - t * um a b = d at *
    clear hd hS h u0 hy ds
    have g2 : g ≤ (1 + γ) * G := by linarith only [(abs_le.1 hg).2]
    have e : 2 * Y + P - Q - 2 * G * d = -(2 * g * d - 2 * y + (Q - P)) + 2 * (g - G) * d + 2 * (Y - y) := by ring
    have b1 : |2 * (g - G) * d| ≤ 2 * (γ * G) * d := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos d3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) d3.le
    have b2 : |2 * (Y - y)| ≤ 304 / 100 * η * (2 * G * d) := by
      rw [abs_mul, abs_two]
      have k1 : η * y ≤ η * (3 * d) := mul_le_mul_of_nonneg_left y3 hη
      have k2 : η * d * (99 / 100) ≤ η * d * G := mul_le_mul_of_nonneg_left hG (by positivity)
      have k3 : 0 ≤ η * d := by positivity
      linarith only [yn, k1, k2, k3]
    have b3 : 2 * g * d * δ ≤ δ * (1 + γ) * (2 * G * d) := by
      have := mul_le_mul_of_nonneg_right g2 (by positivity : 0 ≤ 2 * d * δ)
      linarith only [this]
    have b4 := mul_le_mul_of_nonneg_right hε (by have := (by norm_num : (0 : ℝ) < 99 / 100).trans_le hG; positivity : 0 ≤ 2 * G * d)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    linarith only [hr, b1, b2, b3, b4]
  have cE : ContinuousOn (ue a b) (Icc w0 w1) := fun t ht => (ue_der ha hb (h0.trans_le ht.1) (ht.2.trans h1)).continuousAt.continuousWithinAt
  have cA : ContinuousOn (UA S a b) (Icc w0 w1) := by
    have ce : Continuous erfc := continuous_iff_continuousAt.2 fun x => (hasDerivAt_erfc x).continuousAt
    exact ((ce.comp_continuousOn cE.sqrt).div_const 2).add ((cE.neg.rexp.mul_const _).mul fun t ht => (hS t ht).continuousWithinAt)
  have cI : ContinuousOn (fun w => betainc a b (ux a b w)) (Icc w0 w1) := fun t ht =>
    (inc_ux ha hb (h0.trans_le ht.1) (ht.2.trans h1)).continuousAt.continuousWithinAt
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ ε * betainc a b (ux a b w1) + R - s * (UA S a b w1 - betainc a b (ux a b w1)) := by
    intro s hs
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc w0 w1)
      (f := fun w => ε * betainc a b (ux a b w) - s * (UA S a b w - betainc a b (ux a b w)))
      ((cI.const_mul _).sub ((cA.sub cI).const_mul s))
      (fun t ht => by
        rw [interior_Icc] at ht
        obtain ⟨A, I, d1, d2, -⟩ := H t ht
        exact ((d2.const_mul _).sub ((d1.sub d2).const_mul s)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        obtain ⟨A, I, d1, d2, h⟩ := H t ht
        have d : HasDerivAt (fun w => ε * betainc a b (ux a b w) - s * (UA S a b w - betainc a b (ux a b w))) (ε * I - s * (A - I)) t :=
          (d2.const_mul _).sub ((d1.sub d2).const_mul s)
        rw [d.deriv]
        have k := le_abs_self (s * (A - I))
        rw [abs_mul, hs, one_mul] at k
        linarith only [k, h])
    have m := mono ⟨le_rfl, h01⟩ ⟨h01, le_rfl⟩ h01
    simp only at m
    have k := le_abs_self (s * (UA S a b w0 - betainc a b (ux a b w0)))
    rw [abs_mul, hs, one_mul] at k
    linarith only [m, k, h]
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

/-! Sizes. -/

/-- `e^(-E(w)) ≤ UQ w·e^(-E(-1/5))`. -/
noncomputable def UQ (w : ℝ) : ℝ := ((1 - w ^ 2) / (24 / 25)) ^ 32
/-- A lower bound of `I_x` for `w ≥ -3/20`. -/
noncomputable def UL (a b : ℝ) : ℝ := ud a b (-(1 / 5)) * Real.exp (lg a b) / 10

theorem c_mul (ha : 32 ≤ a) (hb : 32 ≤ b) (h1 : -1 ≤ w) (h0 : w ≤ 0) : uc a b * (1 - w * um a b) ≤ 1 / 16 := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have e : uc a b * (1 - w * um a b) = (1 - w) * (1 / a) + (1 + w) * (1 / b) := by unfold uc um; field_simp; ring
  have i1 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) ha) (by linarith only [h0] : 0 ≤ 1 - w)
  have i2 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hb) (by linarith only [h1] : 0 ≤ 1 + w)
  rw [e]; linarith only [i1, i2]

theorem ue_gap (ha : 32 ≤ a) (hb : 32 ≤ b) (h1 : -1 < w) (h0 : w ≤ -(1 / 5)) :
    Real.exp (-ue a b w) ≤ UQ w * Real.exp (-ue a b (-(1 / 5))) := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have c0 := c_pos a0 b0
  have pos : ∀ t : ℝ, -1 < t → t ≤ -(1 / 5) → 0 < 1 - t ^ 2 := fun t h1 h0 => by nlinarith only [h1, h0]
  have D : ∀ t ∈ Icc w (-(1 / 5)), HasDerivAt (fun t => ue a b t + 32 * Real.log (1 - t ^ 2))
      (4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t))) + 32 * (-(2 * t) / (1 - t ^ 2))) t := fun t ht => by
    have p := pos t (h1.trans_le ht.1) ht.2
    refine (ue_der a0 b0 (h1.trans_le ht.1) (ht.2.trans (by norm_num))).add
      (((((hasDerivAt_pow 2 t).const_sub 1).log p.ne').congr_deriv ?_).const_mul 32)
    norm_num
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc w (-(1 / 5))) (fun t ht => (D t ht).continuousAt.continuousWithinAt)
    (fun t ht => (D t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => by
      have ht := interior_subset ht
      rw [(D t ht).deriv]
      have t1 := h1.trans_le ht.1
      have p := pos t t1 ht.2
      have t0 : t ≤ 0 := ht.2.trans (by norm_num)
      have d := (by linarith only [t1] : 0 < 1 + t).trans_le (d_lo a0 b0 t0)
      have k := c_mul ha hb t1.le t0
      have k2 : 16 ≤ 1 / (uc a b * (1 - t * um a b)) := by rw [le_div_iff₀ (by positivity)]; linarith only [k]
      have e : 4 * t / (uc a b * ((1 - t * um a b) * (1 - t * t))) + 32 * (-(2 * t) / (1 - t ^ 2)) =
          4 * t / (1 - t ^ 2) * (1 / (uc a b * (1 - t * um a b)) - 16) := by
        rw [show 1 - t * t = 1 - t ^ 2 by ring]; field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith only [t0]) p.le) (by linarith only [k2]))
    ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only at anti
  have pw := pos w h1 h0
  have e : UQ w = Real.exp (32 * (Real.log (1 - w ^ 2) - Real.log (1 - (-(1 / 5) : ℝ) ^ 2))) := by
    unfold UQ
    rw [← Real.log_div pw.ne' (by norm_num), mul_comm, ← Real.rpow_def_of_pos (div_pos pw (by norm_num))]
    norm_num
  rw [e, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [anti])

theorem ul_pos (ha : 0 < a) (hb : 0 < b) : 0 < UL a b := by
  have := ud_pos (w := -(1 / 5)) ha hb
  unfold UL; positivity

/-- **`I_x` from below.** -/
theorem ul_le (ha : 0 < a) (hb : 0 < b) (h1 : -(3 / 20) ≤ w) (h0 : w ≤ 0) : UL a b ≤ betainc a b (ux a b w) := by
  have c0 := c_pos ha hb
  have pi0 := Real.pi_pos
  have D : ∀ t ∈ Icc (-(1 / 5)) w, HasDerivAt (fun w => betainc a b (ux a b w))
      (ud a b t / ((1 - t * um a b) * (1 - t * t)) * (2 * Real.exp (lg a b) * (1 - t * um a b))) t := fun t ht =>
    inc_ux ha hb (by linarith only [ht.1]) (ht.2.trans h0)
  have hE : ∀ t ∈ Icc (-(1 / 5)) w, ue a b t ≤ ue a b (-(1 / 5)) := fun t ht => by
    have dE : ∀ s ∈ Icc (-(1 / 5) : ℝ) 0, HasDerivAt (ue a b) (4 * s / (uc a b * ((1 - s * um a b) * (1 - s * s)))) s := fun s hs =>
      ue_der ha hb (by linarith only [hs.1]) hs.2
    exact antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 5) : ℝ) 0) (fun s hs => (dE s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dE s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => by
        have hs := interior_subset hs
        rw [(dE s hs).deriv]
        have p : 0 < 1 - s * um a b := (by linarith only [hs.1] : 0 < 1 + s).trans_le (d_lo ha hb hs.2)
        have q : 0 < 1 - s * s := by nlinarith only [hs.1, hs.2]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2]) (by positivity)) ⟨le_rfl, by norm_num⟩ ⟨ht.1, ht.2.trans h0⟩ ht.1
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 5)) w)
    (f := fun t => betainc a b (ux a b t) - 2 * (ud a b (-(1 / 5)) * Real.exp (lg a b)) * t)
    (fun t ht => ((D t ht).continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
    (fun t ht => ((D t (interior_subset ht)).sub ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht := interior_subset ht
      have d : HasDerivAt (fun t => betainc a b (ux a b t) - 2 * (ud a b (-(1 / 5)) * Real.exp (lg a b)) * t) _ t :=
        (D t ht).sub ((hasDerivAt_id t).const_mul _)
      rw [d.deriv]
      have p : 0 < 1 - t * um a b := (by linarith only [ht.1] : 0 < 1 + t).trans_le (d_lo ha hb (ht.2.trans h0))
      have q : 0 < 1 - t * t := by nlinarith only [ht.1, ht.2, h0]
      have q1 : 1 - t * t ≤ 1 := by nlinarith only [mul_self_nonneg t]
      have u : ud a b (-(1 / 5)) ≤ ud a b t := by
        unfold ud
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (hE t ht))) (Real.sqrt_nonneg _)
      have ut := ud_pos (w := t) ha hb
      have e : ud a b t / ((1 - t * um a b) * (1 - t * t)) * (2 * Real.exp (lg a b) * (1 - t * um a b)) =
          2 * (ud a b t * Real.exp (lg a b)) / (1 - t * t) := by field_simp
      rw [e, mul_one, sub_nonneg, le_div_iff₀ q]
      have k1 := mul_le_mul_of_nonneg_right u (Real.exp_pos (lg a b)).le
      have k2 := mul_le_mul_of_nonneg_left q1 (by have := ud_pos (w := -(1 / 5)) ha hb; positivity : 0 ≤ 2 * (ud a b (-(1 / 5)) * Real.exp (lg a b)))
      linarith only [k1, k2])
    ⟨le_rfl, by linarith only [h1]⟩ ⟨by linarith only [h1], le_rfl⟩ (by linarith only [h1])
  simp only at mono
  obtain ⟨x0, x1⟩ := ux_mem ha hb (w := -(1 / 5)) (by norm_num) (by norm_num)
  have n0 := betainc_nonneg ha hb x0.le x1.le
  have k := mul_le_mul_of_nonneg_left (by linarith only [h1] : 1 / 20 ≤ w + 1 / 5)
    (by have := ud_pos (w := -(1 / 5)) ha hb; positivity : 0 ≤ 2 * (ud a b (-(1 / 5)) * Real.exp (lg a b)))
  unfold UL
  linarith only [mono, n0, k]

/-- `I_x` for smaller `w`, in units of `UL`. -/
theorem inc_le (ha : 32 ≤ a) (hb : 32 ≤ b) (h1 : -1 < w) (h0 : w ≤ -(1 / 5)) :
    betainc a b (ux a b w) ≤ 10 / (32 * -w) * UQ w * UL a b := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have w0 : w ≤ 0 := by linarith only [h0]
  have c0 := c_pos a0 b0
  have pi0 := Real.pi_pos
  obtain ⟨x0, x1⟩ := ux_mem a0 b0 h1 w0
  have p : 0 < 1 + w := by linarith only [h1]
  have q : 0 < 1 - w := by linarith only [h0]
  have d : 0 < 1 - w * um a b := p.trans_le (d_lo a0 b0 w0)
  have nw : 0 < -w := by linarith only [h0]
  have el : a - (a + b) * ux a b w = 2 * -w / (uc a b * (1 - w * um a b)) := by
    have D0 : 0 < a * (1 + w) + b * (1 - w) := by positivity
    have e1 : uc a b * (1 - w * um a b) = (a * (1 + w) + b * (1 - w)) / (a * b) := by unfold uc um; field_simp; ring
    rw [e1]; unfold ux; field_simp; ring
  have l0 : 0 < a - (a + b) * ux a b w := by rw [el]; positivity
  refine (inc_up a0 b0 x0 x1 l0).trans ?_
  rw [el, dn_ux a0 b0 h1 w0, div_div_eq_mul_div]
  have s0 : 0 < √(2 * Real.pi * uc a b) := Real.sqrt_pos.2 (by positivity)
  have k1 := ue_gap ha hb h1 h0
  have k2 := c_mul ha hb h1.le w0
  have G0 := Real.exp_pos (lg a b)
  have e0 := Real.exp_pos (-ue a b w)
  unfold UL ud
  generalize Real.exp (lg a b) = G at *
  generalize Real.exp (-ue a b w) = X at *
  generalize Real.exp (-ue a b (-(1 / 5))) = Z at *
  generalize √(2 * Real.pi * uc a b) = s at *
  generalize uc a b * (1 - w * um a b) = C at *
  rw [div_le_iff₀ (by positivity)]
  have t1 : X * G / s * C ≤ X * G / s * (1 / 16) := mul_le_mul_of_nonneg_left k2 (by positivity)
  have t2 : X * G / s * (1 / 16) ≤ UQ w * Z * G / s * (1 / 16) := by gcongr
  refine (t1.trans t2).trans (le_of_eq ?_)
  have wn : w ≠ 0 := by intro h; linarith only [h, nw]
  field_simp
  ring

/-- The term with `S`, in units of `UL`. -/
theorem s_size (ha : 32 ≤ a) (hb : 32 ≤ b) (hG : 99 / 100 ≤ Real.exp (lg a b)) (h1 : -1 < w) (h0 : w ≤ -(1 / 5)) {J s : ℝ} (hs : |s| ≤ J) :
    |Real.exp (-ue a b w) * √(uc a b / (2 * Real.pi)) * s| ≤ 7 / 11 * J * UQ w * UL a b := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have c0 := c_pos a0 b0
  have pi0 := Real.pi_pos
  have c1 : uc a b ≤ 1 / 16 := by simpa using c_mul (w := 0) ha hb (by norm_num) le_rfl
  have k1 := ue_gap ha hb h1 h0
  have s0 : 0 < √(2 * Real.pi * uc a b) := Real.sqrt_pos.2 (by positivity)
  have x2 : √(uc a b / (2 * Real.pi)) = uc a b / √(2 * Real.pi * uc a b) := by
    rw [eq_div_iff s0.ne', ← Real.sqrt_mul (by positivity), show uc a b / (2 * Real.pi) * (2 * Real.pi * uc a b) = uc a b ^ 2 by field_simp,
      Real.sqrt_sq c0.le]
  have e0 := Real.exp_pos (-ue a b w)
  have J0 := (abs_nonneg s).trans hs
  rw [abs_mul, abs_of_pos (by positivity), x2]
  unfold UL ud
  generalize Real.exp (lg a b) = G at *
  generalize Real.exp (-ue a b w) = X at *
  have z0 := Real.exp_pos (-ue a b (-(1 / 5)))
  generalize Real.exp (-ue a b (-(1 / 5))) = Z at *
  generalize √(2 * Real.pi * uc a b) = r at *
  generalize uc a b = c at *
  have q0 : 0 ≤ UQ w := by unfold UQ; positivity
  have t1 : X * (c / r) * |s| ≤ UQ w * Z * (1 / 16 / r) * J := by gcongr
  have t2 : UQ w * Z * J / r * (1 / 16) ≤ UQ w * Z * J / r * (7 / 110 * G) := mul_le_mul_of_nonneg_left (by linarith only [hG]) (by positivity)
  refine t1.trans (le_trans (le_of_eq (by ring)) (t2.trans (le_of_eq (by ring))))

/-- **From one `S` to the next.** -/
theorem u_jump {S T : ℝ → ℝ} {J B ρ : ℝ} (ha : 32 ≤ a) (hb : 32 ≤ b) (hG : 99 / 100 ≤ Real.exp (lg a b)) (h1 : -1 < w) (h0 : w ≤ -(1 / 5))
    (hj : |T w - S w| ≤ J) (e0 : 0 ≤ ε) (h : |UA S a b w - betainc a b (ux a b w)| ≤ ε * betainc a b (ux a b w) + ρ * UL a b)
    (hB : (ε * (10 / (32 * -w)) + 7 / 11 * J) * UQ w + ρ ≤ B) : |UA T a b w - betainc a b (ux a b w)| ≤ B * UL a b := by
  have k1 := s_size ha hb hG h1 h0 hj
  have k2 := mul_le_mul_of_nonneg_left (inc_le ha hb h1 h0) e0
  have u0 := ul_pos (a := a) (b := b) (by linarith only [ha]) (by linarith only [hb])
  have k3 := mul_le_mul_of_nonneg_right hB u0.le
  have e : UA T a b w - betainc a b (ux a b w) = (UA S a b w - betainc a b (ux a b w)) +
      Real.exp (-ue a b w) * √(uc a b / (2 * Real.pi)) * (T w - S w) := by unfold UA; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, k2, k3, h]

/-- **Far away**, for any `S` with `|S| ≤ 1`. -/
theorem far {S : ℝ → ℝ} {B : ℝ} (ha : 32 ≤ a) (hb : 32 ≤ b) (hG : 99 / 100 ≤ Real.exp (lg a b)) (h1 : -1 < w) (h0 : w ≤ -(1 / 5)) (hS : |S w| ≤ 1)
    (hB : (10 / (32 * -w) + 7 / 11 + 16 / 5) * UQ w ≤ B) : |UA S a b w - betainc a b (ux a b w)| ≤ B * UL a b := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have k1 := s_size ha hb hG h1 h0 hS
  have k2 := inc_le ha hb h1 h0
  have u0 := ul_pos (a := a) (b := b) a0 b0
  have k3 := mul_le_mul_of_nonneg_right hB u0.le
  obtain ⟨x0, x1⟩ := ux_mem a0 b0 h1 (by linarith only [h0])
  have n0 := betainc_nonneg a0 b0 x0.le x1.le
  have k4 : erfc √(ue a b w) / 2 ≤ 16 / 5 * UQ w * UL a b := by
    have e0 := ue_pos a0 b0 h1 (by linarith only [h0])
    have c0 := c_pos a0 b0
    have pi0 := Real.pi_pos
    have c1 : uc a b ≤ 1 / 16 := by simpa using c_mul (w := 0) ha hb (by norm_num) le_rfl
    have s0 : 0 < √(2 * Real.pi * uc a b) := Real.sqrt_pos.2 (by positivity)
    have s1 : √(2 * Real.pi * uc a b) ≤ 63 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := mul_le_mul (by linarith only [Real.pi_lt_d2] : 2 * Real.pi ≤ 63 / 10) c1 c0.le (by norm_num)
      linarith only [this]
    have g := ue_gap ha hb h1 h0
    rw [Mathri.Real.erfc_eq_exp_mul_erfcx, Real.sq_sqrt e0.le]
    have m := mul_le_mul_of_nonneg_left (erfcx_le_one (Real.sqrt_nonneg (ue a b w))) (Real.exp_pos (-ue a b w)).le
    have z0 := Real.exp_pos (-ue a b (-(1 / 5)))
    have q0 : 0 ≤ UQ w := by unfold UQ; positivity
    unfold UL ud
    have t : UQ w * Real.exp (-ue a b (-(1 / 5))) / 2 ≤
        16 / 5 * UQ w * (Real.exp (-ue a b (-(1 / 5))) / √(2 * Real.pi * uc a b) * Real.exp (lg a b) / 10) := by
      have : 1 / 2 ≤ 16 / 50 * (Real.exp (lg a b) / √(2 * Real.pi * uc a b)) := by
        have : 99 / 63 ≤ Real.exp (lg a b) / √(2 * Real.pi * uc a b) := by
          rw [le_div_iff₀ s0]; linarith only [s1, hG]
        linarith only [this]
      have := mul_le_mul_of_nonneg_left this (mul_nonneg q0 z0.le)
      refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    linarith only [m, g, t]
  have k5 := (erfc_pos √(ue a b w)).le
  have l := abs_le.1 k1
  unfold UA
  rw [abs_le]; constructor <;> linarith only [l.1, l.2, k2, k3, k4, k5, n0]
end

end Mathri.Special.BetaincReg.F64
