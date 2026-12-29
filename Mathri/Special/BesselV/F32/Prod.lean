/-
A product of a table's part `g` and the exponential `w` (`prod_ok`): relatively as good as the parts, or a huge or a tiny number, as the
function is.
-/
module

public import Mathri.Special.BesselV.F32.ClSpec
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem ep : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 5 ∧ Real.exp 1 ^ 5 ≤ 2 ^ 8 := by
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num : (2.7 : ℝ) ≤ _)) 5)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) 5) (by norm_num)

theorem exp_big : (2 : ℝ) ^ 413 ≤ Real.exp 299 ∧ Real.exp 301 ≤ 2 ^ 488 := by
  constructor
  · have := pow_le_pow_left₀ (by positivity) ep.1 59
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul, mul_one] at this
    exact (by norm_num : (2 : ℝ) ^ 413 = 2 ^ (7 * 59)).le.trans (this.trans (Real.exp_le_exp.2 (by norm_num)))
  · have := pow_le_pow_left₀ (by positivity) ep.2 61
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul, mul_one] at this
    exact (Real.exp_le_exp.2 (by norm_num)).trans (this.trans (by norm_num : (2 : ℝ) ^ (8 * 61) = 2 ^ 488).le)

theorem exp_small : 1 / (2 : ℝ) ^ 488 ≤ Real.exp (-301) ∧ Real.exp (-299) ≤ 1 / 2 ^ 413 := by
  rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div]
  exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) exp_big.2, one_div_le_one_div_of_le (by positivity) exp_big.1⟩

theorem prod_ok {g w : Binary64} {G D V γ τ q : ℝ} (fg : Fin64 g) (fw : Fin64 w) (G0 : 1 / 2 ^ 70 ≤ G) (G1 : G ≤ 2 ^ 20) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1 / 2 ^ 20)
    (hg : |val g - G| ≤ γ * G) (τ1 : τ ≤ 1 / 2 ^ 20) (V0 : 0 < V) (hV : |G * Real.exp D - V| ≤ τ * V) (q0 : 0 ≤ q)
    (w0 : Real.exp (-301) ≤ val w) (w1 : val w ≤ Real.exp 301) (hw : |val w - Real.exp D| ≤ q * Real.exp D ∨
      (299 ≤ D ∧ Real.exp 299 ≤ val w) ∨ (D ≤ -300 ∧ val w ≤ Real.exp (-299))) :
    Fin64 (g * w) ∧ 0 < val (g * w) ∧ val (g * w) ≤ 2 ^ 510 ∧ (|val (g * w) - V| ≤ (q * (1 + 1 / 2 ^ 18) + γ + τ + 1 / 2 ^ 38) * V ∨
      (299 ≤ D ∧ 2 ^ 300 ≤ val (g * w) ∧ 2 ^ 300 ≤ V) ∨ (D ≤ -300 ∧ val (g * w) ≤ 1 / 2 ^ 300 ∧ V ≤ 1 / 2 ^ 300)) := by
  obtain ⟨b1, b2⟩ := exp_big
  obtain ⟨s1, s2⟩ := exp_small
  have Gp : 0 < G := lt_of_lt_of_le (by positivity) G0
  have gG : γ * G ≤ 1 / 2 ^ 20 * G := mul_le_mul_of_nonneg_right γ1 Gp.le
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  have g3 : G / 2 ≤ val g := by linarith only [g1, gG, Gp]
  have g4 : val g ≤ 2 ^ 21 := by linarith only [g2, gG, G1]
  have w0' := s1.trans w0
  have w1' := w1.trans b2
  have gp : 0 < val g := by linarith only [g3, Gp]
  have wp : 0 < val w := lt_of_lt_of_le (by positivity) w0'
  have m0 := mul_le_mul (g3.trans' (by linarith only [G0] : 1 / 2 ^ 71 ≤ G / 2)) w0' (by positivity) gp.le
  have m1 := mul_le_mul g4 w1' wp.le (by norm_num)
  rw [div_mul_div_comm, one_mul, ← pow_add] at m0
  obtain ⟨f, e⟩ := rl_mul fg fw (Rl.refl _) (Rl.refl _) (by norm_num) (by norm_num) (by norm_num)
    (mid_of (m := 559) (n := 509) m0 (m1.trans (by rw [← pow_add])) (by norm_num) (by norm_num))
  have P0 := mul_pos gp wp
  rw [Rl, abs_of_pos P0] at e
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have E0 := Real.exp_pos D
  have tV : τ * V ≤ 1 / 2 ^ 20 * V := mul_le_mul_of_nonneg_right τ1 V0.le
  obtain ⟨v1, v2⟩ := abs_le.1 hV
  refine ⟨f, by linarith only [e1, P0], ?_, hw.imp (fun hw => ?_) (.imp (fun ⟨d, hw⟩ => ⟨d, ?_, ?_⟩) fun ⟨d, hw⟩ => ⟨d, ?_, ?_⟩)⟩
  · have : (2 : ℝ) ^ 510 = 2 * (2 ^ 21 * 2 ^ 488) := by rw [← pow_add, ← pow_succ']
    linarith only [e2, m1, P0, this]
  · -- the parts, then the function
    set X := G * Real.exp D
    have X0 : 0 < X := mul_pos Gp E0
    have a1 : |val g * val w - X| ≤ (γ + q + γ * q) * X := by
      have t := abs_add_le ((val g - G) * val w) (G * (val w - Real.exp D))
      rw [show (val g - G) * val w + G * (val w - Real.exp D) = val g * val w - X by ring, abs_mul, abs_mul, abs_of_pos Gp, abs_of_pos wp] at t
      have w2 : val w ≤ (1 + q) * Real.exp D := by linarith only [(abs_le.1 hw).2]
      have t1 := mul_le_mul hg w2 wp.le (mul_nonneg γ0 Gp.le)
      have t2 := mul_le_mul_of_nonneg_left hw Gp.le
      linarith only [t, t1, t2]
    have γq : γ * q ≤ 1 / 2 ^ 20 * q := mul_le_mul_of_nonneg_right γ1 q0
    have a2 : (γ + q + γ * q) * X ≤ (γ + q * (1 + 1 / 2 ^ 20)) * X := mul_le_mul_of_nonneg_right (by linarith only [γq]) X0.le
    have X1 : X ≤ (1 + 1 / 2 ^ 20) * V := by linarith only [v2, tV]
    have a3 : (γ + q * (1 + 1 / 2 ^ 20) + 102 / 100 / 2 ^ 53 * (1 + 1 / 2 ^ 20 + q * (1 + 1 / 2 ^ 20))) * X ≤
        (γ + q * (1 + 1 / 2 ^ 20) + 102 / 100 / 2 ^ 53 * (1 + 1 / 2 ^ 20 + q * (1 + 1 / 2 ^ 20))) * ((1 + 1 / 2 ^ 20) * V) :=
      mul_le_mul_of_nonneg_left X1 (by positivity)
    have a4 : (γ + q * (1 + 1 / 2 ^ 20) + 102 / 100 / 2 ^ 53 * (1 + 1 / 2 ^ 20 + q * (1 + 1 / 2 ^ 20))) * (1 + 1 / 2 ^ 20) ≤
        q * (1 + 1 / 2 ^ 18) + γ + 1 / 2 ^ 38 := by linarith only [γ1, q0]
    have a5 := mul_le_mul_of_nonneg_right a4 V0.le
    have γX : γ * X ≤ 1 / 2 ^ 20 * X := mul_le_mul_of_nonneg_right γ1 X0.le
    have t1 := abs_sub_le (val (g * w)) (val g * val w) X
    have t2 := abs_sub_le (val (g * w)) X V
    have a6 := (abs_le.1 a1).2
    have c1 := a1.trans a2
    have c2 : (γ + q * (1 + 1 / 2 ^ 20)) * X ≤ (1 / 2 ^ 20 + q * (1 + 1 / 2 ^ 20)) * X := mul_le_mul_of_nonneg_right (by linarith only [γ1]) X0.le
    have c3 : val g * val w ≤ (1 + (1 / 2 ^ 20 + q * (1 + 1 / 2 ^ 20))) * X := by linarith only [a6, a2, c2]
    have c4 : (0 + 0 + 101 / 100) / 2 ^ 53 * (val g * val w) ≤ 102 / 100 / 2 ^ 53 * (1 + 1 / 2 ^ 20 + q * (1 + 1 / 2 ^ 20)) * X := by
      linarith only [c3, P0]
    clear_value X
    generalize val g * val w = A at *
    linarith only [t1, t2, c1, c4, a3, a5, e, hV]
  · have m := mul_le_mul (g3.trans' (by linarith only [G0] : 1 / 2 ^ 71 ≤ G / 2)) (b1.trans hw) (by positivity) gp.le
    rw [div_mul_eq_mul_div, one_mul, show (2 : ℝ) ^ 413 = 2 ^ 71 * (2 ^ 42 * 2 ^ 300) by rw [← pow_add, ← pow_add], mul_div_cancel_left₀ _ (by positivity)] at m
    have : (0 : ℝ) < 2 ^ 300 := by positivity
    linarith only [m, e1, P0, this]
  · have m := mul_le_mul G0 (b1.trans (Real.exp_le_exp.2 d)) (by positivity) Gp.le
    rw [div_mul_eq_mul_div, one_mul, show (2 : ℝ) ^ 413 = 2 ^ 70 * (2 ^ 43 * 2 ^ 300) by rw [← pow_add, ← pow_add], mul_div_cancel_left₀ _ (by positivity)] at m
    have : (0 : ℝ) < 2 ^ 300 := by positivity
    linarith only [m, v2, tV, V0, this]
  · have m := mul_le_mul g4 (hw.trans s2) wp.le (by norm_num)
    have : (1 : ℝ) / 2 ^ 413 ≤ 1 / 2 ^ 340 := i2_le (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 340 = 1 / 2 ^ 40 * (1 / 2 ^ 300) by rw [div_mul_div_comm, one_mul, ← pow_add]] at this
    have p : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
    linarith only [m, e2, P0, this, p]
  · have m := mul_le_mul G1 ((Real.exp_le_exp.2 (by linarith only [d] : D ≤ -299)).trans s2) E0.le (by norm_num)
    have : (1 : ℝ) / 2 ^ 413 ≤ 1 / 2 ^ 340 := i2_le (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 340 = 1 / 2 ^ 40 * (1 / 2 ^ 300) by rw [div_mul_div_comm, one_mul, ← pow_add]] at this
    have p : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
    linarith only [m, v1, tV, V0, this, p]

end Mathri.Special.BesselV.F32
