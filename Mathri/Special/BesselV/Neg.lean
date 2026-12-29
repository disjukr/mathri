/-
**`I_v` for `v = -a < 0`**: `I_{-a} = I_a + S`, `S = (2/π)·sin(πa)·K_a`. If both terms have the relative error `ε + δ·r`, `r = √(x² + a²)`,
their sum has an error of at most `2^-26·|f| + 2^-25·|x·f'|` (`neg_err`): no derivative in `v`.

* `S < 0`: then `a > 1`, and `x·f' = x·I_a' + |x·S'| ≥ (r/2)·(I_a + |S|)`, at a zero of `f` too.
* `S ≥ 0`: `x·f'` has zeros, near `I_a = S`, so `ε + δ·r ≤ 2^-26` has to hold there. For `a ≤ 2^23` (beyond, `v` is an integer) this is asked
  for `r ≤ 1.57·2^23`. Beyond, `x > 1.2·a` and `I_a ≥ 1 ≥ r·K_a` (`iV_ge_one`): `x·f' ≥ (r-2)·I_a`.
-/
module

public import Mathri.Special.BesselV.Refl
import Mathri.Special.BesselV.Lim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set MeasureTheory

variable {a x : ℝ}

private theorem cosh_ge (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have h : ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ Real.sinh s ^ 2 := fun s hs => pow_le_pow_left₀ hs (Real.self_le_sinh_iff.2 hs) 2
  have h2 : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rcases le_total 0 t with ht | ht
    · exact h _ (by linarith only [ht])
    · have := h (-(t / 2)) (by linarith only [ht])
      rwa [Real.sinh_neg, neg_sq, neg_sq] at this
  have e := Real.cosh_two_mul (t / 2)
  have e' := Real.cosh_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at e
  linarith only [h2, e, e']

/-- `K_w` for `|w| ≤ 5x/6`. -/
private theorem kV_small {w : ℝ} (hx : 20 ≤ x) (hw : |w| ≤ 5 / 6 * x) : kV w x ≤ Real.exp (-(13 / 20 * x)) := by
  have x0 : 0 < x := by linarith only [hx]
  have hi : Integrable fun t : ℝ => Real.exp (-(47 / 72 * x)) * Real.exp (-(x / 2) * (t - 5 / 6) ^ 2) :=
    ((integrable_exp_neg_mul_sq (half_pos x0)).comp_sub_right (5 / 6)).const_mul _
  have h1 : kV w x ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(47 / 72 * x)) * Real.exp (-(x / 2) * (t - 5 / 6) ^ 2) := by
    refine integral_mono_of_nonneg (.of_forall fun t => (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le) hi.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have t0 : (0 : ℝ) < t := ht
    have c1 : Real.cosh (w * t) ≤ Real.exp (5 / 6 * x * t) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos t0]
      have m := mul_le_mul_of_nonneg_right hw t0.le
      have m0 := mul_nonneg (abs_nonneg w) t0.le
      have := Real.exp_le_exp.2 (by linarith only [m0] : -(|w| * t) ≤ |w| * t)
      rw [Real.cosh_eq]
      linarith only [this, Real.exp_le_exp.2 m]
    have c2 := mul_le_mul_of_nonneg_left (cosh_ge t) x0.le
    calc Real.exp (-x * Real.cosh t) * Real.cosh (w * t) ≤ Real.exp (-x * Real.cosh t) * Real.exp (5 / 6 * x * t) :=
          mul_le_mul_of_nonneg_left c1 (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [c2])
  have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(47 / 72 * x)) * Real.exp (-(x / 2) * (t - 5 / 6) ^ 2) ≤ Real.exp (-(47 / 72 * x)) := by
    refine (setIntegral_le_integral hi (.of_forall fun t => by positivity)).trans ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(x / 2) * t ^ 2)), integral_gaussian]
    refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.sqrt_le_one.2 ?_)
    rw [div_le_one (half_pos x0)]
    linarith only [Real.pi_lt_d2, hx]
  exact (h1.trans h2).trans (Real.exp_le_exp.2 (by linarith only [x0]))

theorem iV_ge_one (ha : 0 < a) (hx : 20 ≤ x) (h : a ≤ 5 / 6 * x) : 1 ≤ iV a x := by
  have x0 : 0 < x := by linarith only [hx]
  have I0 := iV_pos (by linarith only [ha] : -1 < a) x0
  have k0 := kV_small (w := a) hx (by rwa [abs_of_pos ha])
  have k1 := kV_small (w := a - 1) hx (abs_le.2 ⟨by linarith only [ha, hx], by linarith only [h]⟩)
  set G := Real.exp (-(13 / 20 * x)) with hG
  have G0 : 0 < G := Real.exp_pos _
  have g : G * (4 * x) ≤ 1 := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith only [x0] : 0 ≤ 13 / 20 * x)
    have e : G * Real.exp (13 / 20 * x) = 1 := by rw [hG, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← e]
    refine mul_le_mul_of_nonneg_left ?_ G0.le
    have := mul_le_mul_of_nonneg_left hx x0.le
    linarith
  have w := wr_ikD a x0
  have kd : -kD a x ≤ 2 * x * G := by
    have hr := kV_rec (a - 1) x0
    rw [show a - 1 + 2 = a + 1 by ring, show a - 1 + 1 = a by ring] at hr
    have e : -kD a x = a * kV a x + x * kV (a - 1) x := by rw [kD, hr]; field_simp; ring
    rw [e]
    have m1 := mul_le_mul_of_nonneg_left k0 ha.le
    have m2 := mul_le_mul_of_nonneg_left k1 x0.le
    have m3 := mul_le_mul_of_nonneg_right h G0.le
    have m4 := mul_pos x0 G0
    linarith only [m1, m2, m3, m4]
  have id : iD a x ≤ 2 * x * iV a x := by
    refine (iD_le ha.le x0).trans (mul_le_mul_of_nonneg_right ?_ I0.le)
    have : √(x ^ 2 + a ^ 2) ≤ x + a := Real.sqrt_le_iff.2 ⟨by positivity, by linarith only [mul_pos x0 ha]⟩
    linarith only [this, h, x0]
  have m1 := mul_le_mul id k0 (kV_pos a x0).le (by positivity)
  have m2 := mul_le_mul_of_nonneg_left kd I0.le
  have m3 := mul_le_mul_of_nonneg_left g I0.le
  linarith only [w, m1, m2, m3]

/-- `x·(I_{-a})'`. -/
theorem iD_neg (a : ℝ) (hx : 0 < x) : iD (-a) x = iD a x + 2 / Real.pi * Real.sin (Real.pi * a) * kD a x := by
  have h1 := iV_hasD (-a) hx
  have h2 := (iV_hasD a hx).add ((kV_hasD a hx).const_mul (2 / Real.pi * Real.sin (Real.pi * a)))
  have h3 : HasDerivAt (iV (-a)) _ x := h2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx] with y hy using iV_neg a hy)
  have := h1.unique h3
  field_simp at this
  field_simp
  linarith only [this]

/-- **The sum of the two terms.** -/
theorem neg_err {I' S' ε δ : ℝ} (ha : 0 < a) (hx : 0 < x) (ε1 : ε ≤ 1 / 2 ^ 26) (δ1 : δ ≤ 1 / 2 ^ 28)
    (h23 : 0 < Real.sin (Real.pi * a) → a ≤ 2 ^ 23)
    (hb : √(x ^ 2 + a ^ 2) ≤ 157 / 100 * 2 ^ 23 → ε + δ * √(x ^ 2 + a ^ 2) ≤ 1 / 2 ^ 26)
    (hI : |I' - iV a x| ≤ (ε + δ * √(x ^ 2 + a ^ 2)) * iV a x)
    (hS : |S' - 2 / Real.pi * Real.sin (Real.pi * a) * kV a x| ≤
      (ε + δ * √(x ^ 2 + a ^ 2)) * |2 / Real.pi * Real.sin (Real.pi * a) * kV a x|) :
    |I' + S' - iV (-a) x| ≤ 1 / 2 ^ 26 * |iV (-a) x| + 1 / 2 ^ 25 * |iD (-a) x| := by
  have I0 := iV_pos (by linarith only [ha] : -1 < a) hx
  have K0 := kV_pos a hx
  have ig := iD_ge ha.le hx
  have kd := kD_le ha.le hx
  have r1 : √(x ^ 2 + a ^ 2) ≤ √(x ^ 2 + (a + 1) ^ 2) := Real.sqrt_le_sqrt (by linarith only [ha])
  have ra : a ≤ √(x ^ 2 + a ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x))
  have rb : a + 1 ≤ √(x ^ 2 + (a + 1) ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x))
  have r2 : √(x ^ 2 + a ^ 2) ≤ x + a := Real.sqrt_le_iff.2 ⟨by positivity, by linarith only [mul_pos hx ha]⟩
  have w := wr_ikD a hx
  have id0 := iD_nonneg ha.le hx
  have rs := Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + a ^ 2)
  rw [iV_neg a hx, iD_neg a hx]
  have s1 : |2 / Real.pi * Real.sin (Real.pi * a)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (Real.abs_sin_le_one _)
    rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  have sg : 2 / Real.pi * Real.sin (Real.pi * a) < 0 → 1 < a := fun h => by
    by_contra h1
    have : 0 ≤ Real.sin (Real.pi * a) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right Real.pi_pos.le (not_lt.1 h1))
    exact absurd h (not_lt.2 (mul_nonneg (div_pos two_pos Real.pi_pos).le this))
  have sp : 0 < 2 / Real.pi * Real.sin (Real.pi * a) → a ≤ 2 ^ 23 := fun h =>
    h23 (pos_of_mul_pos_right h (div_pos two_pos Real.pi_pos).le)
  generalize 2 / Real.pi * Real.sin (Real.pi * a) = σ at *
  set r := √(x ^ 2 + a ^ 2) with hr
  have r0 : 0 < r := ha.trans_le ra
  have t := abs_add_le (I' - iV a x) (S' - σ * kV a x)
  rw [show I' - iV a x + (S' - σ * kV a x) = I' + S' - (iV a x + σ * kV a x) by ring] at t
  rcases lt_or_ge σ 0 with h | h
  · have a1 := sg h
    have e : iD a x + σ * kD a x = iD a x + -σ * -kD a x := by ring
    have kn : 0 ≤ -kD a x := by linarith only [kd, mul_pos r0 K0]
    have σ0 : 0 < -σ := neg_pos.2 h
    rw [e, abs_of_nonneg (add_nonneg id0 (mul_nonneg σ0.le kn))]
    rw [abs_of_neg (mul_neg_of_neg_of_pos h K0)] at hS
    -- `x·I' ≥ I`, `r·I/2`
    have i1 : iV a x ≤ iD a x := by
      have := mul_le_mul_of_nonneg_right (by linarith only [rb, a1] : 1 ≤ √(x ^ 2 + (a + 1) ^ 2) - 1) I0.le
      linarith only [this, ig]
    have i2 : r * iV a x ≤ 2 * iD a x := by
      have := mul_le_mul_of_nonneg_right (by linarith only [rb, r1, a1] : r / 2 ≤ √(x ^ 2 + (a + 1) ^ 2) - 1) I0.le
      linarith only [this, ig]
    have k1 := mul_le_mul_of_nonneg_left (by linarith only [kd] : r * kV a x ≤ -kD a x) σ0.le
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a1.le.trans ra) K0.le) σ0.le
    have p1 := mul_le_mul_of_nonneg_right ε1 I0.le
    have p2 := mul_le_mul_of_nonneg_right δ1 (mul_pos r0 I0).le
    have p3 := mul_le_mul_of_nonneg_right ε1 (mul_pos σ0 K0).le
    have p4 := mul_le_mul_of_nonneg_right δ1 (mul_pos r0 (mul_pos σ0 K0)).le
    have p5 := abs_nonneg (iV a x + σ * kV a x)
    have q1 : (ε + δ * r) * iV a x ≤ 1 / 2 ^ 25 * iD a x := by linarith only [p1, p2, i1, i2, id0]
    have q2 : (ε + δ * r) * -(σ * kV a x) ≤ 1 / 2 ^ 25 * (-σ * -kD a x) := by linarith only [p3, p4, k1, k2, mul_nonneg σ0.le kn]
    linarith only [t, hI, hS, q1, q2, p5]
  · have S0 := mul_nonneg h K0.le
    rw [abs_of_nonneg S0] at hS
    rw [abs_of_nonneg (add_nonneg I0.le S0)]
    have t2 : |I' + S' - (iV a x + σ * kV a x)| ≤ (ε + δ * r) * (iV a x + σ * kV a x) := by linarith only [t, hI, hS]
    refine t2.trans ?_
    have f0 := add_nonneg I0.le S0
    rcases le_or_gt r (157 / 100 * 2 ^ 23) with hrr | hrr
    · have := mul_le_mul_of_nonneg_right (hb hrr) f0
      linarith only [this, abs_nonneg (iD a x + σ * kD a x)]
    -- the slope is that of `I`
    have hl : σ * kV a x ≤ iV a x ∧ (r - 2) * iV a x ≤ iD a x + σ * kD a x := by
      have i0 := mul_le_mul_of_nonneg_right (sub_le_sub_right r1 1) I0.le
      rcases h.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
        exact ⟨I0.le, by linarith only [i0, ig, I0]⟩
      have a2 := sp h0
      have xb : 6 / 5 * a ≤ x ∧ 20 ≤ x := by
        have q1 := mul_self_lt_mul_self (by norm_num) hrr
        have q2 := mul_self_le_mul_self ha.le a2
        constructor
        · refine le_of_sq_le_sq ?_ hx.le
          norm_num at q1 q2
          linarith only [q1, q2, rs]
        · refine le_of_sq_le_sq ?_ hx.le
          norm_num at q1 q2 ⊢
          linarith only [q1, q2, rs]
      have I1 := iV_ge_one ha xb.2 (by linarith only [xb.1])
      have σ1 := (abs_le.1 s1).2
      have kn : -kD a x ≤ 1 := by
        have m1 := mul_nonneg id0 K0.le
        have m2 := mul_pos r0 K0
        have m3 := mul_le_mul_of_nonneg_right I1 (by linarith only [kd, m2] : 0 ≤ -kD a x)
        linarith only [w, m1, m3]
      have m2 := mul_le_mul_of_nonneg_right σ1 (by linarith only [kd, mul_pos r0 K0] : 0 ≤ -kD a x)
      have m3 := mul_le_mul_of_nonneg_right σ1 K0.le
      have m4 := mul_le_mul_of_nonneg_right (by linarith only [hrr] : 1 ≤ r) K0.le
      exact ⟨by linarith only [m3, m4, kd, kn, I1], by linarith only [i0, ig, m2, kn, I1]⟩
    have p1 := mul_le_mul_of_nonneg_right ε1 f0
    have p2 := mul_le_mul δ1 hl.1 S0 (by norm_num)
    have p3 := mul_le_mul_of_nonneg_left p2 r0.le
    have p4 := mul_le_mul_of_nonneg_right δ1 (mul_pos r0 I0).le
    have p5 := le_abs_self (iD a x + σ * kD a x)
    have p6 := mul_le_mul_of_nonneg_right (by norm_num at hrr; linarith only [hrr] : 4 ≤ r) I0.le
    rw [show (ε + δ * r) * (iV a x + σ * kV a x) = ε * (iV a x + σ * kV a x) + δ * (r * iV a x) + r * (δ * (σ * kV a x)) by ring]
    have q1 : δ * (r * iV a x) + r * (δ * (σ * kV a x)) ≤ 1 / 2 ^ 27 * (r * iV a x) := by linarith only [p3, p4]
    have q2 : 1 / 2 ^ 27 * (r * iV a x) ≤ 1 / 2 ^ 25 * ((r - 2) * iV a x) := by linarith only [p6, I0]
    linarith only [p1, q1, q2, p5, hl.2]

/-- **From the errors of `I_a`, `K_a` and the sine**, relative: `η` of `(2/π)·sin(πa)`, `κ` of `K_a`. -/
theorem neg_err3 {I' σ' K' ε δ η κ : ℝ} (ha : 0 < a) (hx : 0 < x) (ε1 : ε ≤ 1 / 2 ^ 26) (δ1 : δ ≤ 1 / 2 ^ 28)
    (h23 : 0 < Real.sin (Real.pi * a) → a ≤ 2 ^ 23)
    (hb : √(x ^ 2 + a ^ 2) ≤ 157 / 100 * 2 ^ 23 → ε + δ * √(x ^ 2 + a ^ 2) ≤ 1 / 2 ^ 26)
    (hI : |I' - iV a x| ≤ (ε + δ * √(x ^ 2 + a ^ 2)) * iV a x) (η0 : 0 ≤ η)
    (hs : |σ' - 2 / Real.pi * Real.sin (Real.pi * a)| ≤ η * |2 / Real.pi * Real.sin (Real.pi * a)|)
    (hK : |K' - kV a x| ≤ κ * kV a x) (hp : η + κ + η * κ ≤ ε + δ * √(x ^ 2 + a ^ 2)) :
    |I' + σ' * K' - iV (-a) x| ≤ 1 / 2 ^ 26 * |iV (-a) x| + 1 / 2 ^ 25 * |iD (-a) x| := by
  refine neg_err ha hx ε1 δ1 h23 hb hI ?_
  have K0 := kV_pos a hx
  generalize 2 / Real.pi * Real.sin (Real.pi * a) = σ at *
  have t := abs_add_three ((σ' - σ) * kV a x) (σ * (K' - kV a x)) ((σ' - σ) * (K' - kV a x))
  rw [show (σ' - σ) * kV a x + σ * (K' - kV a x) + (σ' - σ) * (K' - kV a x) = σ' * K' - σ * kV a x by ring, abs_mul, abs_mul, abs_mul,
    abs_of_pos K0] at t
  rw [abs_mul, abs_of_pos K0]
  have m1 := mul_le_mul_of_nonneg_right hs K0.le
  have m2 := mul_le_mul_of_nonneg_left hK (abs_nonneg σ)
  have m3 := mul_le_mul hs hK (abs_nonneg _) (mul_nonneg η0 (abs_nonneg σ))
  have m4 := mul_le_mul_of_nonneg_right hp (mul_nonneg (abs_nonneg σ) K0.le)
  linarith only [t, m1, m2, m3, m4]

end Mathri.Special.BesselV
