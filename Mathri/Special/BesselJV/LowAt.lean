/-
Row 0 at `x²/4 ≤ 137/5040`, down to `x = 0`, where `Y` and the logarithm have no bound: `J ≥ 23/25·t^a`, `-Y ≥ 6/25·t^{-a}` and the logarithm's part is
at most `3/4 + 6/5` times the latter (`low_size`), by `(Y/J)' = (2/π)/(x·J²)`. With the tables' absolute errors there (`tab_low`) both are near `J` and `Y`
relatively (`low_rel`), as `low_refl` asks.
-/
module

public import Mathri.Special.BesselJV.SmallCmp
public import Mathri.Special.BesselJV.SmallLow
import Mathri.Special.BesselN.F32.OscCell
import Mathri.Special.BesselV.SmallLow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Mathri.Special.BesselV

variable {a : ℝ}

/-- `t^{2a}·(2Φ(t) - 2Φ(z)) ≥ 2(1 - t/z)`. -/
private theorem phi_dif (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {t z : ℝ} (t0 : 0 < t) (z0 : 0 < z) :
    2 * (1 - t / z) ≤ t ^ a * t ^ a * (2 * phi (-a) t - 2 * phi (-a) z) := by
  have w0 : 0 < t / z := div_pos t0 z0
  rcases a0.eq_or_lt with rfl | h
  · rw [neg_zero, phi, phi, ite_eq_left rfl, ite_eq_left rfl, Real.rpow_zero]
    have := Real.log_le_sub_one_of_pos w0
    rw [Real.log_div t0.ne' z0.ne'] at this
    linarith only [this]
  · have T := Real.rpow_pos_of_pos t0 a
    have Z := Real.rpow_pos_of_pos z0 a
    have e : t ^ a * t ^ a * (2 * phi (-a) t - 2 * phi (-a) z) = (1 - (t / z) ^ (2 * a)) / a := by
      rw [phi, phi, ite_eq_right (neg_ne_zero.2 h.ne'), ite_eq_right (neg_ne_zero.2 h.ne'), show 2 * -a = -(a + a) by ring, show 2 * a = a + a by ring,
        Real.rpow_neg t0.le, Real.rpow_neg z0.le, Real.rpow_add t0, Real.rpow_add z0, Real.rpow_add w0, Real.div_rpow t0.le z0.le]
      field_simp; ring
    rw [e, le_div_iff₀ h]
    have := rpow_one_add_le_one_add_mul_self (s := t / z - 1) (p := 2 * a) (by linarith only [w0]) (by linarith only [a0]) (by linarith only [a1])
    rw [add_sub_cancel] at this
    linarith only [this]

/-- `t^{2a}·2Φ(z) ≤ -2·log z`, `t ≤ z ≤ 1`. -/
private theorem phi_top (a0 : 0 ≤ a) {t z : ℝ} (t0 : 0 < t) (tz : t ≤ z) (z1 : z ≤ 1) : t ^ a * t ^ a * (2 * phi (-a) z) ≤ -2 * Real.log z := by
  have z0 := t0.trans_le tz
  have T := (Real.rpow_pos_of_pos t0 a).le
  have k := Real.rpow_le_rpow t0.le tz a0
  refine (mul_le_mul_of_nonneg_right (mul_le_mul k k T (T.trans k)) (mul_nonneg two_pos.le (phi_nonneg _ z0 z1))).trans ?_
  rcases a0.eq_or_lt with rfl | h
  · rw [neg_zero, phi, ite_eq_left rfl, Real.rpow_zero]
    exact le_of_eq (by ring)
  · have Z := Real.rpow_pos_of_pos z0 a
    have e : z ^ a * z ^ a * (2 * phi (-a) z) = (1 - z ^ (2 * a)) / a := by
      rw [phi, ite_eq_right (neg_ne_zero.2 h.ne'), show 2 * -a = -(a + a) by ring, show 2 * a = a + a by ring, Real.rpow_neg z0.le, Real.rpow_add z0]
      field_simp; ring
    rw [e, div_le_iff₀ h, Real.rpow_def_of_pos z0]
    have := Real.add_one_le_exp (Real.log z * (2 * a))
    linarith only [this]

private theorem log_num : Real.log (1440 / 137) ≤ 24 / 10 := by
  have h := lnU_ge 6 (1440 / 137) (by norm_num)
  have k : ((lnU 6 (1440 / 137) : ℚ) : ℝ) ≤ ((24 / 10 : ℚ) : ℝ) := (Rat.cast_le (K := ℝ)).2 (by decide +kernel)
  push_cast at h k
  exact h.trans k

theorem low_size (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 5040) :
    23 / 25 ≤ jh 0 a x ∧ 6 / 25 ≤ -yh 0 a x ∧ |qh 0 a (x / 2)| ≤ 77 / 100 + 6 / 5 * -yh 0 a x := by
  set z : ℝ := Real.sqrt (4 * (137 / 1440)) with hz
  have z2 : z ^ 2 / 4 = 137 / 1440 := by rw [hz, Real.sq_sqrt (by norm_num)]; norm_num
  have z0 : 0 < z := Real.sqrt_pos.2 (by norm_num)
  have xz : x ≤ z := Real.le_sqrt_of_sq_le (by linarith only [y1])
  have S : ∀ u, x ≤ u → u ≤ z → 0 < u ∧ u ^ 2 / 4 ≤ 137 / 1440 := fun u h1 h2 => ⟨hx.trans_le h1, by
    have := pow_le_pow_left₀ (hx.le.trans h1) h2 2
    linarith only [this, z2]⟩
  obtain ⟨g1, g2⟩ := gam_bd a0 a1
  have hp := Real.pi_pos
  have p1 := Real.pi_lt_d4
  have t0 := half_pos hx
  have T := Real.rpow_pos_of_pos t0 a
  have Ti := Real.rpow_neg t0.le a
  have jx := j_bd a0 hx (by linarith only [y1])
  have nx := low_neg a0 a1 hx (by linarith only [y1])
  have nz := low_neg a0 a1 z0 z2.le
  have jz := low_pos a0 z0 z2.le
  have jp := low_pos a0 hx (by linarith only [y1])
  set g := (Real.Gamma (a + 1))⁻¹
  have g0 : 0 < g := by linarith only [g1]
  -- `Y/J` against the logarithm's part
  have d : ∀ u ∈ Set.Icc x z, HasDerivAt (fun u => yV a u / jV a u + 1 / (Real.pi * g ^ 2) * (2 * phi (-a) (u / 2)))
      (2 / Real.pi / (u * jV a u ^ 2) - 2 / Real.pi / (u * ((u / 2) ^ a * g) ^ 2)) u := fun u hu => by
    obtain ⟨u0, u1⟩ := S u hu.1 hu.2
    have j := low_pos a0 u0 u1
    have v0 := half_pos u0
    have U := Real.rpow_pos_of_pos v0 a
    have q := ((phi_has (-a) v0).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2 |>.const_mul (1 / (Real.pi * g ^ 2))
    refine (((yV_eq (.inl a0) u0).1.div (jV_has a u0) j.ne').add q).congr_deriv ?_
    rw [← wr_jv a0 u0, phi_eq, show 2 * -a = -(a + a) by ring, Real.rpow_neg v0.le, Real.rpow_add v0, sub_eq_add_neg]
    congr 1
    · field_simp; ring
    · rw [wr_jv a0 u0]; field_simp
  have m : MonotoneOn (fun u => yV a u / jV a u + 1 / (Real.pi * g ^ 2) * (2 * phi (-a) (u / 2))) (Set.Icc x z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu := interior_subset hu
    rw [(d u hu).deriv]
    obtain ⟨u0, u1⟩ := S u hu.1 hu.2
    have j := low_pos a0 u0 u1
    have := pow_le_pow_left₀ j.le (j_bd a0 u0 u1).2.1 2
    exact sub_nonneg.2 (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left this u0.le))
  have h := m (Set.left_mem_Icc.2 xz) (Set.right_mem_Icc.2 xz) xz
  have n := div_neg_of_neg_of_pos nz jz
  set D := 2 * phi (-a) (x / 2) - 2 * phi (-a) (z / 2) with hD
  have k1 : 1 / (Real.pi * g ^ 2) * D ≤ -yV a x / jV a x := by
    rw [neg_div]; simp only at h; rw [hD]; linarith only [h, n]
  have D1 := phi_dif a0 a1 t0 (half_pos z0)
  rw [← hD] at D1
  -- `x/z`
  have r : x / 2 / (z / 2) ≤ 535 / 1000 := by
    rw [div_le_iff₀ (half_pos z0)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (z / 2) ^ 2 = 137 / 1440 := by rw [← z2]; ring
    rw [mul_pow, this]; linarith only [y1]
  have D2 : 93 / 100 ≤ (x / 2) ^ a * (x / 2) ^ a * D := by linarith only [D1, r]
  have D0 : 0 < D := by
    by_contra c
    linarith only [D2, mul_nonpos_of_nonneg_of_nonpos (mul_pos T T).le (not_lt.1 c)]
  have ey : yh 0 a x = (x / 2) ^ a * yV a x := by rw [yh, Nat.cast_zero, zero_add]
  have ej : jh 0 a x = ((x / 2) ^ a)⁻¹ * jV a x := by rw [jh, Nat.cast_zero, zero_add, Ti]
  -- `-Y`
  have Y : (1 - x ^ 2 / 4) * ((x / 2) ^ a * (x / 2) ^ a * D) ≤ Real.pi * g * -yh 0 a x := by
    rw [le_div_iff₀ jp] at k1
    have b0 : 0 ≤ 1 / (Real.pi * g ^ 2) * D := by positivity
    have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left jx.1 b0).trans k1) (by positivity : 0 ≤ Real.pi * g * (x / 2) ^ a)
    rw [ey]
    refine (le_of_eq ?_).trans (this.trans (le_of_eq (by ring)))
    field_simp
  have pg : Real.pi * g ≤ 365 / 100 := by
    have := mul_le_mul p1.le g2 g0.le (by norm_num)
    exact this.trans (by norm_num)
  have Y0 : 0 < -yh 0 a x := by rw [ey]; have := mul_neg_of_pos_of_neg T nx; linarith only [this]
  refine ⟨?_, ?_, ?_⟩
  · rw [ej, ← div_eq_inv_mul, le_div_iff₀ T]
    refine le_trans ?_ jx.1
    have : 23 / 25 ≤ (1 - x ^ 2 / 4) * g := by
      have := mul_le_mul (by linarith only [y1] : 4903 / 5040 ≤ 1 - x ^ 2 / 4) (by linarith only [g1] : 949 / 1000 ≤ g) (by norm_num) (by linarith only [y1])
      linarith only [this]
    have := mul_le_mul_of_nonneg_left this T.le
    linarith only [this]
  · have := mul_le_mul_of_nonneg_right pg Y0.le
    have k := mul_le_mul (by linarith only [y1] : 4903 / 5040 ≤ 1 - x ^ 2 / 4) D2 (by norm_num) (by linarith only [y1])
    linarith only [this, k, Y]
  · have z1 : z / 2 ≤ 1 := by nlinarith only [z2, z0]
    have P := phi_top a0 t0 (by linarith only [xz] : x / 2 ≤ z / 2) z1
    have l : -2 * Real.log (z / 2) = Real.log (1440 / 137) := by
      have : Real.log ((z / 2) ^ 2) = 2 * Real.log (z / 2) := by rw [Real.log_pow]; norm_num
      rw [show (z / 2) ^ 2 = (1440 / 137 : ℝ)⁻¹ by rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, z2]; norm_num, Real.log_inv] at this
      linarith only [this]
    rw [l] at P
    have P := P.trans log_num
    have f0 : 0 ≤ 2 * phi (-a) (x / 2) := mul_nonneg two_pos.le (phi_nonneg _ t0 (by linarith only [xz, z1]))
    have cc := cC_le (μ := a) (by rw [abs_of_nonneg a0]; exact a1)
    have e : |qh 0 a (x / 2)| = |cC a| * ((x / 2) ^ a * (x / 2) ^ a * (2 * phi (-a) (x / 2))) := by
      rw [qh, Nat.cast_zero, zero_add, lam, show (x / 2) ^ a * (x / 2) ^ a * (cC a * (-2 * phi (-a) (x / 2))) =
        -(cC a * ((x / 2) ^ a * (x / 2) ^ a * (2 * phi (-a) (x / 2)))) by ring, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_pos T T).le f0)]
    have b0 := mul_nonneg (mul_pos T T).le f0
    rw [e]
    refine (mul_le_mul_of_nonneg_right cc b0).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ hp]
    have s : (x / 2) ^ a * (x / 2) ^ a * (2 * phi (-a) (x / 2)) = (x / 2) ^ a * (x / 2) ^ a * D + (x / 2) ^ a * (x / 2) ^ a * (2 * phi (-a) (z / 2)) := by rw [hD]; ring
    have W0 : 0 ≤ (x / 2) ^ a * (x / 2) ^ a * D := by linarith only [D2]
    have w1 := mul_le_mul_of_nonneg_right (by linarith only [y1] : 4903 / 5040 ≤ 1 - x ^ 2 / 4) W0
    have w2 := mul_le_mul_of_nonneg_right g2 (mul_pos hp Y0).le
    have := Real.pi_gt_d4
    rw [s]
    linarith only [Y, w1, w2, P, this, mul_pos hp Y0]

/-- The checks of the cell. -/
def RowC.lowOK (c : RowC) (P : List (List ℤ)) (L : List (List ℤ × ℕ)) (NG NH : List (List ℤ)) (g h : ℚ) : Bool :=
  decide (0 < c.D ∧ c.S.getD 0 1 = 0 ∧ c.S.getD (c.S.length - 1) 0 = c.D ∧ 2 ≤ c.S.length ∧ 2 ≤ c.E.length ∧ c.E.getD 0 1 = 0 ∧ c.E.getD 1 0 ≤ c.D ∧
    c.m + c.JM.length ≤ P.length ∧ c.HM.length = L.length ∧ c.m ≤ L.length ∧ 0 < NG.length ∧ 0 < NH.length ∧
    4 * c.yU 0 ≤ (c.JM.length + 1) * (c.m + c.JM.length + 1) ∧ 4 * c.yU 0 ≤ (L.length - c.m + 1) * (L.length + 1) ∧
    10 * c.JM.length / 2 ^ 64 + jE c.m (c.yU 0) c.JM.length ≤ c.xJ 0 ∧ 10 * c.HM.length / 2 ^ 48 + rowE c.m (c.yU 0) L ≤ c.xH 0) &&
  (NG.all fun r => decide (r.length ≤ 16)) && (NH.all fun r => decide (r.length ≤ 16)) &&
  (List.range (c.S.length - 1)).all fun i => decide (c.dG NG i 0 ≤ g ∧ c.dH i 0 ≤ h)

private theorem tri {a b c e₁ e₂ : ℝ} (h1 : |a - b| ≤ e₁) (h2 : |b - c| ≤ e₂) : |a - c| ≤ e₁ + e₂ := by
  have := abs_add_le (a - b) (b - c)
  rw [show a - b + (b - c) = a - c by ring] at this
  linarith only [this, h1, h2]

/-- The tables' absolute errors in the first cell. -/
theorem tab_low {c : RowC} {P Q : List (List ℤ)} {S : List ℤ} {L : List (List ℤ × ℕ)} {NG NH : List (List ℤ)} {g h : ℚ}
    (HS : ∀ s : ℝ, 0 < s → s ≤ 1 → Side (c.σ * s / 2) s P Q S) (hσ : c.σ = 1 ∨ c.σ = -1) (A : c.lowOK P L NG NH g h = true)
    (r1 : rowOK P Q S c.σ c.m 0 L = true) (k1 : jOKm P c.m c.N c.JM = true) (k3 : hOKm c.N L c.HM = true)
    (b5 : bxS c.tG 20 c.D c.S c.E c.RG (c.dg NG) = true) (b6 : bxS c.tH 20 c.D c.S c.E c.RP (c.dh NH) = true)
    {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ (c.yU 0 : ℚ)) :
    |ev2 (2 / 3 * (c.m + c.σ * s / 2) - (2 * c.gi + 1)) (8 / c.gd * (x ^ 2 / 4) - 1) NG / 2 ^ 120 - jh c.m (c.σ * s / 2) x| ≤ (g : ℝ) ∧
      |ev2 (4 * (c.m + c.σ * s / 2) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * (x ^ 2 / 4) - 1) NH / 2 ^ 120 +
        qh c.m (c.σ * s / 2) (x / 2) * jh c.m (c.σ * s / 2) x - yh c.m (c.σ * s / 2) x| ≤ (h : ℝ) := by
  obtain ⟨⟨⟨⟨D0, S0, S1, S2, E2, E0, E1, l1, h1, m1, n1, n2, Y1, Y3, e1, e3⟩, A3⟩, A4⟩, F⟩ : ((_ ∧ _) ∧ _) ∧ _ := by
    rw [RowC.lowOK] at A; simpa only [Bool.and_eq_true, decide_eq_true_eq] using A
  have D0' : (0 : ℝ) < c.D := by exact_mod_cast D0
  set y := x ^ 2 / 4 with hy
  have yp : 0 < y := by positivity
  have N0 : (0 : ℝ) < c.N := by rw [RowC.N]; positivity
  have YN : (c.Y : ℝ) = c.N / 16 := by rw [RowC.Y]; push_cast; ring
  set a := 16 * y / c.N with ha
  have hya : 16 * y = c.N * a := by rw [ha]; field_simp
  have hz : 16 * y = ((c.N : ℤ) : ℝ) * a := by push_cast; exact hya
  have a0 : 0 ≤ a := by positivity
  have yj : (c.yU 0 : ℝ) = c.N / 16 * c.E.getD 1 0 / c.D := by rw [RowC.yU, RowC.yE]; push_cast; rw [YN]
  have j1 : c.D * a ≤ (c.E.getD (0 + 1) 0 : ℝ) := by
    have y1 := y1
    rw [yj, le_div_iff₀ D0'] at y1
    have : (c.N : ℝ) * (c.D * a) ≤ c.N * c.E.getD 1 0 := by linear_combination 16 * y1 - (c.D : ℝ) * hya
    exact le_of_mul_le_mul_left this N0
  have a1 : a ≤ 1 := by
    have : (c.E.getD 1 0 : ℝ) ≤ c.D := by exact_mod_cast E1
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact j1.trans this) D0'
  have j0 : (c.E.getD 0 0 : ℝ) ≤ c.D * a := by
    have : c.E.getD 0 0 = 0 := by
      match h : c.E, E2 with
      | _ :: _, _ => rw [h] at E0; simpa using E0
    rw [this, Int.cast_zero]; positivity
  obtain ⟨i, hi, i0, i1⟩ := cell_of (E := c.S) (y := c.D * s) (c.S.length - 2) (by omega)
    (by have : c.S.getD 0 0 = 0 := by
          match h : c.S, S2 with
          | _ :: _, _ => rw [h] at S0; simpa using S0
        rw [this, Int.cast_zero]; positivity)
    (by rw [show c.S.length - 2 + 1 = c.S.length - 1 by omega, S1]; exact mul_le_of_le_one_right D0'.le s1)
  obtain ⟨F1, F2⟩ := of_decide_eq_true (List.all_eq_true.1 F i (List.mem_range.2 (by omega)))
  set μ := (c.σ : ℝ) * s / 2 with hμ
  have p1 : ∀ n : ℕ, |(-1 : ℝ) ^ n| = 1 := fun n => by rw [abs_pow, abs_neg, abs_one, one_pow]
  have dj0 : |ev2 a s c.JM / 2 ^ 64 - jh c.m μ x| ≤ (c.xJ 0 : ℝ) := by
    refine (tri (jOKm_spec k1 hz a0 a1 s0 s1) (jraw HS l1 hx y1 Y1 s0 s1)).trans ?_
    have : ((10 * c.JM.length / 2 ^ 64 + jE c.m (c.yU 0) c.JM.length : ℚ) : ℝ) ≤ c.xJ 0 := by exact_mod_cast e1
    push_cast at this; exact this
  have cH := hOKm_spec k3 h1 hz a0 a1 s0 s1
  have yr := yraw HS (by rcases hσ with h | h <;> rw [h] <;> norm_num) r1 m1 hx y1 Y3 s0 s1
  rw [← hμ] at yr
  have e3 : (10 * c.HM.length : ℝ) / 2 ^ 48 + rowE c.m (c.yU 0) L ≤ (c.xH 0 : ℝ) := by
    have : ((10 * c.HM.length / 2 ^ 48 + rowE c.m (c.yU 0) L : ℚ) : ℝ) ≤ c.xH 0 := by exact_mod_cast e3
    push_cast at this; exact this
  rw [RowC.dg, force2_eq, force2_eq] at b5
  rw [RowC.dh, force2_eq, force2_eq] at b6
  have B5 := bxS_spec b5 D0 hi (by omega : 0 + 1 < c.E.length) j0 j1 i0 i1
  have B6 := bxS_spec b6 D0 hi (by omega : 0 + 1 < c.E.length) j0 j1 i0 i1
  -- the tables
  have G1 : |ev2 (2 / 3 * (c.m + μ) - (2 * c.gi + 1)) (8 / c.gd * y - 1) NG / 2 ^ 120 - jh c.m μ x| ≤ (c.dG NG i 0 : ℝ) := by
    have gd0 : 0 < c.gd := by rw [RowC.gd]; split_ifs <;> norm_num
    have gd0' : (0 : ℝ) < c.gd := by exact_mod_cast gd0
    have h := difM_le (A := 2 * c.gd) (by exact_mod_cast (by omega : 0 < 2 * c.gd)) (by norm_num) n1 (by rw [tr_len]; norm_num) (tr_row 16 NG) (by norm_num) B5
    rw [tr_ev A3, tr_len] at h
    have t := tri h dj0
    rw [RowC.dG, RowC.fG]
    refine (le_of_eq ?_).trans (t.trans (le_of_eq ?_))
    · congr 5
      · rw [hμ]; push_cast; field_simp; ring
      · push_cast; field_simp; linear_combination hya
    · push_cast; rfl
  have H1 : |ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 + qh c.m μ (x / 2) * jh c.m μ x - yh c.m μ x| ≤ (c.dH i 0 : ℝ) := by
    have h := difM_le (A := 1) (B := 1) (by norm_num) (by norm_num) n2 (by rw [tr_len]; norm_num) (tr_row 16 NH) (by norm_num) B6
    rw [tr_ev A4, tr_len, F32.zsm_ev] at h
    have t : ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 + qh c.m μ (x / 2) * jh c.m μ x - yh c.m μ x =
        (ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 - (-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48)) +
          ((-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48 - suV s y 0 L) - yF L c.m μ s x) := by
      rw [yF_eq hx]; ring
    have h' : |ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 - (-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48)| ≤ (rAt c.RP i 0 : ℝ) * 2 ^ c.tH / 2 ^ 120 := by
      refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
      · have w : (c.N : ℝ) = (c.k + 1) ^ 2 + 136 := by rw [RowC.N]; push_cast; ring
        rw [← w, show (32 : ℝ) / c.N * y - 1 = (((-1 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * a) / ((1 : ℤ) : ℝ) by rw [ha]; push_cast; ring,
          show (4 : ℝ) * (c.m + μ) - (2 * c.k + 1) = (((4 * c.m - 2 * c.k - 1 : ℤ) : ℝ) + ((2 * c.σ : ℤ) : ℝ) * s) / ((1 : ℤ) : ℝ) by rw [hμ]; push_cast; ring]
        push_cast; rw [mul_div_assoc]
      · simp
    rw [t, RowC.dH]
    have u := abs_sub ((-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48 - suV s y 0 L)) (yF L c.m μ s x)
    rw [abs_mul, p1, one_mul] at u
    push_cast
    linarith only [abs_add_le (ev2 (4 * (c.m + μ) - (2 * c.k + 1)) (32 / ((c.k + 1) ^ 2 + 136) * y - 1) NH / 2 ^ 120 - (-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48))
      ((-1) ^ c.m * (ev2 a s c.HM / 2 ^ 48 - suV s y 0 L) - yF L c.m μ s x), u, h', cH, yr, e3]
  exact ⟨G1.trans (by exact_mod_cast F1), H1.trans (by exact_mod_cast F2)⟩

/-- Relative to `J` and to `Y`, `H + C·λ·G` for the program's `Y`. -/
theorem low_rel (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 5040) {G H g h ε : ℝ} (hG : |G - jh 0 a x| ≤ g)
    (hH : |H + qh 0 a (x / 2) * jh 0 a x - yh 0 a x| ≤ h) (e1 : g ≤ 23 / 25 * ε) (e2 : h + 77 / 100 * g ≤ 6 / 25 * (ε - 6 / 5 * g)) (e3 : 6 / 5 * g ≤ ε) :
    |G - jh 0 a x| ≤ ε * jh 0 a x ∧ |H + qh 0 a (x / 2) * G - yh 0 a x| ≤ ε * -yh 0 a x := by
  obtain ⟨s1, s2, s3⟩ := low_size a0 a1 hx y1
  have g0 := (abs_nonneg _).trans hG
  constructor
  · have := mul_le_mul_of_nonneg_left s1 (by linarith only [e1, g0] : 0 ≤ ε)
    linarith only [hG, this, e1]
  · rw [show H + qh 0 a (x / 2) * G - yh 0 a x = (H + qh 0 a (x / 2) * jh 0 a x - yh 0 a x) + qh 0 a (x / 2) * (G - jh 0 a x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have t1 := mul_le_mul s3 hG (abs_nonneg _) ((abs_nonneg _).trans s3)
    have t2 := mul_le_mul_of_nonneg_left s2 (sub_nonneg.2 e3)
    linarith only [hH, t1, t2, e2]

end Mathri.Special.BesselJV
