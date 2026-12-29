/-
`J = P·G` and `Y = H/P - J·C` in binary64 against `T·jh` and `yh/T`, `T` the power that `P` stands for (`mix_ok`), and that these errors are
small enough (`mix_fin`).
-/
module

public import Mathri.Special.BesselJV.F32.Part
import Mathri.Special.BesselJV.Refl
import Mathri.Special.BesselJV.F32.SmallE1
import Mathri.Special.BesselV.F32.EmSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselV.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {P G H C : Binary64} {T jh yh q g h Q bJ bY mJ mY : ℝ}

private theorem scale {T x e : ℝ} (T0 : 0 < T) (h : |x| ≤ e) : |T * x| ≤ T * e := by
  rw [abs_mul, abs_of_pos T0]; exact mul_le_mul_of_nonneg_left h T0.le

/-- `P·G`. -/
theorem mixJ_ok (fP : Fin64 P) (fG : Fin64 G) (T0 : 1 / 2 ^ 432 ≤ T) (T1 : T ≤ 2 ^ 20) (hP : |val P - T| ≤ 125 / 10 ^ 15 * T) (hG : |val G - jh| ≤ g)
    (hj : |jh| ≤ bJ) (b1 : bJ ≤ 2 ^ 22) (g0 : 1 / 2 ^ 44 ≤ g) (g1 : g ≤ 1) :
    Fin64 (P * G) ∧ |val (P * G) - T * jh| ≤ T * ((1 + 1 / 10 ^ 6) * g + 13 / 10 ^ 14 * bJ) := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have G1 : |val G| ≤ bJ + g := by linarith only [abs_sub_abs_le_abs_sub (val G) jh, hG, hj]
  have bg : 0 ≤ bJ + g := (abs_nonneg _).trans G1
  have P1 : |val P| ≤ 1001 / 1000 * T := by
    have := abs_sub_abs_le_abs_sub (val P) T
    rw [abs_of_pos Tp] at this; linarith only [this, hP, Tp]
  have PG : |val P * val G| ≤ 1001 / 1000 * T * (bJ + g) := by rw [abs_mul]; exact mul_le_mul P1 G1 (abs_nonneg _) (by positivity)
  obtain ⟨f, e⟩ := mulA fP fG (PG.trans (by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left T1 (by norm_num)) (by linarith only [b1, g1] : bJ + g ≤ 2 ^ 22 + 1) bg (by positivity)).trans ?_
    exact le_trans (by norm_num) (p2_le (by norm_num : 43 ≤ 900))))
  refine ⟨f, ?_⟩
  have a1 : |(val P - T) * val G| ≤ 125 / 10 ^ 15 * T * (bJ + g) := by rw [abs_mul]; exact mul_le_mul hP G1 (abs_nonneg _) (by positivity)
  have a2 := scale Tp hG
  have t := abs_add_three (val (P * G) - val P * val G) ((val P - T) * val G) (T * (val G - jh))
  rw [show val (P * G) - val P * val G + (val P - T) * val G + T * (val G - jh) = val (P * G) - T * jh by ring] at t
  have k : (1 : ℝ) / 2 ^ 1000 ≤ T * g * (1 / 10 ^ 7) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul T0 g0 (by positivity) Tp.le) (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 10 ^ 7) (by positivity))
    rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul, ← pow_add, ← pow_add]; exact i2_le (by norm_num)
  have b0 : 0 ≤ T * bJ := mul_nonneg Tp.le ((abs_nonneg _).trans hj)
  have Tg : 0 ≤ T * g := mul_nonneg Tp.le (le_trans (by positivity) g0)
  generalize (1 : ℝ) / 2 ^ 1000 = w at *
  norm_num [-abs_mul] at e PG a1 k ⊢
  linarith only [t, e, PG, a1, a2, k, b0, Tg]

/-- `H/P - J·C`. -/
theorem mixY_ok {J : Binary64} (fP : Fin64 P) (fH : Fin64 H) (fJ : Fin64 J) (fC : Fin64 C) (T0 : 1 / 2 ^ 432 ≤ T) (T1 : T ≤ 2 ^ 20)
    (hP : |val P - T| ≤ 125 / 10 ^ 15 * T) (hJ : |val J - T * jh| ≤ T * ((1 + 1 / 10 ^ 6) * g + 13 / 10 ^ 14 * bJ))
    (hj : |jh| ≤ bJ) (b1 : bJ ≤ 2 ^ 22) (g0 : 1 / 2 ^ 44 ≤ g) (g1 : g ≤ 1) (h0 : 1 / 2 ^ 44 ≤ h) (h1 : h ≤ 2 ^ 22)
    (Q0 : 1 / 16 ≤ Q) (Q1 : Q ≤ 2 ^ 60) (hq : |q| ≤ 31831 / 100000 * Q) (hC : |T ^ 2 * val C + q| ≤ 14751 / 10 ^ 14 * Q)
    (hH : |val H + q * jh - yh| ≤ h) (hy : |yh| ≤ 2 * mY) (m1 : mY ≤ 2 ^ 22) :
    Fin64 (H / P - J * C) ∧ |T * val (H / P - J * C) - yh| ≤
      (1 + 2 / 10 ^ 6) * (h + 31831 / 100000 * Q * g + 3 / 2 * Q * bJ / 2 ^ 33) + 3 / 10 ^ 13 * mY := by
  have Tp : 0 < T := lt_of_lt_of_le (by positivity) T0
  have bJ0 := (abs_nonneg _).trans hj
  have mY0 : 0 ≤ mY := by linarith only [(abs_nonneg _).trans hy]
  have Qp : 0 < Q := lt_of_lt_of_le (by norm_num) Q0
  have gp : 0 < g := lt_of_lt_of_le (by positivity) g0
  have hp : 0 < h := lt_of_lt_of_le (by positivity) h0
  have QJ := mul_nonneg Qp.le bJ0
  have Qg := mul_nonneg Qp.le gp.le
  have i1 : (1 : ℝ) / T ≤ 2 ^ 432 := by
    rw [div_le_iff₀ Tp]; have := mul_le_mul_of_nonneg_left T0 (by positivity : (0 : ℝ) ≤ 2 ^ 432)
    rwa [mul_one_div_cancel (by positivity)] at this
  -- `J = T·u`
  obtain ⟨u, hu⟩ : ∃ u, val J = T * u := ⟨val J / T, by field_simp⟩
  have uj : |u - jh| ≤ (1 + 1 / 10 ^ 6) * g + 13 / 10 ^ 14 * bJ := by
    rw [hu, ← mul_sub, abs_mul, abs_of_pos Tp] at hJ; exact le_of_mul_le_mul_left hJ Tp
  have u1 : |u| ≤ (1 + 1 / 10 ^ 12) * bJ + 2 * g := by linarith only [abs_sub_abs_le_abs_sub u jh, uj, hj, bJ0, gp]
  have u2 : |u| ≤ 2 ^ 23 := by linarith only [u1, b1, g1]
  -- `T²·u·C`
  have c1 : |T ^ 2 * val C| ≤ 31832 / 100000 * Q := by
    have := abs_sub_abs_le_abs_sub (T ^ 2 * val C) (-q)
    rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, hC, hq, Qp]
  have c2 : |T * (val J * val C) + q * jh| ≤ 31831 / 100000 * Q * ((1 + 1 / 10 ^ 6) * g + 13 / 10 ^ 14 * bJ) + 14751 / 10 ^ 14 * Q * ((1 + 1 / 10 ^ 12) * bJ + 2 * g) := by
    rw [hu, show T * (T * u * val C) + q * jh = u * (T ^ 2 * val C + q) - q * (u - jh) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul u1 hC (abs_nonneg _) (by positivity)
    have b := mul_le_mul hq uj (abs_nonneg _) (by positivity)
    linarith only [a, b]
  have c3 : |T * (val J * val C)| ≤ ((1 + 1 / 10 ^ 12) * bJ + 2 * g) * (31832 / 100000 * Q) := by
    rw [hu, show T * (T * u * val C) = u * (T ^ 2 * val C) by ring, abs_mul]; exact mul_le_mul u1 c1 (abs_nonneg _) (by positivity)
  have undo : ∀ {z e : ℝ}, |T * z| ≤ e → |z| ≤ 2 ^ 432 * e := fun {z e} hz => by
    have e0 := (abs_nonneg _).trans hz
    rw [abs_mul, abs_of_pos Tp] at hz
    calc |z| = 1 / T * (T * |z|) := by field_simp
      _ ≤ 2 ^ 432 * e := mul_le_mul i1 hz (by positivity) (by positivity)
  have big : ∀ {e : ℝ} {n : ℕ}, e ≤ 2 ^ n → n ≤ 467 → (2 : ℝ) ^ 432 * e ≤ 2 ^ 899 := fun {e n} he hn => by
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [← pow_add]; exact p2_le (by omega)
  have b89 : (2 : ℝ) ^ 899 ≤ 2 ^ 900 := p2_le (by norm_num)
  have s3 : ((1 + 1 / 10 ^ 12) * bJ + 2 * g) * (31832 / 100000 * Q) ≤ 2 ^ 83 := by
    refine (mul_le_mul (by linarith only [b1, g1] : (1 + 1 / 10 ^ 12) * bJ + 2 * g ≤ 2 ^ 23) (by linarith only [Q1, Qp] : 31832 / 100000 * Q ≤ 2 ^ 60) (by positivity) (by positivity)).trans ?_
    norm_num
  obtain ⟨fM, eM⟩ := mulA fJ fC (((undo c3).trans (big s3 (by norm_num))).trans b89)
  -- `H/P`
  have H1 : |val H| ≤ 2 * mY + 31831 / 100000 * Q * bJ + h := by
    have a := abs_add_three (val H + q * jh - yh) yh (-(q * jh))
    rw [show val H + q * jh - yh + yh + -(q * jh) = val H by ring, abs_neg, abs_mul] at a
    linarith only [a, hH, hy, mul_le_mul hq hj (abs_nonneg _) (by positivity)]
  have P0 : T * (1 - 125 / 10 ^ 15) ≤ val P := by linarith only [(abs_le.1 hP).1]
  have Pp : 0 < val P := lt_of_lt_of_le (by positivity) P0
  have hq1 : |T * (val H / val P) - val H| ≤ 1251 / 10 ^ 16 * |val H| := by
    rw [show T * (val H / val P) - val H = val H * ((T - val P) / val P) by field_simp, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos Pp, div_le_iff₀ Pp, abs_sub_comm]; linarith only [hP, P0, Tp]
  have hq2 : |T * (val H / val P)| ≤ 1001 / 1000 * |val H| := by
    linarith only [abs_sub_abs_le_abs_sub (T * (val H / val P)) (val H), hq1, abs_nonneg (val H)]
  have QJ2 : 31831 / 100000 * Q * bJ ≤ 2 ^ 82 := by
    refine (mul_le_mul (by linarith only [Q1, Qp] : 31831 / 100000 * Q ≤ 2 ^ 60) b1 bJ0 (by positivity)).trans (by norm_num)
  have s4 : 1001 / 1000 * |val H| ≤ 2 ^ 84 := by linarith only [H1, QJ2, m1, h1]
  obtain ⟨fN, eN⟩ := divA fH fP Pp.ne' (((undo hq2).trans (big s4 (by norm_num))).trans b89)
  have e0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := (i2_le (Nat.zero_le _)).trans (by norm_num)
  have N1 : |val (H / P) - val (J * C)| ≤ 2 ^ 900 := by
    have y1 : |val J * val C| ≤ 2 ^ 515 := (undo c3).trans ((mul_le_mul_of_nonneg_left s3 (by positivity)).trans (le_of_eq (by rw [← pow_add])))
    have y2 : |val H / val P| ≤ 2 ^ 516 := (undo hq2).trans ((mul_le_mul_of_nonneg_left s4 (by positivity)).trans (le_of_eq (by rw [← pow_add])))
    have z1 := abs_sub_abs_le_abs_sub (val (J * C)) (val J * val C)
    have z2 := abs_sub_abs_le_abs_sub (val (H / P)) (val H / val P)
    have z3 : (2 : ℝ) ^ 516 ≤ 2 ^ 520 := p2_le (by norm_num)
    have z4 : (2 : ℝ) ^ 515 ≤ 2 ^ 520 := p2_le (by norm_num)
    have z5 : (2 : ℝ) ^ 523 ≤ 2 ^ 900 := p2_le (by norm_num)
    have z6 : (2 : ℝ) ^ 523 = 8 * 2 ^ 520 := by rw [pow_add _ 520 3]; ring
    have z7 : (1 : ℝ) ≤ 2 ^ 520 := one_le_pow₀ (by norm_num)
    have i := abs_sub (val (H / P)) (val (J * C))
    generalize (2 : ℝ) ^ 520 = z at *
    linarith only [i, z1, z2, y1, y2, eM, eN, z3, z4, z5, z6, z7, e0, abs_nonneg (val J * val C), abs_nonneg (val H / val P)]
  obtain ⟨fR, eR⟩ := subA fN fM N1
  refine ⟨fR, ?_⟩
  -- everything times `T`
  have sM := scale Tp eM
  have sN := scale Tp eN
  have sR := scale Tp eR
  rw [mul_add, show T * (1 / 2 ^ 53 * |val J * val C|) = 1 / 2 ^ 53 * |T * (val J * val C)| by rw [abs_mul T, abs_of_pos Tp]; ring, mul_sub] at sM
  rw [mul_add, show T * (1 / 2 ^ 53 * |val H / val P|) = 1 / 2 ^ 53 * |T * (val H / val P)| by rw [abs_mul T, abs_of_pos Tp]; ring, mul_sub] at sN
  rw [mul_add, show T * (1 / 2 ^ 53 * |val (H / P) - val (J * C)|) = 1 / 2 ^ 53 * |T * val (H / P) - T * val (J * C)| by rw [← mul_sub, abs_mul T, abs_of_pos Tp]; ring,
    mul_sub, mul_sub] at sR
  have k : T * (1 / 2 ^ 1000) ≤ h * (1 / 10 ^ 8) := by
    refine (mul_le_mul_of_nonneg_right T1 (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h0 (by norm_num)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 10 ^ 8) (by positivity))
    rw [show (2 : ℝ) ^ 1000 = 2 ^ 20 * 2 ^ 980 by rw [← pow_add], mul_one_div, div_mul_eq_div_div, div_self (by positivity), div_mul_div_comm, one_mul, ← pow_add]
    exact i2_le (by norm_num)
  generalize T * (1 / 2 ^ 1000) = w at *
  generalize T * val (H / P) = n at *
  generalize T * val (J * C) = m at *
  generalize T * (val H / val P) = n' at *
  generalize T * (val J * val C) = m' at *
  generalize T * val (H / P - J * C) = r at *
  have d1 := abs_sub (n) m
  have d2 := abs_sub_abs_le_abs_sub n n'
  have d3 := abs_sub_abs_le_abs_sub m m'
  have t : |r - yh| ≤ |r - (n - m)| + |n - n'| + |n' - val H| + |m - m'| + |m' + q * jh| + |val H + q * jh - yh| := by
    rw [show r - yh = (r - (n - m)) + (n - n') + (n' - val H) + -(m - m') + -(m' + q * jh) + (val H + q * jh - yh) by ring]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
    rw [abs_neg]
    refine add_le_add_left ((abs_add_le _ _).trans ?_) _
    rw [abs_neg]
    exact add_le_add_left (abs_add_three _ _ _) _
  norm_num [-abs_mul] at sM sN sR hq1 hq2 c2 c3 k H1 ⊢
  linarith only [t, d1, d2, d3, sM, sN, sR, hq1, hq2, c2, c3, k, H1, hH, QJ, Qg, hp, mY0, bJ0, gp]

/-- The errors in `J` and `Y` together. -/
theorem mix_fin {a x : ℝ} (a0 : 0 ≤ a) (x0 : 0 < x) {j y : ℝ} (Tp : 0 < T) (hJ : |j - T * jh| ≤ T * ((1 + 1 / 10 ^ 6) * g + 13 / 10 ^ 14 * bJ))
    (hY : |T * y - yh| ≤ (1 + 2 / 10 ^ 6) * (h + 31831 / 100000 * Q * g + 3 / 2 * Q * bJ / 2 ^ 33) + 3 / 10 ^ 13 * mY)
    (eJ : jV a x = T * jh) (eY : T * yV a x = yh) (dJ : |jD a x| ≤ T * mJ) (dY : T * |yD a x| ≤ mY) (hj : |jh| ≤ bJ) (bm : bJ ≤ 2 * mJ) (hy : |yh| ≤ bY) (ym : bY ≤ 2 * mY)
    (gp : 0 ≤ g) (hp : 0 ≤ h) (Qp : 0 ≤ Q)
    (fin : 15708 / 10000 * (mJ * (h + 31831 / 100000 * Q * g + 3 / 2 * Q * bJ / 2 ^ 33) + mY * g + 7 * (mJ * mY) / 2 ^ 35) ≤ 19 / 20 / 2 ^ 25)
    (fin2 : 15708 / 10000 * ((mJ + bJ) * (h + 31831 / 100000 * Q * g + 3 / 2 * Q * bJ / 2 ^ 33) + (mY + bY) * g + 21 * (mJ * mY) / 2 ^ 35) ≤ 2 * (19 / 20 / 2 ^ 25))
    (c s : ℝ) :
    |c * (j - jV a x) - s * (y - yV a x)| + 5 / 10 ^ 11 * (|c * j| + |s * y|) ≤ 985 / 1000 / 2 ^ 25 * CV a x c s := by
  have bJ0 := (abs_nonneg _).trans hj
  have bY0 := (abs_nonneg _).trans hy
  have mJ0 : 0 ≤ mJ := by linarith only [bJ0, bm]
  have mY0 : 0 ≤ mY := by linarith only [bY0, ym]
  have w := wr_jv a0 x0
  have abT : ∀ z : ℝ, T * |z| = |T * z| := fun z => by rw [abs_mul, abs_of_pos Tp]
  have dJ' : 1 / T * |jD a x| ≤ mJ := by rw [one_div_mul_eq_div, div_le_iff₀ Tp, mul_comm]; exact dJ
  have hj' : 1 / T * |jV a x| ≤ bJ := by rw [one_div_mul_eq_div, div_le_iff₀ Tp, eJ, abs_mul, abs_of_pos Tp, mul_comm]; exact mul_le_mul_of_nonneg_right hj Tp.le
  have hy' : T * |yV a x| ≤ bY := by rw [abT, eY]; exact hy
  have pi2 : Real.pi / 2 ≤ 15708 / 10000 := by have := Real.pi_lt_d4; linarith only [this]
  have C0 := CV_nonneg a x c s
  set A := (1 + 1 / 10 ^ 6) * g + 13 / 10 ^ 14 * bJ with hA
  set B := (1 + 2 / 10 ^ 6) * (h + 31831 / 100000 * Q * g + 3 / 2 * Q * bJ / 2 ^ 33) + 3 / 10 ^ 13 * mY with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have K : ∀ {δJ δY e₁ e₂ : ℝ}, 0 ≤ e₁ → 0 ≤ e₂ → |δJ| ≤ T * e₁ → T * |δY| ≤ e₂ → |c * δJ - s * δY| ≤
      15708 / 10000 * (e₁ * mY + e₂ * mJ) * |c * jV a x - s * yV a x| + 15708 / 10000 * (e₁ * bY + e₂ * bJ) * |c * jD a x - s * yD a x| :=
    fun {δJ δY e₁ e₂} p1 p2 g1 g2 => by
      have g2 : |δY| ≤ 1 / T * e₂ := by rw [one_div_mul_eq_div, le_div_iff₀ Tp, mul_comm]; exact g2
      have pp : ∀ {F D m₁ m₂ : ℝ}, T * |F| ≤ m₁ → 1 / T * |D| ≤ m₂ → Real.pi / 2 * (T * e₁ * |F| + 1 / T * e₂ * |D|) ≤ 15708 / 10000 * (e₁ * m₁ + e₂ * m₂) :=
        fun {F D m₁ m₂} h1 h2 => mul_le_mul pi2 (by linarith only [mul_le_mul_of_nonneg_left h1 p1, mul_le_mul_of_nonneg_left h2 p2]) (by positivity) (by norm_num)
      have r := refl_two w c s g1 g2
      have r1 := mul_le_mul_of_nonneg_right (pp dY dJ') (abs_nonneg (c * jV a x - s * yV a x))
      have r2 := mul_le_mul_of_nonneg_right (pp hy' hj') (abs_nonneg (c * jD a x - s * yD a x))
      linarith only [r, r1, r2]
  have h1 := K A0 B0 (δJ := j - jV a x) (δY := y - yV a x) (by rw [eJ]; exact hJ) (by rw [abT, mul_sub, eY]; exact hY)
  obtain ⟨σ, τ, σ1, τ1, st⟩ := abs_add_two (c * j) (s * y)
  have h2 := K (δJ := σ * j) (δY := τ * y) (e₁ := bJ + A) (e₂ := bY + B) (by positivity) (by positivity)
    (by
      rw [abs_mul, σ1, one_mul]
      have := abs_sub_abs_le_abs_sub j (T * jh)
      rw [abs_mul T, abs_of_pos Tp] at this
      linarith only [this, hJ, mul_le_mul_of_nonneg_left hj Tp.le])
    (by
      rw [abs_mul, τ1, one_mul, abT]
      linarith only [abs_sub_abs_le_abs_sub (T * y) yh, hY, hy])
  rw [show c * (σ * j) - s * (τ * y) = σ * (c * j) - τ * (s * y) by ring, ← st] at h2
  have n1 := mul_le_mul_of_nonneg_right bm mY0
  have n2 := mul_nonneg mJ0 mY0
  have n3 := mul_nonneg mJ0 (mul_nonneg Qp gp)
  have n4 := mul_nonneg mJ0 (mul_nonneg Qp bJ0)
  have n5 := mul_nonneg mJ0 hp
  have n6 := mul_nonneg mY0 gp
  have m1 := mul_le_mul_of_nonneg_left ym mJ0
  have m2 := mul_le_mul bm ym bY0 (by positivity)
  have m3 := mul_nonneg bJ0 (mul_nonneg Qp gp)
  have m4 := mul_nonneg bJ0 (mul_nonneg Qp bJ0)
  have m5 := mul_nonneg bJ0 hp
  have m6 := mul_nonneg bY0 gp
  have key1 : 15708 / 10000 * (A * mY + B * mJ) + 5 / 10 ^ 11 * (15708 / 10000 * ((bJ + A) * mY + (bY + B) * mJ)) ≤ 985 / 1000 / 2 ^ 25 := by
    rw [hA, hB]
    norm_num at fin ⊢
    linarith only [fin, n1, n2, n3, n4, n5, n6, m1]
  have key2 : 15708 / 10000 * (A * mY + B * mJ) + 5 / 10 ^ 11 * (15708 / 10000 * ((bJ + A) * mY + (bY + B) * mJ)) +
      (15708 / 10000 * (A * bY + B * bJ) + 5 / 10 ^ 11 * (15708 / 10000 * ((bJ + A) * bY + (bY + B) * bJ))) ≤ 2 * (985 / 1000 / 2 ^ 25) := by
    rw [hA, hB]
    norm_num at fin2 ⊢
    linarith only [fin2, n1, n2, n3, n4, n5, n6, m1, m2, m3, m4, m5, m6]
  have := aL_mix (by positivity) key1 key2 (c * jV a x - s * yV a x) (c * jD a x - s * yD a x)
  change _ ≤ _ * CV a x c s at this
  linarith only [this, h1, h2]

/-- For a tiny power `T`: `Y` is large and `J` tiny. -/
theorem mix_ext {a x : ℝ} (a1 : 1 ≤ a) (fP : Fin64 P) (fG : Fin64 G) (fH : Fin64 H) (fC : Fin64 C) (Tp : 0 < T) (T1 : T ≤ 1 / 2 ^ 430)
    (P0 : 1 / 2 ^ 434 ≤ val P) (P1 : val P ≤ 1 / 2 ^ 429) (hG : |val G - jh| ≤ g) (g1 : g ≤ 1) (hj : |jh| ≤ bJ) (b1 : bJ ≤ 2 ^ 22)
    (hC : |val C| ≤ 2 ^ 170) (hq : |q| ≤ 1 / 2 ^ 200) (hH : |val H + q * jh - yh| ≤ h) (m0 : 0 < mJ) (m1 : mJ ≤ 2 ^ 20) (hm : mJ * h ≤ 1 / 10 ^ 7)
    (hy : 47 / 1000 ≤ mJ * -yh) (y1 : |yh| ≤ 2 ^ 23) (h1 : h ≤ 2 ^ 22) (eJ : jV a x = T * jh) (eY : T * yV a x = yh) :
    (Fin64 (P * G) ∧ |val (P * G)| ≤ 2 ^ 700) ∧ (Fin64 (H / P - P * G * C) ∧ |val (H / P - P * G * C)| ≤ 2 ^ 700) ∧
      Extreme a x (val (P * G)) (val (H / P - P * G * C)) := by
  have Pp : 0 < val P := lt_of_lt_of_le (by positivity) P0
  have G1 : |val G| ≤ 2 ^ 23 := by linarith only [abs_sub_abs_le_abs_sub (val G) jh, hG, hj, g1, b1]
  have PG : |val P * val G| ≤ 1 / 2 ^ 406 := by
    rw [abs_mul, abs_of_pos Pp]
    refine (mul_le_mul P1 G1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ 429 = 2 ^ 406 * 2 ^ 23 by rw [← pow_add]]; field_simp
  obtain ⟨f1, e1⟩ := mulA fP fG (PG.trans (le_trans (i2_le (Nat.zero_le 406)) (le_trans (by norm_num) (p2_le (Nat.zero_le 900)))))
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 406 := i2_le (by norm_num)
  have i4 : (1 : ℝ) / 2 ^ 400 = 64 * (1 / 2 ^ 406) := by rw [show (2 : ℝ) ^ 406 = 2 ^ 400 * 64 by rw [pow_add _ 400 6]; norm_num]; field_simp
  have w0 : (0 : ℝ) < 1 / 2 ^ 406 := by positivity
  have J1 : |val (P * G)| ≤ 1 / 2 ^ 400 := by
    have := abs_sub_abs_le_abs_sub (val (P * G)) (val P * val G)
    rw [i4]
    generalize (1 : ℝ) / 2 ^ 406 = w at *
    linarith only [this, e1, PG, i10, w0]
  generalize P * G = J at *
  have JC : |val J * val C| ≤ 1 := by
    rw [abs_mul]
    refine (mul_le_mul J1 hC (abs_nonneg _) (by positivity)).trans ?_
    rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact p2_le (by norm_num)
  obtain ⟨f2, e2⟩ := mulA f1 fC (JC.trans (one_le_pow₀ (by norm_num)))
  have e0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 10 := i2_le (by norm_num)
  have M1 : |val (J * C)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (J * C)) (val J * val C)
    norm_num [-abs_mul] at e0 e2; linarith only [this, e2, e0, JC]
  -- `H`
  have qj : |q * jh| ≤ 1 / 2 ^ 178 := by
    rw [abs_mul]
    refine (mul_le_mul hq (hj.trans b1) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ 200 = 2 ^ 178 * 2 ^ 22 by rw [← pow_add]]; field_simp
  have qj' : |q * jh| ≤ 1 / 2 ^ 60 := qj.trans (i2_le (by norm_num))
  have H0 : 4 / 100 ≤ mJ * -val H := by
    have a := mul_le_mul_of_nonneg_left (abs_le.1 hH).2 m0.le
    have b := mul_le_mul_of_nonneg_left (abs_le.1 qj').1 m0.le
    have c := mul_le_mul_of_nonneg_right m1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    norm_num at b c; linarith only [a, b, c, hy, hm]
  have H2 : 1 / 2 ^ 25 ≤ -val H := by
    have hp : 0 < -val H := by
      by_contra hn
      have := mul_nonneg m0.le (neg_nonneg.2 (not_lt.1 hn))
      linarith only [this, H0]
    have := H0.trans (mul_le_mul_of_nonneg_right m1 hp.le)
    norm_num at this ⊢; linarith only [this]
  have H3 : |val H| ≤ 2 ^ 24 := by
    have a := abs_add_three (val H + q * jh - yh) yh (-(q * jh))
    rw [show val H + q * jh - yh + yh + -(q * jh) = val H by ring, abs_neg] at a
    norm_num [-abs_mul] at qj' ⊢; linarith only [a, hH, y1, h1, qj']
  have iP : 1 / val P ≤ 2 ^ 434 := by
    rw [div_le_iff₀ Pp]; have := mul_le_mul_of_nonneg_left P0 (by positivity : (0 : ℝ) ≤ 2 ^ 434)
    rwa [mul_one_div_cancel (by positivity)] at this
  have iP' : 2 ^ 429 ≤ 1 / val P := by
    rw [le_div_iff₀ Pp]; have := mul_le_mul_of_nonneg_left P1 (by positivity : (0 : ℝ) ≤ 2 ^ 429)
    rwa [mul_one_div_cancel (by positivity)] at this
  have N1 : |val H / val P| ≤ 2 ^ 458 := by
    rw [abs_div, abs_of_pos Pp, div_eq_mul_one_div]
    exact (mul_le_mul H3 iP (by positivity) (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  have N0 : 2 ^ 404 ≤ -(val H / val P) := by
    rw [← neg_div, div_eq_mul_one_div]
    refine le_trans (le_of_eq ?_) (mul_le_mul H2 iP' (by positivity) (le_trans (by positivity) H2))
    rw [show (2 : ℝ) ^ 429 = 2 ^ 25 * 2 ^ 404 by rw [← pow_add]]; field_simp
  obtain ⟨f3, e3⟩ := divA fH fP Pp.ne' (N1.trans (p2_le (by norm_num)))
  have q4 : (2 : ℝ) ^ 404 = 1024 * 2 ^ 394 := by rw [pow_add _ 394 10]; ring
  have q5 : (1 : ℝ) ≤ 2 ^ 394 := one_le_pow₀ (by norm_num)
  have q6 : (2 : ℝ) ^ 458 = 2 ^ 64 * 2 ^ 394 := by rw [← pow_add]
  have q7 : (2 : ℝ) ^ 459 = 2 ^ 65 * 2 ^ 394 := by rw [← pow_add]
  have q8 : (2 : ℝ) ^ 460 = 2 ^ 66 * 2 ^ 394 := by rw [← pow_add]
  obtain ⟨n1, n2⟩ := abs_le.1 N1
  have N2 : |val (H / P)| ≤ 2 ^ 459 ∧ 2 ^ 403 ≤ -val (H / P) := by
    have q9 : (2 : ℝ) ^ 403 = 512 * 2 ^ 394 := by rw [pow_add _ 394 9]; ring
    rw [abs_of_neg (by linarith only [N0, (by positivity : (0 : ℝ) < 2 ^ 404)] : val H / val P < 0)] at e3
    obtain ⟨x1, x2⟩ := abs_le.1 e3
    rw [q7, q9]; rw [q6] at n1 n2; rw [q4] at N0
    generalize (2 : ℝ) ^ 394 = z at *
    norm_num at x1 x2 e0 n1 n2 ⊢
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith only [x1, x2, e0, n1, n2, N0, q5]
  obtain ⟨m3, m4⟩ := abs_le.1 M1
  have D1 : |val (H / P) - val (J * C)| ≤ 2 ^ 460 := by
    refine (abs_sub _ _).trans ?_
    have := N2.1
    rw [q7] at this; rw [q8]
    generalize (2 : ℝ) ^ 394 = z at *
    norm_num at this ⊢; linarith only [this, M1, q5]
  obtain ⟨f4, e4⟩ := subA f3 f2 (D1.trans (p2_le (by norm_num)))
  have D2 : |val (H / P - J * C)| ≤ 2 ^ 461 ∧ 2 ^ 400 ≤ -val (H / P - J * C) := by
    have q9 : (2 : ℝ) ^ 403 = 512 * 2 ^ 394 := by rw [pow_add _ 394 9]; ring
    have q10 : (2 : ℝ) ^ 400 = 64 * 2 ^ 394 := by rw [pow_add _ 394 6]; ring
    have q11 : (2 : ℝ) ^ 461 = 2 ^ 67 * 2 ^ 394 := by rw [← pow_add]
    have N3 := N2.2
    have dn : val (H / P) - val (J * C) < 0 := by
      rw [q9] at N3
      generalize (2 : ℝ) ^ 394 = z at *
      linarith only [N3, m3, q5]
    rw [abs_of_neg dn] at e4 D1
    obtain ⟨x1, x2⟩ := abs_le.1 e4
    rw [q9] at N3; rw [q8] at D1; rw [q10, q11]
    generalize (2 : ℝ) ^ 394 = z at *
    norm_num at x1 x2 e0 D1 ⊢
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith only [x1, x2, e0, D1, N3, q5, m3, m4]
  refine ⟨⟨f1, J1.trans ((i2_le (Nat.zero_le _)).trans (le_trans (by norm_num) (p2_le (Nat.zero_le 700))))⟩, ⟨f4, D2.1.trans (p2_le (by norm_num))⟩, a1,
    J1.trans (i2_le (by norm_num)), ?_, (p2_le (by norm_num)).trans D2.2, ?_⟩
  · rw [eJ, abs_mul, abs_of_pos Tp]
    refine (mul_le_mul T1 (hj.trans b1) (abs_nonneg _) (by positivity)).trans ?_
    rw [show (2 : ℝ) ^ 430 = 2 ^ 408 * 2 ^ 22 by rw [← pow_add], show 1 / ((2 : ℝ) ^ 408 * 2 ^ 22) * 2 ^ 22 = 1 / 2 ^ 408 by field_simp]
    exact i2_le (by norm_num)
  · have yp : 1 / 2 ^ 25 ≤ -yh := by
      have hp : 0 < -yh := by
        by_contra hn
        have := mul_nonneg m0.le (neg_nonneg.2 (not_lt.1 hn))
        linarith only [this, hy]
      have := hy.trans (mul_le_mul_of_nonneg_right m1 hp.le)
      norm_num at this ⊢; linarith only [this]
    have e : -yV a x = 1 / T * -yh := by rw [← eY]; field_simp
    have iT : 2 ^ 430 ≤ 1 / T := by
      rw [le_div_iff₀ Tp]; have := mul_le_mul_of_nonneg_left T1 (by positivity : (0 : ℝ) ≤ 2 ^ 430)
      rwa [mul_one_div_cancel (by positivity)] at this
    rw [e]
    refine le_trans ?_ (mul_le_mul iT yp (by positivity) (by positivity))
    rw [show (2 : ℝ) ^ 430 = 2 ^ 405 * 2 ^ 25 by rw [← pow_add], mul_one_div, mul_div_cancel_right₀ _ (by positivity)]; exact p2_le (by norm_num)

end Mathri.Special.BesselJV.F32
