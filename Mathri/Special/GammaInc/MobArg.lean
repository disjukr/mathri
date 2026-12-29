/-
The argument of the series and of the fraction: `y = (Q₀·x + Q₁·a)/(Q₂·x + Q₃·a)`, a Möbius map of `x/a`, from rounded coefficients
(`mArg`), its error (`mArg_near`) and its last place (`mArg_grid`).
-/
module

public import Mathri.Special.GammaInc.Quot
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `u·v + w`, fused or not. -/
def fmaB (b : Bool) (u v w : Binary64) : Binary64 := if b then ExecFloat.Binary.fma u v w else u * v + w

def mArg (b : Bool) (q0 q1 q2 q3 x a : Binary64) : Binary64 := fmaB b q0 x (q1 * a) / fmaB b q2 x (q3 * a)

/-- A coefficient `q` for `Q`, within `r·2^-53`; `e = 0` if its products are exact. -/
structure Cf (q : Binary64) (Q r e : ℝ) : Prop where
  fin : Fin64 q
  le : |Q| ≤ 12
  r0 : 0 ≤ r
  r1 : r ≤ 2
  near : |val q - Q| ≤ r / 2 ^ 53 * |Q|
  ex : e = 1 ∨ e = 0 ∧ (val q = 0 ∨ ∃ k : ℤ, -4 ≤ k ∧ (val q = 2 ^ k ∨ val q = -2 ^ k))

/-- A coefficient `q` for `Q` and its product with `z`, which is exact for `e = 0`. -/
structure CfA (q z : Binary64) (Q r e : ℝ) : Prop where
  fin : Fin64 q
  le : |Q| ≤ 12
  r0 : 0 ≤ r
  r1 : r ≤ 2
  near : |val q - Q| ≤ r / 2 ^ 53 * |Q|
  ex : e = 1 ∨ e = 0 ∧ OnGrid (val q * val z)

/-- A binary64 number times a power of two, exact where the result is normal. -/
private theorem scale_exact {R : ℝ} (g : OnGrid R) (k : ℤ) (h : 1 / 2 ^ 1022 ≤ |R * 2 ^ k|) : OnGrid (R * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := g
  have p : (2 : ℝ) ^ e * 2 ^ k = 2 ^ (e + k) := (zpow_add₀ (by norm_num) e k).symm
  refine ⟨m, e + k, by rw [mul_assoc, p], hm, ?_⟩
  by_contra hc
  have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have z : (2 : ℝ) ^ (e + k) ≤ 1 / 2 ^ 1075 := by
    refine (zpow_le_zpow_right₀ one_le_two (by omega : e + k ≤ -1075)).trans (le_of_eq ?_)
    rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [mul_assoc, p, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))] at h
  have := mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (e + k))
  have := mul_le_mul_of_nonneg_left z (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have n : (2 : ℝ) ^ 53 * (1 / 2 ^ 1075) = 1 / 2 ^ 1022 := by norm_num
  linarith only [this, ‹|(m : ℝ)| * 2 ^ (e + k) < _›, h, n]

private theorem CfA.up {q z : Binary64} {Q r e : ℝ} (h : CfA q z Q r e) : |val q| ≤ (1 + 1 / 2 ^ 52) * |Q| := by
  have a := abs_le_of_sub h.near
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h.r1 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) (abs_nonneg Q)
  have n : (2 : ℝ) / 2 ^ 53 = 1 / 2 ^ 52 := by norm_num
  rw [n] at this; linarith only [a, this]

theorem Cf.at {q z : Binary64} {Q r e : ℝ} (h : Cf q Q r e) (fz : Fin64 z) (z0 : 1 / 2 ^ 600 ≤ val z) : CfA q z Q r e := by
  have zp : 0 < val z := lt_of_lt_of_le (by positivity) z0
  refine ⟨h.fin, h.le, h.r0, h.r1, h.near, ?_⟩
  rcases h.ex with e1 | ⟨e0, hq⟩
  · exact .inl e1
  · refine .inr ⟨e0, ?_⟩
    rcases hq with h | ⟨k, k4, h⟩
    · rw [h, zero_mul]; simpa using onGrid_int 0 (by norm_num)
    · have c : (1 : ℝ) / 2 ^ 1022 ≤ |val z * 2 ^ k| := by
        rw [abs_of_pos (by positivity)]
        have := mul_le_mul z0 (zpow_le_zpow_right₀ one_le_two k4) (by positivity) zp.le
        exact le_trans (by norm_num) this
      rcases h with h | h
      · rw [h, mul_comm]; exact scale_exact (onGrid_val fz) k c
      · rw [h, neg_mul, mul_comm]; obtain ⟨m, e, g1, g2, g3⟩ := scale_exact (onGrid_val fz) k c
        exact ⟨-m, e, by push_cast; linarith only [g1], by rwa [abs_neg], g3⟩

theorem Cf.at' {q z : Binary64} {Q r e : ℝ} (h : Cf q Q r e) (fz : Fin64 z) (z0 : 1 / 2 ^ 600 ≤ val z ∨ e = 1) : CfA q z Q r e :=
  z0.elim (h.at fz) fun e1 => ⟨h.fin, h.le, h.r0, h.r1, h.near, .inl e1⟩

/-- The factor 1. -/
theorem Cf.one {q z : Binary64} {Q r e : ℝ} (h : Cf q Q r e) (hz : val z = 1) : CfA q z Q r 0 :=
  ⟨h.fin, h.le, h.r0, h.r1, h.near, .inr ⟨rfl, by rw [hz, mul_one]; exact onGrid_val h.fin⟩⟩

/-- A term `Q·z`, its product rounded or not. -/
private theorem CfA.term {q z : Binary64} {Q r e : ℝ} (h : CfA q z Q r e) (fz : Fin64 z) (zp : 0 < val z) (z1 : val z ≤ 2 ^ 600) :
    Fin64 (q * z) ∧ |val (q * z) - Q * val z| ≤ (r + e + 1 / 1000) / 2 ^ 53 * (|Q| * val z) + 1 / 2 ^ 1000 ∧
      |val q * val z - Q * val z| ≤ (r + e + 1 / 1000) / 2 ^ 53 * (|Q| * val z) + 1 / 2 ^ 1000 := by
  have u := h.up
  have Qz : 0 ≤ |Q| * val z := by positivity
  have b : |val q * val z| ≤ (1 + 1 / 2 ^ 52) * (|Q| * val z) := by
    rw [abs_mul, abs_of_pos zp, ← mul_assoc]; exact mul_le_mul_of_nonneg_right u zp.le
  have b2 : |Q| * val z ≤ 12 * 2 ^ 600 := mul_le_mul h.le z1 zp.le (by norm_num)
  have e0 : |val q * val z - Q * val z| ≤ r / 2 ^ 53 * (|Q| * val z) := by
    rw [← sub_mul, abs_mul, abs_of_pos zp, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.near zp.le
  obtain ⟨f, v, k⟩ := op_mul h.fin fz (b.trans ((mul_le_mul_of_nonneg_left b2 (by positivity)).trans (by norm_num)))
  have ee : 0 ≤ e := by rcases h.ex with h | h <;> [(rw [h]; norm_num); rw [h.1]]
  have w : r / 2 ^ 53 * (|Q| * val z) ≤ (r + e + 1 / 1000) / 2 ^ 53 * (|Q| * val z) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [ee]) (by positivity)) Qz
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  refine ⟨f, ?_, by linarith only [e0, w, t0]⟩
  rcases h.ex with rfl | ⟨rfl, hq⟩
  · have t := abs_sub_le (val (q * z)) (val q * val z) (Q * val z)
    have m := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 52) ≤ (1 + 1 / 1000) / 2 ^ 53) Qz
    have s : (r + 1 + 1 / 1000) / 2 ^ 53 = r / 2 ^ 53 + (1 + 1 / 1000) / 2 ^ 53 := by ring
    rw [s, add_mul]; linarith only [t, m, n, k, e0]
  · rw [v, roundAt_of_onGrid hq]; linarith only [e0, w, t0]

/-- The numerator or the denominator. -/
private theorem side (b : Bool) {q0 q1 x a : Binary64} {Q0 Q1 r0 r1 e0 e1 A : ℝ} (h0 : CfA q0 x Q0 r0 e0) (h1 : CfA q1 a Q1 r1 e1) (fx : Fin64 x) (fa : Fin64 a)
    (xp : 0 < val x) (x1 : val x ≤ 2 ^ 600) (a0 : 1 / 2 ^ 600 ≤ val a) (a1 : val a ≤ 2 ^ 600)
    (hA : (r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + e1 + 1 / 1000) * (|Q1| * val a) ≤ A) :
    ∃ T0 : ℝ, (T0 = val q0 * val x ∨ T0 = val (q0 * x) ∧ Fin64 (q0 * x)) ∧ Fin64 (fmaB b q0 x (q1 * a)) ∧
      |T0 + val (q1 * a) - (Q0 * val x + Q1 * val a)| ≤ A / 2 ^ 53 + 2 / 2 ^ 1000 ∧
      |val (fmaB b q0 x (q1 * a)) - (T0 + val (q1 * a))| ≤ 1 / 2 ^ 53 * |T0 + val (q1 * a)| + 1 / 2 ^ 1000 ∧ Fin64 (q1 * a) ∧
      val (fmaB b q0 x (q1 * a)) = Model.roundAt fmt (T0 + val (q1 * a)) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f0, k0, k0'⟩ := h0.term fx xp x1
  obtain ⟨f1, k1, -⟩ := h1.term fa ap a1
  have e' : ∀ {e : ℝ} {q}, (e = 1 ∨ e = 0 ∧ q) → 0 ≤ e ∧ e ≤ 1 := fun h => by rcases h with h | h <;> [rw [h]; rw [h.1]] <;> norm_num
  have near : ∀ T0 : ℝ, |T0 - Q0 * val x| ≤ (r0 + e0 + 1 / 1000) / 2 ^ 53 * (|Q0| * val x) + 1 / 2 ^ 1000 →
      |T0 + val (q1 * a) - (Q0 * val x + Q1 * val a)| ≤ A / 2 ^ 53 + 2 / 2 ^ 1000 := fun T0 h => by
    have t := abs_add_le (T0 - Q0 * val x) (val (q1 * a) - Q1 * val a)
    rw [show T0 - Q0 * val x + (val (q1 * a) - Q1 * val a) = T0 + val (q1 * a) - (Q0 * val x + Q1 * val a) by ring] at t
    have := div_le_div_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    have s : ((r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + e1 + 1 / 1000) * (|Q1| * val a)) / 2 ^ 53 =
      (r0 + e0 + 1 / 1000) / 2 ^ 53 * (|Q0| * val x) + (r1 + e1 + 1 / 1000) / 2 ^ 53 * (|Q1| * val a) := by ring
    rw [s] at this; linarith only [t, h, k1, this]
  have big : ∀ T0 : ℝ, |T0 - Q0 * val x| ≤ (r0 + e0 + 1 / 1000) / 2 ^ 53 * (|Q0| * val x) + 1 / 2 ^ 1000 → |T0 + val (q1 * a)| ≤ 2 ^ 900 := fun T0 h => by
    have t := abs_add_le T0 (val (q1 * a))
    have u0 := abs_le_of_sub h
    have u1 := abs_le_of_sub k1
    have b0 : |Q0| * val x ≤ 12 * 2 ^ 600 := mul_le_mul h0.le x1 xp.le (by norm_num)
    have b1 : |Q1| * val a ≤ 12 * 2 ^ 600 := mul_le_mul h1.le a1 ap.le (by norm_num)
    have c0 := mul_le_mul (show (r0 + e0 + 1 / 1000) / 2 ^ 53 ≤ 1 by rw [div_le_one (by positivity)]; norm_num; linarith only [h0.r1, (e' h0.ex).2]) b0 (by positivity) (by norm_num)
    have c1 := mul_le_mul (show (r1 + e1 + 1 / 1000) / 2 ^ 53 ≤ 1 by rw [div_le_one (by positivity)]; norm_num; linarith only [h1.r1, (e' h1.ex).2]) b1 (by positivity) (by norm_num)
    rw [abs_mul, abs_of_pos xp] at u0
    rw [abs_mul, abs_of_pos ap] at u1
    have n : (4 : ℝ) * (12 * 2 ^ 600) + 2 * (1 / 2 ^ 1000) ≤ 2 ^ 900 := by norm_num
    linarith only [t, u0, u1, b0, b1, c0, c1, n]
  unfold fmaB
  cases b
  · obtain ⟨f, v, k⟩ := op_add f0 f1 ((big _ k0).trans (pow_le_pow_right₀ one_le_two (by norm_num)))
    exact ⟨val (q0 * x), .inr ⟨rfl, f0⟩, f, near _ k0, k, f1, v⟩
  · have f := fma_fin h0.fin fx f1 (((big _ k0').trans (pow_le_pow_right₀ one_le_two (by norm_num))).trans big900)
    have k := rerr (val q0 * val x + val (q1 * a))
    rw [← fma_val f] at k
    exact ⟨val q0 * val x, .inl rfl, f, near _ k0', k, f1, fma_val f⟩

/-- **The error of `y`.** `κ` for the coefficients and their products, `3·Y₀` for the two sums and the quotient. -/
theorem mArg_near' (b : Bool) {q0 q1 q2 q3 x a : Binary64} {Q0 Q1 Q2 Q3 r0 r1 r2 r3 e0 e1 e2 e3 A B κ Y0 : ℝ} (h0 : CfA q0 x Q0 r0 e0) (h1 : CfA q1 a Q1 r1 e1)
    (h2 : CfA q2 x Q2 r2 e2) (h3 : CfA q3 a Q3 r3 e3) (fx : Fin64 x) (fa : Fin64 a) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 600) (a0 : 1 / 2 ^ 600 ≤ val a) (a1 : val a ≤ 2 ^ 600)
    (hA : (r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + e1 + 1 / 1000) * (|Q1| * val a) ≤ A)
    (hB : (r2 + e2 + 1 / 1000) * (|Q2| * val x) + (r3 + e3 + 1 / 1000) * (|Q3| * val a) ≤ B) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    {D Y : ℝ} (hD : D = Q2 * val x + Q3 * val a) (hD1 : val a / 16 ≤ D) (hκ : A + B ≤ κ * D) (κ4 : κ ≤ 8) (hY : Y = (Q0 * val x + Q1 * val a) / D) (Y1 : |Y| ≤ Y0) (Y2 : Y0 ≤ 1) :
    Fin64 (mArg b q0 q1 q2 q3 x a) ∧ |val (mArg b q0 q1 q2 q3 x a) - Y| ≤ (κ + 3 * Y0 + 1 / 100) / 2 ^ 53 := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have D0 : 0 < D := by linarith only [hD1, ap]
  have D1 : (1 : ℝ) / 2 ^ 700 ≤ D := by
    have n : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 600 / 16 := by norm_num
    linarith only [n, hD1, a0]
  obtain ⟨T0, -, fN, n1, n2, -, -⟩ := side b h0 h1 fx fa x0 x1 a0 a1 hA
  obtain ⟨T2, -, fD, d1, d2, -, -⟩ := side b h2 h3 fx fa x0 x1 a0 a1 hB
  unfold mArg
  generalize fmaB b q0 x (q1 * a) = N at *
  generalize fmaB b q2 x (q3 * a) = M at *
  generalize T0 + val (q1 * a) = t0 at *
  generalize T2 + val (q3 * a) = t2 at *
  have eN : Q0 * val x + Q1 * val a = Y * D := by rw [hY]; field_simp
  rw [eN] at n1
  rw [← hD] at d1
  have Y00 : 0 ≤ Y0 := (abs_nonneg _).trans Y1
  have κ0 : 0 ≤ κ := by
    by_contra h; have := mul_neg_of_neg_of_pos (not_le.1 h) D0; linarith only [this, hκ, A0, B0]
  have AD : A ≤ 8 * D := by have := mul_le_mul_of_nonneg_right κ4 D0.le; linarith only [this, hκ, B0]
  have BD : B ≤ 8 * D := by have := mul_le_mul_of_nonneg_right κ4 D0.le; linarith only [this, hκ, A0]
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 * D := le_trans (by norm_num) (mul_le_mul_of_nonneg_left D1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300))
  -- the two sums
  have N1 : |val N - Y * D| ≤ (A + Y0 * D + 1 / 2 ^ 40 * D) / 2 ^ 53 := by
    have t := abs_sub_le (val N) t0 (Y * D)
    have a := abs_le_of_sub n1
    rw [abs_mul, abs_of_pos D0] at a
    have b := mul_le_mul_of_nonneg_right Y1 D0.le
    have n : (8 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53) + (4 + 2 / 2 ^ 53) * (1 / 2 ^ 300) ≤ 1 / 2 ^ 40 / 2 ^ 53 := by norm_num
    have m := mul_le_mul_of_nonneg_right n D0.le
    have s : (A + Y0 * D + 1 / 2 ^ 40 * D) / 2 ^ 53 = A / 2 ^ 53 + 1 / 2 ^ 53 * (Y0 * D) + 1 / 2 ^ 40 / 2 ^ 53 * D := by ring
    rw [s]
    linarith only [t, a, b, m, n1, n2, tn, AD]
  have M1 : |val M - D| ≤ (B + D + 1 / 2 ^ 40 * D) / 2 ^ 53 := by
    have t := abs_sub_le (val M) t2 D
    have a := abs_le_of_sub d1
    rw [abs_of_pos D0] at a
    have n : (8 : ℝ) / 2 ^ 53 * (1 / 2 ^ 53) + (4 + 2 / 2 ^ 53) * (1 / 2 ^ 300) ≤ 1 / 2 ^ 40 / 2 ^ 53 := by norm_num
    have m := mul_le_mul_of_nonneg_right n D0.le
    have s : (B + D + 1 / 2 ^ 40 * D) / 2 ^ 53 = B / 2 ^ 53 + 1 / 2 ^ 53 * D + 1 / 2 ^ 40 / 2 ^ 53 * D := by ring
    rw [s]
    linarith only [t, a, m, d1, d2, tn, BD]
  have M2 : (1 - 1 / 2 ^ 49) * D ≤ val M := by
    have := (abs_le.1 M1).1
    have s : (B + D + 1 / 2 ^ 40 * D) / 2 ^ 53 ≤ (8 + 1 + 1 / 2 ^ 40) / 2 ^ 53 * D := by
      rw [div_mul_eq_mul_div (8 + 1 + 1 / 2 ^ 40 : ℝ)]; exact div_le_div_of_nonneg_right (by linarith only [BD]) (by positivity)
    have n := mul_le_mul_of_nonneg_right (by norm_num : ((8 : ℝ) + 1 + 1 / 2 ^ 40) / 2 ^ 53 ≤ 1 / 2 ^ 49) D0.le
    linarith only [this, s, n]
  have M0 : 0 < val M := lt_of_lt_of_le (mul_pos (by norm_num) D0) M2
  -- the quotient
  have q1' : |val N / val M - Y| ≤ (κ + 2 * Y0 + 1 / 2 ^ 38) / 2 ^ 53 := by
    have e : val N / val M - Y = (val N - Y * D - Y * (val M - D)) / val M := by field_simp; ring
    rw [e, abs_div, abs_of_pos M0, div_le_iff₀ M0]
    have t := abs_sub (val N - Y * D) (Y * (val M - D))
    rw [abs_mul] at t
    have m := mul_le_mul Y1 M1 (abs_nonneg _) Y00
    have k1 : Y0 * B ≤ B := mul_le_of_le_one_left B0 Y2
    have k2 : Y0 * (1 / 2 ^ 40 * D) ≤ 1 / 2 ^ 40 * D := mul_le_of_le_one_left (by positivity) Y2
    have k3 : (A + Y0 * D + 1 / 2 ^ 40 * D) / 2 ^ 53 + Y0 * ((B + D + 1 / 2 ^ 40 * D) / 2 ^ 53) ≤ (κ * D + 2 * Y0 * D + 1 / 2 ^ 39 * D) / 2 ^ 53 := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by linarith only [k1, k2, hκ]) (by positivity)
    refine (t.trans (add_le_add N1 m)).trans (k3.trans ?_)
    have k4 := mul_le_mul_of_nonneg_left M2 (show 0 ≤ (κ + 2 * Y0 + 1 / 2 ^ 38) / 2 ^ 53 by positivity)
    refine le_trans ?_ k4
    have k5 := mul_le_mul_of_nonneg_right (show (κ + 2 * Y0 + 1 / 2 ^ 39) / 2 ^ 53 ≤ (κ + 2 * Y0 + 1 / 2 ^ 38) / 2 ^ 53 * (1 - 1 / 2 ^ 49) by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith only [κ4, Y2]) (by positivity)) D0.le
    linarith only [k5]
  have q2' : |val N / val M| ≤ Y0 + 1 / 2 ^ 49 := by
    have := abs_le_of_sub q1'
    have n : (κ + 2 * Y0 + 1 / 2 ^ 38) / 2 ^ 53 ≤ (8 + 2 + 1 / 2 ^ 38) / 2 ^ 53 := div_le_div_of_nonneg_right (by linarith only [κ4, Y2]) (by positivity)
    have m : ((8 : ℝ) + 2 + 1 / 2 ^ 38) / 2 ^ 53 ≤ 1 / 2 ^ 49 := by norm_num
    linarith only [this, n, m, Y1]
  have two : Y0 + 1 / 2 ^ 49 ≤ 2 := by
    have : (1 : ℝ) / 2 ^ 49 ≤ 1 := by norm_num
    linarith only [Y2, this]
  have f := div_fin fN fD M0.ne' ((q2'.trans two).trans (le_trans (by norm_num) big900))
  refine ⟨f, ?_⟩
  have k := rerr (val N / val M)
  rw [← div_val fD f] at k
  have t := abs_sub_le (val (N / M)) (val N / val M) Y
  have m := mul_le_mul_of_nonneg_left q2' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have s : (κ + 3 * Y0 + 1 / 100) / 2 ^ 53 = (κ + 2 * Y0 + 1 / 2 ^ 38) / 2 ^ 53 + 1 / 2 ^ 53 * Y0 + (1 / 100 - 1 / 2 ^ 38) / 2 ^ 53 := by ring
  have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 49) + 1 / 2 ^ 1000 ≤ (1 / 100 - 1 / 2 ^ 38) / 2 ^ 53 := by norm_num
  rw [s]; linarith only [t, k, m, q1', n]

/-- A product of a number of at least `2^E` and one of at least `2^F` is a multiple of `2^(E + F - 104)`. -/
private theorem prod_grid {u v : ℝ} (gu : OnGrid u) (gv : OnGrid v) {E F : ℤ} (hu : (2 : ℝ) ^ E ≤ |u|) (hv : (2 : ℝ) ^ F ≤ |v|) :
    ∃ n : ℤ, u * v = n * 2 ^ (E + F - 104) := by
  obtain ⟨m, hm⟩ := exists_int_of_le gu E hu
  obtain ⟨n, hn⟩ := exists_int_of_le gv F hv
  refine ⟨m * n, ?_⟩
  rw [hm, hn, show E + F - 104 = (E - 52) + (F - 52) by ring, zpow_add₀ (by norm_num)]; push_cast; ring

theorem mArg_near (b : Bool) {q0 q1 q2 q3 x a : Binary64} {Q0 Q1 Q2 Q3 r0 r1 r2 r3 e0 e1 e2 e3 A B κ Y0 : ℝ} (h0 : Cf q0 Q0 r0 e0) (h1 : Cf q1 Q1 r1 e1)
    (h2 : Cf q2 Q2 r2 e2) (h3 : Cf q3 Q3 r3 e3) (fx : Fin64 x) (fa : Fin64 a) (x0 : 0 < val x) (hx : 1 / 2 ^ 600 ≤ val x ∨ e0 = 1 ∧ e2 = 1) (x1 : val x ≤ 2 ^ 600) (a0 : 1 / 2 ^ 600 ≤ val a) (a1 : val a ≤ 2 ^ 600)
    (hA : (r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + e1 + 1 / 1000) * (|Q1| * val a) ≤ A)
    (hB : (r2 + e2 + 1 / 1000) * (|Q2| * val x) + (r3 + e3 + 1 / 1000) * (|Q3| * val a) ≤ B) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    {D Y : ℝ} (hD : D = Q2 * val x + Q3 * val a) (hD1 : val a / 16 ≤ D) (hκ : A + B ≤ κ * D) (κ4 : κ ≤ 8) (hY : Y = (Q0 * val x + Q1 * val a) / D) (Y1 : |Y| ≤ Y0) (Y2 : Y0 ≤ 1) :
    Fin64 (mArg b q0 q1 q2 q3 x a) ∧ |val (mArg b q0 q1 q2 q3 x a) - Y| ≤ (κ + 3 * Y0 + 1 / 100) / 2 ^ 53 :=
  mArg_near' b (h0.at' fx (hx.imp_right And.left)) (h1.at fa a0) (h2.at' fx (hx.imp_right And.right)) (h3.at fa a0) fx fa x0 x1 a0 a1 hA hB A0 B0 hD hD1 hκ κ4 hY Y1 Y2

/-- **`y` is a multiple of `2^-200`.** -/
theorem mArg_grid (b : Bool) {q0 q1 q2 q3 x a : Binary64} {Q0 Q1 Q2 Q3 r0 r1 r2 r3 e0 e1 e2 e3 : ℝ} (h0 : Cf q0 Q0 r0 e0) (h1 : Cf q1 Q1 r1 e1)
    (h2 : Cf q2 Q2 r2 e2) (h3 : Cf q3 Q3 r3 e3) (fx : Fin64 x) (fa : Fin64 a) (x0 : 0 < val x) (_hx : 1 / 2 ^ 600 ≤ val x ∨ e0 = 1 ∧ e2 = 1) (x1 : val x ≤ 2 ^ 600) (a0 : 1 ≤ val a) (a1 : val a ≤ 2 ^ 600)
    (l0 : 1 / 16 ≤ |Q0|) (l1 : 1 / 16 ≤ |Q1|) {D Y : ℝ} (hD : D = Q2 * val x + Q3 * val a) (hD1 : val a / 16 ≤ D) (hY : Y = (Q0 * val x + Q1 * val a) / D) (_Y1 : |Y| ≤ 1)
    (fy : Fin64 (mArg b q0 q1 q2 q3 x a)) (hy : |val (mArg b q0 q1 q2 q3 x a) - Y| ≤ 12 / 2 ^ 53) : ∃ j : ℤ, val (mArg b q0 q1 q2 q3 x a) * 2 ^ 200 = j := by
  have ap : 0 < val a := by linarith only [a0]
  have xp := x0
  have D0 : 0 < D := by linarith only [hD1, ap]
  have a0' : (1 : ℝ) / 2 ^ 600 ≤ val a := le_trans (by norm_num) a0
  rcases le_or_gt (1 / 1000) |Y| with hY1 | hY1
  · have t := abs_sub_abs_le_abs_sub Y (val (mArg b q0 q1 q2 q3 x a))
    rw [abs_sub_comm] at t
    have n : (12 : ℝ) / 2 ^ 53 ≤ 1 / 2000 := by norm_num
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fy) (-11) (by
      rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 by norm_num]; linarith only [t, n, hy, hY1])
    exact ⟨m * 2 ^ 137, by rw [hm, show (2 : ℝ) ^ ((-11 : ℤ) - 52) = 1 / 2 ^ 63 by norm_num]; push_cast; ring⟩
  -- `x` and `a` are of a size
  have D2 : D ≤ 12 * (val x + val a) := by
    have a2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2.le) xp.le
    have a3 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3.le) ap.le
    linarith only [a2, a3, hD]
  have hN : |Q0 * val x + Q1 * val a| ≤ 12 / 1000 * (val x + val a) := by
    have e : Q0 * val x + Q1 * val a = Y * D := by rw [hY]; field_simp
    rw [e, abs_mul, abs_of_pos D0]
    have := mul_le_mul_of_nonneg_right hY1.le D0.le; linarith only [this, D2]
  have s0 := abs_sub_abs_le_abs_sub (Q0 * val x) (-(Q1 * val a))
  have s1 := abs_sub_abs_le_abs_sub (Q1 * val a) (-(Q0 * val x))
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos xp, abs_of_pos ap] at s0 s1
  rw [add_comm (Q1 * val a)] at s1
  have L0 := mul_le_mul_of_nonneg_right l0 xp.le
  have L1 := mul_le_mul_of_nonneg_right l1 ap.le
  have M0 := mul_le_mul_of_nonneg_right h0.le xp.le
  have M1 := mul_le_mul_of_nonneg_right h1.le ap.le
  have xa : val x ≤ 239 * val a := by linarith only [s0, hN, L0, M1, ap]
  have ax : val a ≤ 239 * val x := by linarith only [s1, hN, L1, M0, xp]
  have hx' : 1 / 2 ^ 600 ≤ val x := by linarith only [ax, a0, (by norm_num : (1 : ℝ) / 2 ^ 600 ≤ 1 / 239)]
  obtain ⟨T0, hT, fN, -, n2, f1, vN⟩ := side b (h0.at fx hx') (h1.at fa a0') fx fa x0 x1 a0' a1 le_rfl
  obtain ⟨T2, -, fD, d1, d2, -, -⟩ := side b (h2.at fx hx') (h3.at fa a0') fx fa x0 x1 a0' a1 le_rfl
  obtain ⟨-, k1, -⟩ := (h1.at fa a0').term fa ap a1
  obtain ⟨-, k0, k0'⟩ := (h0.at fx hx').term fx x0 x1
  have e01 : ∀ {e : ℝ} {q}, (e = 1 ∨ e = 0 ∧ q) → 0 ≤ e ∧ e ≤ 1 := fun h => by rcases h with h | h <;> [rw [h]; rw [h.1]] <;> norm_num
  have small : ∀ {q : Binary64} {Q r e : ℝ}, Cf q Q r e → (r + e + 1 / 1000) / 2 ^ 53 ≤ 1 / 2 ^ 51 := fun {q Q r e} h => by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right (show r + e + 1 / 1000 ≤ 4 by linarith only [h.r1, (e01 h.ex).2]) (by positivity : (0 : ℝ) ≤ 2 ^ 51)
    linarith only [this]
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 * val a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300))
  have n51 : (1 : ℝ) / 2 ^ 51 ≤ 1 / 1000 := by norm_num
  have n300 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 100000 := by norm_num
  have t300 := mul_le_mul_of_nonneg_right n300 ap.le
  have low : ∀ {v Q z r : ℝ}, |v - Q * z| ≤ r * (|Q| * z) + 1 / 2 ^ 1000 → r ≤ 1 / 2 ^ 51 → 0 < z → 1 / 16 * z ≤ |Q| * z → val a ≤ 239 * z → z / 17 ≤ |v| := by
    intro v Q z r h hr z0 hQ haz
    have t := abs_sub_abs_le_abs_sub (Q * z) v
    rw [abs_sub_comm, abs_mul, abs_of_pos z0] at t
    have := mul_le_mul_of_nonneg_right (hr.trans n51) (by positivity : 0 ≤ |Q| * z)
    linarith only [t, h, this, tn, t300, hQ, haz, z0]
  have p1 := low k1 (small h1) ap (by linarith only [L1]) (by linarith only [ap])
  obtain ⟨e, ge, le⟩ := exists_nat_pow_near a0 (one_lt_two : (1 : ℝ) < 2)
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have zp : ∀ k : ℤ, (2 : ℝ) ^ ((e : ℤ) + k) = 2 ^ e * 2 ^ k := fun k => by rw [zpow_add₀ (by norm_num), zpow_natCast]
  obtain ⟨n1, hn1⟩ := exists_int_of_le (onGrid_val f1) ((e : ℤ) + -5) (by rw [zp, show (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 by norm_num]; linarith only [p1, ge, E0])
  obtain ⟨n0, hn0⟩ : ∃ n : ℤ, T0 = n * (2 ^ e * (1 / 2 ^ 117)) := by
    rcases hT with rfl | ⟨rfl, f0⟩
    · have q0' : 1 / 32 ≤ |val q0| := by
        have t := abs_sub_abs_le_abs_sub Q0 (val q0)
        rw [abs_sub_comm] at t
        have := mul_le_mul (div_le_div_of_nonneg_right h0.r1 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) h0.le (abs_nonneg _) (by positivity)
        have n : (2 : ℝ) / 2 ^ 53 * 12 ≤ 1 / 1000 := by norm_num
        linarith only [t, this, n, l0, h0.near]
      obtain ⟨n, hn⟩ := prod_grid (onGrid_val h0.fin) (onGrid_val fx) (E := -5) (F := (e : ℤ) + -8) (by rw [show (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 by norm_num]; exact q0') (by
        rw [zp, abs_of_pos xp, show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num]; linarith only [ax, ge, E0])
      exact ⟨n, by rw [hn, show (-5 : ℤ) + (e + -8) - 104 = e + -117 by ring, zp, show (2 : ℝ) ^ (-117 : ℤ) = 1 / 2 ^ 117 by norm_num]⟩
    · have p0 := low k0 (small h0) xp (by linarith only [L0]) ax
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val f0) ((e : ℤ) + -13) (by rw [zp, show (2 : ℝ) ^ (-13 : ℤ) = 1 / 8192 by norm_num]; linarith only [p0, ax, ge, E0])
      exact ⟨n * 2 ^ 52, by rw [hn, show (e : ℤ) + -13 - 52 = e + -65 by ring, zp, show (2 : ℝ) ^ (-65 : ℤ) = 2 ^ 52 * (1 / 2 ^ 117) by norm_num]; push_cast; ring⟩
  have hS : T0 + val (q1 * a) = ((n0 + n1 * 2 ^ 60 : ℤ) : ℝ) * (2 ^ e * (1 / 2 ^ 117)) := by
    rw [hn0, hn1, show (e : ℤ) + -5 - 52 = e + -57 by ring, zp, show (2 : ℝ) ^ (-57 : ℤ) = 2 ^ 60 * (1 / 2 ^ 117) by norm_num]; push_cast; ring
  have ve : val (mArg b q0 q1 q2 q3 x a) = Model.roundAt fmt (val (fmaB b q0 x (q1 * a)) / val (fmaB b q2 x (q3 * a))) := div_val fD fy
  have ke := rerr (val (fmaB b q0 x (q1 * a)) / val (fmaB b q2 x (q3 * a)))
  rw [← ve] at ke
  by_cases hz : n0 + n1 * 2 ^ 60 = 0
  · have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
    refine ⟨0, ?_⟩
    rw [hS, hz, Int.cast_zero, zero_mul, r0] at vN
    rw [ve, vN, zero_div, r0]; simp
  have o : (1 : ℝ) ≤ |((n0 + n1 * 2 ^ 60 : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  have S1 : 2 ^ e * (1 / 2 ^ 117) ≤ |T0 + val (q1 * a)| := by
    rw [hS, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e * (1 / 2 ^ 117))]; exact le_mul_of_one_le_left (by positivity) o
  have E1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
  have N1 : 2 ^ e * (1 / 2 ^ 118) ≤ |val (fmaB b q0 x (q1 * a))| := by
    have t := abs_sub_abs_le_abs_sub (T0 + val (q1 * a)) (val (fmaB b q0 x (q1 * a)))
    rw [abs_sub_comm] at t
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
    have m := mul_le_mul_of_nonneg_right E1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 120)
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 8) (abs_nonneg (T0 + val (q1 * a)))
    linarith only [t, n, m, k, S1, n2]
  have B1 : |val (fmaB b q2 x (q3 * a))| ≤ 2 ^ e * 2 ^ 15 := by
    have u := abs_le_of_sub d2
    have w := abs_le_of_sub d1
    rw [← hD, abs_of_pos D0] at w
    have m2 := mul_le_mul_of_nonneg_right (small h2) (by positivity : 0 ≤ |Q2| * val x)
    have m3 := mul_le_mul_of_nonneg_right (small h3) (by positivity : 0 ≤ |Q3| * val a)
    have m4 := mul_le_mul_of_nonneg_right h2.le xp.le
    have m5 := mul_le_mul_of_nonneg_right h3.le ap.le
    have s : ((r2 + e2 + 1 / 1000) * (|Q2| * val x) + (r3 + e3 + 1 / 1000) * (|Q3| * val a)) / 2 ^ 53 =
      (r2 + e2 + 1 / 1000) / 2 ^ 53 * (|Q2| * val x) + (r3 + e3 + 1 / 1000) / 2 ^ 53 * (|Q3| * val a) := by ring
    rw [s] at w
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 8) (abs_nonneg (T2 + val (q3 * a)))
    have k2 := mul_le_mul_of_nonneg_right n51 (by positivity : 0 ≤ |Q2| * val x)
    have k3 := mul_le_mul_of_nonneg_right n51 (by positivity : 0 ≤ |Q3| * val a)
    rw [pow_succ] at le
    linarith only [u, w, m2, m3, m4, m5, k, k2, k3, tn, t300, D2, xa, le, ap]
  have B0 : 0 < |val (fmaB b q2 x (q3 * a))| := by
    rw [abs_pos]; intro h
    rw [h, div_zero, abs_zero, mul_zero, zero_add, sub_zero] at ke
    have fz : val (mArg b q0 q1 q2 q3 x a) = 0 := by rw [ve, h, div_zero]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
    have u := abs_sub_abs_le_abs_sub D 0
    have w := d1; have w2 := d2
    rw [h, zero_sub, abs_neg] at w2
    rw [← hD] at w
    have t := abs_sub_abs_le_abs_sub D (T2 + val (q3 * a))
    rw [abs_sub_comm, abs_of_pos D0] at t
    have m2 := mul_le_mul_of_nonneg_right (small h2) (by positivity : 0 ≤ |Q2| * val x)
    have m3 := mul_le_mul_of_nonneg_right (small h3) (by positivity : 0 ≤ |Q3| * val a)
    have m4 := mul_le_mul_of_nonneg_right h2.le xp.le
    have m5 := mul_le_mul_of_nonneg_right h3.le ap.le
    have s : ((r2 + e2 + 1 / 1000) * (|Q2| * val x) + (r3 + e3 + 1 / 1000) * (|Q3| * val a)) / 2 ^ 53 =
      (r2 + e2 + 1 / 1000) / 2 ^ 53 * (|Q2| * val x) + (r3 + e3 + 1 / 1000) / 2 ^ 53 * (|Q3| * val a) := by ring
    rw [s] at w
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 8) (abs_nonneg (T2 + val (q3 * a)))
    have n : (1 : ℝ) / 2 ^ 51 * (12 * 240) ≤ 1 / 100000 := by norm_num
    have k4 := mul_le_mul_of_nonneg_right n ap.le
    have k5 := mul_le_mul_of_nonneg_left (show |Q2| * val x + |Q3| * val a ≤ 12 * 240 * val a by linarith only [m4, m5, xa]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    linarith only [t, w, w2, m2, m3, k, k4, k5, tn, t300, hD1, ap]
  have R1 : 1 / 2 ^ 133 ≤ |val (fmaB b q0 x (q1 * a)) / val (fmaB b q2 x (q3 * a))| := by
    rw [abs_div, le_div_iff₀ B0]
    have := mul_le_mul_of_nonneg_left B1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 133)
    have e : (1 : ℝ) / 2 ^ 133 * (2 ^ e * 2 ^ 15) = 2 ^ e * (1 / 2 ^ 118) := by ring
    linarith only [this, e, N1]
  obtain ⟨j, hj⟩ := exists_int_of_le (onGrid_val fy) (-134) (by
    rw [show (2 : ℝ) ^ (-134 : ℤ) = 1 / 2 ^ 134 by norm_num]
    have t := abs_sub_abs_le_abs_sub (val (fmaB b q0 x (q1 * a)) / val (fmaB b q2 x (q3 * a))) (val (mArg b q0 q1 q2 q3 x a))
    rw [abs_sub_comm] at t
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 8) (abs_nonneg (val (fmaB b q0 x (q1 * a)) / val (fmaB b q2 x (q3 * a))))
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 8 * (1 / 2 ^ 133) := by norm_num
    have m : (1 : ℝ) / 2 ^ 134 = 1 / 2 * (1 / 2 ^ 133) := by norm_num
    linarith only [t, k, n, m, ke, R1])
  exact ⟨j * 2 ^ 14, by rw [hj, show (2 : ℝ) ^ ((-134 : ℤ) - 52) = 1 / 2 ^ 186 by norm_num]; push_cast; ring⟩

end Mathri.Special.GammaInc
