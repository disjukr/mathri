/-
`lbeta` and `beta` for `b < 2^-70`, from `1/a + 1/b` (`tPair`), and `lbeta` for `b ≥ 2^64`, from a scaled pair (`lbHuge`)
(docs/beta64.md), with FMA (`f`) or without.
-/
module

public import Mathri.Special.Beta.F64.Bounds
public import Mathri.Special.Beta.F64.Quo
public import Mathri.Special.Beta.F64.FarParts
public import Mathri.Special.F64.ScaleBack
public import Mathri.F64.Result
import Mathri.Expm1.F64.Poly
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.EndsX
import Mathri.Special.F64.PairSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def w610 : ℕ := 0x6610000000000000
def wM200T : ℕ := 0x3370000000000000
def wM130 : ℕ := 0x37d0000000000000
def w482 : ℕ := 0x5e10000000000000
def w488 : ℕ := 0x5e70000000000000

/-- The scale. -/
def tS (y : Binary64) : Binary64 := if y < d64 wM200T then d64 w610 else d64 w1P
/-- Whether `1/a` counts. -/
def tU (x y : Binary64) : Bool := if y < d64 wM200T then decide (x < d64 wM130) else decide (x < d64 w1P)

/-- `1/x + 1/y`, `y` tiny, as `S·(Q + q)`, `S = tS y`. -/
def tPair (f : Bool) (x y : Binary64) : Binary64 × Binary64 :=
  let Y := y * tS y
  let X := if tU x y then x * tS y else d64 w482
  let Q1 := d64 w1P / Y
  let Q2 := d64 w1P / X
  let s := t2s Q1 Q2
  (s.1, s.2 + (quoR f Q1 (d64 w1P) Y * Q1 + quoR f Q2 (d64 w1P) X * Q2))

/-- The scale. -/
noncomputable def tK (Y : ℝ) : ℤ := if Y < 1 / 2 ^ 200 then 610 else 0

private theorem k_ok : (Fin64 (d64 w610) ∧ val (d64 w610) = 2 ^ 610) ∧ (Fin64 (d64 wM200T) ∧ val (d64 wM200T) = 1 / 2 ^ 200) ∧
    (Fin64 (d64 wM130) ∧ val (d64 wM130) = 1 / 2 ^ 130) ∧ (Fin64 (d64 w482) ∧ val (d64 w482) = 2 ^ 482) ∧
      Fin64 (d64 w488) ∧ val (d64 w488) = 2 ^ 488 := by
  have h1 := of_decodes (w := w610) (q := 2 ^ 610) (by decide +kernel)
  have h2 := of_decodes (w := wM200T) (q := 1 / 2 ^ 200) (by decide +kernel)
  have h3 := of_decodes (w := wM130) (q := 1 / 2 ^ 130) (by decide +kernel)
  have h4 := of_decodes (w := w482) (q := 2 ^ 482) (by decide +kernel)
  have h5 := of_decodes (w := w488) (q := 2 ^ 488) (by decide +kernel)
  push_cast at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem tS_ok {y : Binary64} (fy : Fin64 y) : Fin64 (tS y) ∧ val (tS y) = 2 ^ tK (val y) := by
  obtain ⟨k1, k2, -, -, -⟩ := k_ok
  have e := lt_iff fy k2.1
  rw [k2.2] at e
  unfold tS tK
  by_cases h : val y < 1 / 2 ^ 200
  · rw [ite_eq_left (e.2 h), ite_eq_left h]; exact ⟨k1.1, by rw [k1.2]; norm_cast⟩
  · rw [ite_eq_right (fun j => h (e.1 j)), ite_eq_right h, zpow_zero]; exact one_P

private theorem scale_up {v : ℝ} {m : ℤ} (hv : OnGrid v) (hm : 0 ≤ m) : OnGrid (v * 2 ^ m) := by
  obtain ⟨a, e, h, h', he⟩ := hv
  exact ⟨a, e + m, by rw [h, mul_assoc, ← zpow_add₀ (by norm_num)], h', by omega⟩

/-- The least positive double. -/
private theorem min_sub {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) : (2 : ℝ) ^ (-1074 : ℤ) ≤ val y := by
  obtain ⟨a, e, h, -, he⟩ := onGrid_val fy
  have p := two_zpow_pos e
  have a1 : (1 : ℝ) ≤ a := by
    have : 0 < (a : ℝ) := by by_contra hc; rw [h] at hy; linarith only [hy, mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) p.le]
    exact_mod_cast this
  rw [h]
  have := mul_le_mul_of_nonneg_right a1 p.le
  linarith only [this, zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he]

/-- A product by a power of two that stays below the overflow is exact, subnormal or not. -/
theorem up_ok {x c : Binary64} {k : ℕ} (fx : Fin64 x) (fc : Fin64 c) (vc : val c = 2 ^ k) (h : |val x * 2 ^ k| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (x * c) ∧ val (x * c) = val x * 2 ^ k := by
  have g := mul_fin fx fc (by rw [vc]; exact h)
  refine ⟨g, ?_⟩
  rw [mul_val g, vc, ← zpow_natCast]
  exact roundAt_of_onGrid (scale_up (onGrid_val fx) (Int.natCast_nonneg k))

/-- `1/Y` and the correction. -/
private theorem inv_ok (f : Bool) {Y : Binary64} (fY : Fin64 Y) (h0 : 1 / 2 ^ 464 ≤ val Y) (h1 : val Y ≤ 2 ^ 482) :
    Fin64 (d64 w1P / Y) ∧ |val (d64 w1P / Y) - 1 / val Y| ≤ 1 / val Y / 2 ^ 52 ∧
      Fin64 (quoR f (d64 w1P / Y) (d64 w1P) Y * (d64 w1P / Y)) ∧
        |val (d64 w1P / Y) + val (quoR f (d64 w1P / Y) (d64 w1P) Y * (d64 w1P / Y)) - 1 / val Y| ≤ 1 / val Y / 2 ^ 99 ∧
          |val (quoR f (d64 w1P / Y) (d64 w1P) Y * (d64 w1P / Y))| ≤ 1 / val Y * (13 / 8 / 2 ^ 53) := by
  obtain ⟨o1, o2⟩ := one_P
  have Y0 : 0 < val Y := lt_of_lt_of_le (by positivity) h0
  have i1 : 1 / val Y ≤ 2 ^ 464 := by have := one_div_le_one_div_of_le (by positivity) h0; rwa [one_div_one_div] at this
  have i0 : 1 / 2 ^ 482 ≤ 1 / val Y := one_div_le_one_div_of_le Y0 h1
  obtain ⟨g1, e1, g2, e2, e3⟩ := quo_spec f o1 fY (by rw [o2]; norm_num) (by rw [o2]; norm_num)
    ((one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans h0) (h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [o2]; exact (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans i0)
    (by rw [o2]; exact i1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [o2] at e1 e2 e3
  generalize quoR f (d64 w1P / Y) (d64 w1P) Y = r at *
  generalize d64 w1P / Y = q at *
  have I0 : 0 < 1 / val Y := by positivity
  have t4 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have e1' : |val q - 1 / val Y| ≤ 1 / val Y * (1 / 2 ^ 53 + 1 / 2 ^ 60) := e1.trans (mul_le_mul_of_nonneg_left (by linarith only [t4]) I0.le)
  have hq := abs_le.1 e1'
  have qe : 1 / val Y - val q = (1 - val q * val Y) * (1 / val Y) := by field_simp
  have r1 : |val r| ≤ 5 / 4 / 2 ^ 53 := by have := abs_le_of_sub e2; linarith only [this, e3]
  have hrq : |val r * val q| ≤ 1 / val Y * (3 / 2 / 2 ^ 53) := by
    rw [abs_mul]
    have q2 : |val q| ≤ 1 / val Y * (1 + 1 / 2 ^ 52) := by rw [abs_le]; constructor <;> linarith only [hq.1, hq.2, I0]
    refine (mul_le_mul r1 q2 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [I0]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / val Y / 2 ^ 105 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right i0 (by positivity))
    rw [div_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  obtain ⟨g3, -, e4⟩ := op_mul g2 g1 (hrq.trans (by
    have : (2 : ℝ) ^ 464 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [this, i1, I0]))
  have m : |(val r - (1 - val q * val Y)) * (1 / val Y)| ≤ 1 / 2 ^ 101 * (1 / val Y) := by
    rw [abs_mul, abs_of_pos I0]; exact mul_le_mul_of_nonneg_right e2 I0.le
  have m2 : |val r * (val q - 1 / val Y)| ≤ 5 / 4 / 2 ^ 53 * (1 / val Y * (1 / 2 ^ 53 + 1 / 2 ^ 60)) := by
    rw [abs_mul]; exact mul_le_mul r1 e1' (abs_nonneg _) (by positivity)
  refine ⟨g1, e1'.trans (by linarith only [I0]), g3, ?_, ?_⟩
  · rw [show val q + val (r * q) - 1 / val Y = (val (r * q) - val r * val q) + (val r - (1 - val q * val Y)) * (1 / val Y) +
      val r * (val q - 1 / val Y) by linear_combination -qe]
    have a1 := abs_add_le (val (r * q) - val r * val q + (val r - (1 - val q * val Y)) * (1 / val Y)) (val r * (val q - 1 / val Y))
    have a2 := abs_add_le (val (r * q) - val r * val q) ((val r - (1 - val q * val Y)) * (1 / val Y))
    linarith only [a1, a2, m, m2, e4, hrq, t1, I0]
  · linarith only [abs_le_of_sub e4, hrq, t1, I0]

/-- **The pair** of `(1/a + 1/b)/S`. -/
theorem tPair_ok (f : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 0 < val y) (hy1 : val y < 1 / 2 ^ 70) (hyx : val y ≤ val x) :
    ∃ Z, (1 / val x + 1 / val y) = Z * 2 ^ tK (val y) ∧ Fin64 (tPair f x y).1 ∧ Fin64 (tPair f x y).2 ∧
      |val (tPair f x y).1 + val (tPair f x y).2 - Z| ≤ Z / 2 ^ 62 ∧ |val (tPair f x y).2| ≤ Z / 2 ^ 51 ∧
        1 / 2 ^ 411 ≤ Z ∧ Z ≤ 2 ^ 466 ∧ (¬ val y < 1 / 2 ^ 200 → 2 ^ 70 ≤ Z ∧ Z ≤ 2 ^ 202) := by
  have x0 : 0 < val x := hy.trans_le hyx
  obtain ⟨-, k2, k3, k4, -⟩ := k_ok
  obtain ⟨sf, sv⟩ := tS_ok fy
  have ymin : (1 : ℝ) / 2 ^ 1074 ≤ val y := by
    have := min_sub fy hy
    rwa [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by rw [zpow_neg, one_div]; norm_cast] at this
  -- the scaled arguments
  have key : ∃ Y X : ℝ, 0 < Y ∧ 0 < X ∧ 1 / 2 ^ 464 ≤ Y ∧ Y ≤ 2 ^ 410 ∧ 1 / 2 ^ 464 ≤ X ∧ X ≤ 2 ^ 482 ∧
      Fin64 (y * tS y) ∧ val (y * tS y) = Y ∧ Fin64 (if tU x y then x * tS y else d64 w482) ∧
        val (if tU x y then x * tS y else d64 w482) = X ∧ 1 / val y = 1 / Y * 2 ^ tK (val y) ∧
          |1 / val x / 2 ^ tK (val y) - 1 / X| ≤ 1 / Y / 2 ^ 68 ∧ (¬ val y < 1 / 2 ^ 200 → Y ≤ 1 / 2 ^ 70 ∧ 1 / 2 ^ 200 ≤ Y) := by
    have c1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
    unfold tU
    have e2 := lt_iff fy k2.1; have e3 := lt_iff fx k3.1; have e4 := lt_iff fx one_P.1
    rw [k2.2] at e2; rw [k3.2] at e3; rw [one_P.2] at e4
    by_cases h : val y < 1 / 2 ^ 200
    · rw [ite_eq_left (e2.2 h)]
      have hk : tK (val y) = 610 := ite_eq_left h
      rw [hk] at sv ⊢
      have sv' : val (tS y) = 2 ^ 610 := by rw [sv]; norm_cast
      have P : (0 : ℝ) < 2 ^ 610 := by positivity
      have b410 : (1 : ℝ) / 2 ^ 200 * 2 ^ 610 = 2 ^ 410 := by
        rw [show (2 : ℝ) ^ 610 = 2 ^ 200 * 2 ^ 410 by rw [← pow_add]]; field_simp
      have b480 : (1 : ℝ) / 2 ^ 130 * 2 ^ 610 = 2 ^ 480 := by
        rw [show (2 : ℝ) ^ 610 = 2 ^ 130 * 2 ^ 480 by rw [← pow_add]]; field_simp
      have b464 : (1 : ℝ) / 2 ^ 1074 * 2 ^ 610 = 1 / 2 ^ 464 := by
        rw [show (2 : ℝ) ^ 1074 = 2 ^ 464 * 2 ^ 610 by rw [← pow_add]]; field_simp
      have y1 : val y * 2 ^ 610 ≤ 2 ^ 410 := by have := mul_le_mul_of_nonneg_right h.le P.le; rwa [b410] at this
      have y2 : 1 / 2 ^ 464 ≤ val y * 2 ^ 610 := by have := mul_le_mul_of_nonneg_right ymin P.le; rwa [b464] at this
      have Yp : 0 < val y * 2 ^ 610 := mul_pos hy P
      obtain ⟨g1, v1⟩ := up_ok fy sf sv' (by rw [abs_of_pos Yp, c1023]; exact y1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      have iy : 1 / val y = 1 / (val y * 2 ^ 610) * 2 ^ (610 : ℤ) := by
        rw [show (2 : ℝ) ^ (610 : ℤ) = 2 ^ 610 by norm_cast]; field_simp
      by_cases hx : val x < 1 / 2 ^ 130
      · have x1 : val x * 2 ^ 610 ≤ 2 ^ 480 := by have := mul_le_mul_of_nonneg_right hx.le P.le; rwa [b480] at this
        have Xp : 0 < val x * 2 ^ 610 := mul_pos x0 P
        obtain ⟨g2, v2⟩ := up_ok fx sf sv' (by rw [abs_of_pos Xp, c1023]; exact x1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        rw [ite_eq_left (show decide (x < d64 wM130) = true from decide_eq_true (e3.2 hx))]
        refine ⟨_, _, Yp, Xp, y2, y1, y2.trans (mul_le_mul_of_nonneg_right hyx P.le), x1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)),
          g1, v1, g2, v2, iy, ?_, fun j => absurd h j⟩
        rw [show (2 : ℝ) ^ (610 : ℤ) = 2 ^ 610 by norm_cast, div_div, sub_self, abs_zero]; positivity
      · rw [ite_eq_right (show ¬ decide (x < d64 wM130) = true from fun j => hx (e3.1 (of_decide_eq_true j)))]
        refine ⟨_, _, Yp, by positivity, y2, y1, le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀ (n := 482) (by norm_num)),
          le_rfl, g1, v1, k4.1, k4.2, iy, ?_, fun j => absurd h j⟩
        rw [show (2 : ℝ) ^ (610 : ℤ) = 2 ^ 610 by norm_cast]
        have hx' := not_lt.1 hx
        have i1 : 1 / 2 ^ 410 ≤ 1 / (val y * 2 ^ 610) := one_div_le_one_div_of_le Yp y1
        have i2 : 1 / val x / 2 ^ 610 ≤ 1 / 2 ^ 480 := by
          rw [div_div, ← b480]; exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hx' P.le)
        have i3 : 0 < 1 / val x / 2 ^ 610 := by positivity
        have i4 : (1 : ℝ) / 2 ^ 480 = 1 / 2 ^ 410 / 2 ^ 70 := by rw [div_div, ← pow_add]
        have i5 : (1 : ℝ) / 2 ^ 482 ≤ 1 / 2 ^ 480 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
        have i6 : (0 : ℝ) < 1 / 2 ^ 482 := by positivity
        rw [abs_le]; constructor <;> linarith only [i1, i2, i3, i4, i5, i6]
    · rw [ite_eq_right (fun j => h (e2.1 j))]
      have hk : tK (val y) = 0 := ite_eq_right h
      rw [hk] at sv ⊢
      have sv' : val (tS y) = 2 ^ 0 := by rw [sv]; norm_num
      have h' := not_lt.1 h
      obtain ⟨g1, v1⟩ := up_ok fy sf sv' (by rw [pow_zero, mul_one, abs_of_pos hy]; exact hy1.le.trans (by norm_num))
      rw [pow_zero, mul_one] at v1
      have y2 : 1 / 2 ^ 464 ≤ val y := (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)).trans h'
      have y1 : val y ≤ 2 ^ 410 := hy1.le.trans (le_trans (by norm_num) (one_le_pow₀ (n := 410) (by norm_num : (1 : ℝ) ≤ 2)))
      have iy : 1 / val y = 1 / val y * 2 ^ (0 : ℤ) := by rw [zpow_zero, mul_one]
      by_cases hx : val x < 1
      · obtain ⟨g2, v2⟩ := up_ok fx sf sv' (by rw [pow_zero, mul_one, abs_of_pos x0]; exact hx.le.trans (by norm_num))
        rw [pow_zero, mul_one] at v2
        rw [ite_eq_left (show decide (x < d64 w1P) = true from decide_eq_true (e4.2 hx))]
        refine ⟨_, _, hy, x0, y2, y1, y2.trans hyx, hx.le.trans (one_le_pow₀ (by norm_num)), g1, v1, g2, v2, iy, ?_, fun _ => ⟨hy1.le, h'⟩⟩
        rw [zpow_zero, div_one, sub_self, abs_zero]; positivity
      · rw [ite_eq_right (show ¬ decide (x < d64 w1P) = true from fun j => hx (e4.1 (of_decide_eq_true j)))]
        refine ⟨_, _, hy, by positivity, y2, y1, le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀ (n := 482) (by norm_num)),
          le_rfl, g1, v1, k4.1, k4.2, iy, ?_, fun _ => ⟨hy1.le, h'⟩⟩
        have i1 := one_div_le_one_div_of_le hy hy1.le
        rw [one_div_one_div] at i1
        have i2 : 1 / val x ≤ 1 := by rw [div_le_one x0]; exact not_lt.1 hx
        have i3 : 0 < 1 / val x := by positivity
        have i4 : (1 : ℝ) / 2 ^ 482 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        have i5 : (0 : ℝ) < 1 / 2 ^ 482 := by positivity
        rw [zpow_zero, div_one, abs_le]; constructor <;> linarith only [i1, i2, i3, i4, i5]
  obtain ⟨Y, X, Y0, X0, y1, y2, x1, x2, g1, v1, g2, v2, iy, ix, fine⟩ := key
  unfold tPair
  dsimp only
  generalize (if tU x y then x * tS y else d64 w482) = X' at *
  generalize y * tS y = Y' at *
  obtain ⟨a1, a2, a3, a4, a5⟩ := inv_ok f g1 (by rw [v1]; exact y1) (by rw [v1]; exact y2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨b1, b2, b3, b4, b5⟩ := inv_ok f g2 (by rw [v2]; exact x1) (by rw [v2]; exact x2)
  rw [v1] at a2 a4 a5; rw [v2] at b2 b4 b5
  generalize quoR f (d64 w1P / Y') (d64 w1P) Y' * (d64 w1P / Y') = r1 at *
  generalize quoR f (d64 w1P / X') (d64 w1P) X' * (d64 w1P / X') = r2 at *
  generalize d64 w1P / Y' = q1 at *
  generalize d64 w1P / X' = q2 at *
  have iY : 1 / Y ≤ 2 ^ 464 := by have := one_div_le_one_div_of_le (by positivity) y1; rwa [one_div_one_div] at this
  have iY0 : 1 / 2 ^ 410 ≤ 1 / Y := one_div_le_one_div_of_le Y0 y2
  have iX : 1 / X ≤ 2 ^ 464 := by have := one_div_le_one_div_of_le (by positivity) x1; rwa [one_div_one_div] at this
  have K0 : (0 : ℝ) < 2 ^ tK (val y) := two_zpow_pos _
  have ixy : 1 / val x / 2 ^ tK (val y) ≤ 1 / Y := by
    rw [div_le_iff₀ K0, ← iy]; exact one_div_le_one_div_of_le hy hyx
  have ix0 : 0 < 1 / val x / 2 ^ tK (val y) := by positivity
  have IY : 0 < 1 / Y := by positivity
  have IX : 0 < 1 / X := by positivity
  refine ⟨1 / val x / 2 ^ tK (val y) + 1 / Y, by rw [add_mul, ← iy, div_mul_cancel₀ _ K0.ne'], ?_⟩
  generalize 1 / val x / 2 ^ tK (val y) = U at *
  have fineY : ¬ val y < 1 / 2 ^ 200 → 2 ^ 70 ≤ 1 / Y ∧ 1 / Y ≤ 2 ^ 200 := fun h => by
    obtain ⟨h1, h2⟩ := fine h
    have h3 := one_div_le_one_div_of_le Y0 h1; have h4 := one_div_le_one_div_of_le (by positivity) h2
    rw [one_div_one_div] at h3 h4; exact ⟨h3, h4⟩
  generalize 1 / Y = V at *
  generalize 1 / X = W at *
  have ix' := abs_le.1 ix; have a2' := abs_le.1 a2; have b2' := abs_le.1 b2
  have a4' := abs_le.1 a4; have b4' := abs_le.1 b4; have a5' := abs_le.1 a5; have b5' := abs_le.1 b5
  have big : (2 : ℝ) ^ 464 * 16 ≤ 2 ^ 900 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big' : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨c1, c2, c3, c4⟩ := t2s_spec a1 b1 (by rw [abs_le]; constructor <;> linarith only [a2'.1, a2'.2, iY, big, IY])
    (by rw [abs_le]; constructor <;> linarith only [b2'.1, b2'.2, iX, big, IX])
  have tV : (1 : ℝ) / 2 ^ 1000 ≤ V / 2 ^ 105 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right iY0 (by positivity))
    rw [div_div, ← pow_add]; exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have rs := rerr (val q1 + val q2)
  rw [← c3] at rs
  have s0 : |val q1 + val q2| ≤ (U + V) * (1 + 1 / 2 ^ 50) := by
    rw [abs_le]; constructor <;> linarith only [a2'.1, a2'.2, b2'.1, b2'.2, ix'.1, ix'.2, ixy, IY, ix0, IX]
  obtain ⟨c5, -, c6⟩ := op_add a3 b3 (by rw [abs_le]; constructor <;> linarith only [a5'.1, a5'.2, b5'.1, b5'.2, iY, iX, big, big', IY, IX])
  have c6' := abs_le.1 c6
  have rb : |val r1 + val r2| ≤ (U + V) * (27 / 16 / 2 ^ 53) := by
    rw [abs_le]; constructor <;> linarith only [a5'.1, a5'.2, b5'.1, b5'.2, ix'.1, ixy, IY]
  have l1 : |val (t2s q1 q2).2| ≤ (U + V) * (9 / 8 / 2 ^ 53) := by
    rw [show val (t2s q1 q2).2 = -(val (t2s q1 q2).1 - (val q1 + val q2)) by linarith only [c4], abs_neg]
    linarith only [rs, s0, tV, IY, ix0]
  have r3 : |val (r1 + r2)| ≤ (U + V) * (7 / 4 / 2 ^ 53) := by have := abs_le_of_sub c6; linarith only [this, rb, tV, IY, ix0]
  have l2 : |val (t2s q1 q2).2 + val (r1 + r2)| ≤ (U + V) * (23 / 8 / 2 ^ 53) := by
    have := abs_add_le (val (t2s q1 q2).2) (val (r1 + r2)); linarith only [this, l1, r3]
  obtain ⟨c7, -, c8⟩ := op_add c2 c5 (l2.trans (by linarith only [iY, big, big', IY, ixy]))
  have c8' := abs_le.1 c8
  refine ⟨c1, c7, ?_, ?_, by linarith only [iY0, ix0, show (1 : ℝ) / 2 ^ 410 = 2 * (1 / 2 ^ 411) by rw [show (2 : ℝ) ^ 411 = 2 * 2 ^ 410 by rw [pow_succ]; ring]; field_simp,
    show (0 : ℝ) < 1 / 2 ^ 411 by positivity], by linarith only [iY, ixy, show (2 : ℝ) ^ 466 = 4 * 2 ^ 464 by norm_num, IY], fun h => ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [c8'.1, c8'.2, c6'.1, c6'.2, c4, a4'.1, a4'.2, b4'.1, b4'.2, ix'.1, ix'.2, l2, rb, tV, ixy, ix0, IY]
  · have := abs_le_of_sub c8; linarith only [this, l2, tV, IY, ix0]
  · obtain ⟨h1, h2⟩ := fineY h
    exact ⟨by linarith only [h1, ix0], by linarith only [h2, ixy, show (2 : ℝ) ^ 202 = 4 * 2 ^ 200 by norm_num, IY]⟩

/-! ## `beta` -/

/-- `sback` of a positive value. -/
theorem sback_pos {R C : Binary64} {z : ℝ} (fR : Fin64 R) (vR : val R = Model.roundAt fmt z) (hz : 0 ≤ z) : sback R C = R * C := by
  have o := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have o' : Fin64 (d64 0) ∧ val (d64 0) = 0 := by exact_mod_cast o
  have g : OnGrid (0 : ℝ) := by rw [← o'.2]; exact onGrid_val o'.1
  have p := rn_ge g hz
  rw [← vR] at p
  exact ite_eq_right fun j => by have := (lt_iff fR o'.1).1 j; rw [o'.2] at this; exact absurd p (not_le.2 this)

/-- `beta` for `b < 2^-70`. -/
def bTiny (f : Bool) (x y : Binary64) : Binary64 := ((tPair f x y).1 + (tPair f x y).2) * tS y

private theorem fin_le {x : Binary64} (fx : Fin64 x) : val x ≤ 2 ^ 1024 :=
  (le_abs_self _).trans ((Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx).trans max_lt_two_1024.le)

theorem bTiny_spec (f : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 0 < val y) (hy1 : val y < 1 / 2 ^ 70)
    (hyx : val y ≤ val x) : Close64 (bTiny f x y) (betaR (val x) (val y)) 0 := by
  have x0 := hy.trans_le hyx
  obtain ⟨Z, e, g1, g2, h1, -, h3, h4, -⟩ := tPair_ok f fx fy hy hy1 hyx
  obtain ⟨sf, sv⟩ := tS_ok fy
  have t := lB_tiny hy hy1.le hyx (fin_le fx)
  have W0 : 0 < 1 / val x + 1 / val y := by positivity
  rw [betaR_exp x0 hy]
  have x1 := Real.abs_exp_sub_one_sub_id_le (x := lB (val x) (val y) - Real.log (1 / val x + 1 / val y)) (t.trans (by norm_num))
  have e2 : Real.exp (lB (val x) (val y)) =
      Z * Real.exp (lB (val x) (val y) - Real.log (1 / val x + 1 / val y)) * 2 ^ tK (val y) := by
    rw [Real.exp_sub, Real.exp_log W0, mul_right_comm, ← e, mul_div_cancel₀ _ W0.ne']
  generalize lB (val x) (val y) - Real.log (1 / val x + 1 / val y) = τ at *
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) h3
  have τ2 : τ ^ 2 ≤ 1 / 2 ^ 100 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) t 2).trans (by norm_num)
  have E := abs_le.1 (show |Real.exp τ - 1| ≤ 3 / 4 / 2 ^ 60 by
    have := abs_add_le (Real.exp τ - 1 - τ) τ
    rw [sub_add_cancel] at this; linarith only [this, x1, τ2, t])
  rw [e2]
  have n1 : |Z * Real.exp τ - Z| ≤ Z * (3 / 4 / 2 ^ 60) := by
    rw [show Z * Real.exp τ - Z = Z * (Real.exp τ - 1) by ring, abs_mul, abs_of_pos Z0]
    exact mul_le_mul_of_nonneg_left (abs_le.2 E) Z0.le
  have n1' := abs_le.1 n1
  have σ0 : 0 < Z * Real.exp τ := mul_pos Z0 (Real.exp_pos _)
  have h1' := abs_le.1 h1
  obtain ⟨g3, v3, -⟩ := op_add g1 g2 (by
    rw [abs_le]
    have : (2 : ℝ) ^ 466 * 2 ≤ 2 ^ 1000 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    constructor <;> linarith only [h1'.1, h1'.2, h4, this, Z0])
  unfold bTiny
  rw [← sback_pos g3 v3 (by linarith only [h1'.1, Z0])]
  refine sback_spec g3 sf sv v3 ?_ ?_
  · rw [abs_of_pos σ0]
    refine le_trans ?_ (show 1 / 2 ^ 412 ≤ _ by
      linarith only [n1'.1, h3, Z0, show (1 : ℝ) / 2 ^ 411 = 2 * (1 / 2 ^ 412) by rw [show (2 : ℝ) ^ 412 = 2 * 2 ^ 411 by rw [pow_succ]; ring]; field_simp])
    rw [show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by rw [zpow_neg, one_div]; norm_cast]
    exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  · rw [abs_of_pos σ0, abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, n1'.1, n1'.2, Z0]

/-! ## `lbeta` for a tiny `b` -/

def wK122 : ℕ := 0x40552417db067f38

/-- `lbeta` for `b < 2^-70`: the logarithm of `Q + q`, by `2^488` where `S` is not `1`, so that its argument is never near `1`. -/
def lTiny (f : Bool) (Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  let t := tPair f x y
  let L := addLo (lnF f Td (if y < d64 wM200T then t.1 * d64 w488 else t.1)) (t.2 / t.1)
  let L' := addD L (if y < d64 wM200T then d64 wK122 else d64 0)
  L'.1 + L'.2

private theorem k122_ok : Fin64 (d64 wK122) ∧ |val (d64 wK122) - 122 * Real.log 2| ≤ 1 / 2 ^ 50 ∧ |val (d64 wK122)| ≤ 85 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wK122) (q := 743832423550951 / 8796093022208) (by decide +kernel)
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at m1; unfold Mathri.Real.ln2Hi at m2
  push_cast at m1 m2
  rw [show d64 wK122 = ExecFloat.Binary.ofNatBits wK122 from rfl, v1]
  push_cast
  refine ⟨f1, ?_, by rw [abs_of_pos (by norm_num)]; norm_num⟩
  norm_num at m1 m2 ⊢
  rw [abs_le]; constructor <;> linarith only [m1, m2]

theorem lTiny_spec (f : Bool) {Td : List (BitVec 64)} (hTd : ddTabOK Td = true) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hy : 0 < val y) (hy1 : val y < 1 / 2 ^ 70) (hyx : val y ≤ val x) :
    Fin64 (lTiny f Td x y) ∧ |val (lTiny f Td x y) - lB (val x) (val y)| ≤ max (ulp (lB (val x) (val y))) (1 / 2 ^ 53) := by
  have x0 := hy.trans_le hyx
  obtain ⟨Z, e, g1, g2, h1, h2, h3, h4, h5⟩ := tPair_ok f fx fy hy hy1 hyx
  obtain ⟨-, k2, -, -, k5⟩ := k_ok
  have t := lB_tiny hy hy1.le hyx (fin_le fx)
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) h3
  have e2 := lt_iff fy k2.1
  rw [k2.2] at e2
  have hL := Mathri.Real.log2_lt
  have hL' := Mathri.Real.log2_gt
  have W1 : 48 ≤ Real.log (1 / val x + 1 / val y) := by
    have i1 := one_div_le_one_div_of_le hy hy1.le
    rw [one_div_one_div] at i1
    have i2 : 0 < 1 / val x := by positivity
    have := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 70 ≤ 1 / val x + 1 / val y by linarith only [i1, i2])
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, hL']
  have eW : Real.log (1 / val x + 1 / val y) = Real.log Z + tK (val y) * Real.log 2 := by
    rw [e, Real.log_mul Z0.ne' (two_zpow_pos _).ne', Real.log_zpow]
  unfold lTiny
  dsimp only
  generalize tPair f x y = P at *
  have h1' := abs_le.1 h1; have h2' := abs_le.1 h2
  have P0 : 0 < val P.1 := by linarith only [h1'.1, h2'.2, Z0]
  -- the correction
  set w := val P.2 / val P.1 with hw
  have w1 : |w| ≤ 1 / 2 ^ 50 := by
    rw [hw, abs_div, abs_of_pos P0, div_le_iff₀ P0]; linarith only [h2, h1'.1, h2'.2, Z0]
  obtain ⟨fd, vd⟩ := div_ok g2 g1 P0.ne' (w1.trans (by norm_num))
  have rd := rn_err w
  rw [← vd] at rd
  have t2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have d1 : |val (P.2 / P.1) - w| ≤ 1 / 2 ^ 97 := by linarith only [rd, w1, t2]
  have d2 := abs_le_of_sub d1
  -- the logarithm of the pair
  have near : |Real.log (val P.1 * (1 + w)) - Real.log Z| ≤ 1 / 2 ^ 61 := by
    have e3 : val P.1 * (1 + w) = Z * (1 + (val P.1 + val P.2 - Z) / Z) := by
      rw [mul_add, mul_add, mul_div_cancel₀ _ Z0.ne', hw, mul_div_cancel₀ _ P0.ne']; ring
    have hd : |(val P.1 + val P.2 - Z) / Z| ≤ 1 / 2 ^ 62 := by rw [abs_div, abs_of_pos Z0, div_le_iff₀ Z0]; linarith only [h1]
    generalize (val P.1 + val P.2 - Z) / Z = d at *
    rw [e3, Real.log_mul Z0.ne' (by linarith only [(abs_le.1 hd).1, show (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 by norm_num]), add_sub_cancel_left]
    have p := log1p_tiny (hd.trans (by norm_num))
    have p2 : d * d ≤ 1 / 2 ^ 124 := by
      rw [← abs_mul_abs_self d]; exact (mul_le_mul hd hd (abs_nonneg _) (by positivity)).trans (by norm_num)
    linarith only [abs_le_of_sub p, hd, p2]
  have M1 : 1 + w ≠ 0 := by linarith only [(abs_le.1 w1).1, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 by norm_num]
  -- both scales
  have main : ∃ c X : Binary64, (if y < d64 wM200T then d64 wK122 else d64 0) = c ∧ (if y < d64 wM200T then P.1 * d64 w488 else P.1) = X ∧
      Fin64 c ∧ |val c| ≤ 85 ∧ Ap (addLo (lnF f Td X) (P.2 / P.1)) (Real.log (1 / val x + 1 / val y) - val c) (1 / 2 ^ 49) 743 := by
    have lnC := fun {X : Binary64} (fX : Fin64 X) (h1 : 2 ≤ val X) (h2 : val X ≤ 2 ^ 1000) =>
      (lnC_ap f hTd fX fd (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (by linarith only [h1] : 1 ≤ val X))
        (by intro e; linarith only [e, h1]) (w := w) (M := 720) (w1.trans (by norm_num)) (d1)
        (by
          have a0 := Real.log_nonneg (by linarith only [h1] : 1 ≤ val X)
          have a1 := Real.log_le_log (by linarith only [h1]) h2
          rw [Real.log_pow] at a1; push_cast at a1
          rw [abs_of_nonneg a0]; linarith only [a1, hL]) (by norm_num) (by norm_num) (by linarith only [d2, w1])).1
    have w1' := abs_le.1 w1
    by_cases h : val y < 1 / 2 ^ 200
    · rw [ite_eq_left (e2.2 h), ite_eq_left (e2.2 h)]
      obtain ⟨c1, c2, c3⟩ := k122_ok
      have hk : tK (val y) = 610 := ite_eq_left h
      rw [hk] at eW; push_cast at eW
      have B : (0 : ℝ) < 2 ^ 488 := by positivity
      have hi : val P.1 * 2 ^ 488 ≤ 2 ^ 1000 := by
        have := mul_le_mul_of_nonneg_right (show val P.1 ≤ 2 ^ 488 by
          linarith only [h1'.2, h2'.1, h4, Z0, show (2 : ℝ) ^ 466 * 2 ≤ 2 ^ 488 by norm_num]) B.le
        exact this.trans (le_trans (le_of_eq (pow_add 2 _ _).symm) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      have lo : 2 ≤ val P.1 * 2 ^ 488 := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ^ 412 ≤ val P.1 by
          linarith only [h1'.1, h2'.2, h3, Z0, show (1 : ℝ) / 2 ^ 411 = 2 * (1 / 2 ^ 412) by norm_num]) B.le
        exact le_trans (by norm_num) this
      obtain ⟨g3, v3⟩ := up_ok g1 k5.1 k5.2 (by
        rw [abs_of_pos (mul_pos P0 B), show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
        exact hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      refine ⟨_, _, rfl, rfl, c1, c3, ?_⟩
      have a := lnC g3 (by rw [v3]; exact lo) (by rw [v3]; exact hi)
      rw [v3, mul_right_comm, Real.log_mul (mul_ne_zero P0.ne' M1) B.ne', Real.log_pow] at a
      push_cast at a
      refine (a.of_near (δ := 1 / 2 ^ 50 + 1 / 2 ^ 61) ?_).mono (by norm_num) (by norm_num)
      rw [eW, show Real.log (val P.1 * (1 + w)) + 488 * Real.log 2 - (Real.log Z + 610 * Real.log 2 - val (d64 wK122)) =
        (val (d64 wK122) - 122 * Real.log 2) + (Real.log (val P.1 * (1 + w)) - Real.log Z) by ring]
      exact (abs_add_le _ _).trans (add_le_add c2 near)
    · rw [ite_eq_right (fun j => h (e2.1 j)), ite_eq_right (fun j => h (e2.1 j))]
      have hk : tK (val y) = 0 := ite_eq_right h
      rw [hk] at eW; push_cast at eW; rw [zero_mul, add_zero] at eW
      obtain ⟨h6, h7⟩ := h5 h
      have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
      have z' : Fin64 (d64 0) ∧ val (d64 0) = 0 := by exact_mod_cast z
      refine ⟨_, _, rfl, rfl, z'.1, by rw [z'.2]; norm_num, ?_⟩
      have a := lnC g1 (by linarith only [h1'.1, h2'.2, h6, Z0, show (4 : ℝ) ≤ 2 ^ 70 by norm_num])
        (by linarith only [h1'.2, h2'.1, h7, Z0, show (2 : ℝ) ^ 202 * 2 ≤ 2 ^ 1000 by norm_num])
      rw [z'.2, sub_zero, eW]
      exact (a.of_near near).mono (by norm_num) (by norm_num)
  obtain ⟨c, X, ec, eX, fc, c1, a⟩ := main
  rw [ec, eX]
  have b := addD_ap a fc c1 (by norm_num) (by norm_num)
  rw [sub_add_cancel] at b
  obtain ⟨g, v, -⟩ := op_add b.f1 b.f2 ((abs_add_le _ _).trans ((add_le_add b.hi b.lo).trans (by
    linarith only [show (2 : ℝ) ^ 80 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num), show ((743 : ℝ) + 85) * 4 ≤ 2 ^ 80 by norm_num])))
  refine ⟨g, ?_⟩
  rw [v]
  refine rn_mix ?_
  have t' := abs_le.1 t
  have m := le_max_right 1 |lB (val x) (val y)|
  rw [abs_of_pos (by linarith only [t'.1, W1] : 0 < lB (val x) (val y))] at m ⊢
  have := abs_sub_le (val (addD (addLo (lnF f Td X) (P.2 / P.1)) c).1 + val (addD (addLo (lnF f Td X) (P.2 / P.1)) c).2)
    (Real.log (1 / val x + 1 / val y)) (lB (val x) (val y))
  rw [abs_sub_comm (Real.log _)] at this
  linarith only [this, b.err, t, t'.1, W1, m]

end Mathri.Special.Beta.F64
