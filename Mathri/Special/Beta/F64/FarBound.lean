/-
The error of `farV` against the size of its value (docs/beta64.md): at most `73/100·2^-54` where the value is at most `746` in
magnitude, and in proportion above it (`far_err`).
-/
module

public import Mathri.Special.Beta.F64.Far
import Mathri.Real.Log2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `b·log((a + b)/b) + a·log((a + b)/a)`. -/
noncomputable def lam (X Y : ℝ) : ℝ := Y * Real.log ((X + Y) / Y) + X * Real.log ((X + Y) / X)

private theorem log_pow_mul {k : ℕ} {t x : ℝ} (ht : 0 ≤ t) (h : 2 ^ k * (1 + t) ≤ x) : k * (6931 / 10000) + 2 * t / (t + 2) ≤ Real.log x := by
  have h1 := Real.le_log_one_add_of_nonneg ht
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left Mathri.Real.log2_gt.le (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h1, h2, h3]

private theorem lam_eq {X Y : ℝ} (hY : 0 < Y) (hX : 0 < X) : lam X Y = Y * (Real.log (1 + X / Y) + X / Y * Real.log (1 + Y / X)) := by
  unfold lam
  rw [show (X + Y) / Y = 1 + X / Y by field_simp; ring, show (X + Y) / X = 1 + Y / X by field_simp]
  field_simp

private theorem second {x : ℝ} (hx : 0 < x) : 1 - 1 / (2 * x + 1) ≤ x * Real.log (1 + 1 / x) := by
  have h := mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / x by positivity)) hx.le
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

private theorem second_ge {x : ℝ} {c d : ℝ} (hc : 0 < c) (hx : c ≤ x) (hd : d ≤ 1 - 1 / (2 * c + 1)) : d ≤ x * Real.log (1 + 1 / x) := by
  refine hd.trans (le_trans ?_ (second (hc.trans_le hx)))
  have := one_div_le_one_div_of_le (show 0 < 2 * c + 1 by positivity) (show 2 * c + 1 ≤ 2 * x + 1 by linarith only [hx])
  linarith only [this]

/-- The logarithm's part. -/
private theorem gA {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 5121 / 100) : x * (55 / 2) + 102 ≤ 312 * (Real.log (1 + x) + x * Real.log (1 + 1 / x)) := by
  rcases le_total x 4 with a | a
  · have p := log_pow_mul (k := 1) (t := 0) (x := 1 + x) le_rfl (by linarith only [h1])
    have q := second_ge (d := 66 / 100) one_pos h1 (by norm_num)
    norm_num at *; linarith only [p, q, a]
  rcases le_total x 16 with b | b
  · have p := log_pow_mul (k := 2) (t := 1 / 4) (x := 1 + x) (by norm_num) (by linarith only [a])
    have q := second_ge (d := 88 / 100) (by norm_num) a (by norm_num)
    norm_num at *; linarith only [p, q, b]
  rcases le_total x 32 with c | c
  · have p := log_pow_mul (k := 4) (t := 1 / 16) (x := 1 + x) (by norm_num) (by linarith only [b])
    have q := second_ge (d := 96 / 100) (by norm_num) b (by norm_num)
    norm_num at *; linarith only [p, q, c]
  rcases le_total x 44 with d | d
  · have p := log_pow_mul (k := 5) (t := 1 / 32) (x := 1 + x) (by norm_num) (by linarith only [c])
    have q := second_ge (d := 98 / 100) (by norm_num) c (by norm_num)
    norm_num at *; linarith only [p, q, d]
  rcases le_total x 48 with e | e
  · have p := log_pow_mul (k := 5) (t := 13 / 32) (x := 1 + x) (by norm_num) (by linarith only [d])
    have q := second_ge (d := 98 / 100) (by norm_num) d (by norm_num)
    norm_num at *; linarith only [p, q, e]
  · have p := log_pow_mul (k := 5) (t := 17 / 32) (x := 1 + x) (by norm_num) (by linarith only [e])
    have q := second_ge (d := 989 / 1000) (by norm_num) e (by norm_num)
    norm_num at *; linarith only [p, q, h2]

private theorem gB {x : ℝ} (h : 5119 / 100 ≤ x) : 493 / 100 ≤ Real.log (1 + x) + x * Real.log (1 + 1 / x) := by
  have p := log_pow_mul (k := 5) (t := 63 / 100) (x := 1 + x) (by norm_num) (by linarith only [h])
  have q := second_ge (d := 99 / 100) (by norm_num) h (by norm_num)
  norm_num at *; linarith only [p, q]

/-- The error against `lam`. -/
theorem lam_err {X Y ε Z : ℝ} (hY : 16 ≤ Y) (hYX : Y ≤ X) (he : FarErr X Y ε) (hZ : lam X Y ≤ Z) :
    ε + Y * (102 / 2 ^ 73) + 1 / X / 2 ^ 54 ≤ (112 / 1000 + 4445 / 10000 * (Z / 746)) / 2 ^ 54 := by
  have Y0 : 0 < Y := by linarith only [hY]
  have X0 : 0 < X := by linarith only [Y0, hYX]
  rw [lam_eq Y0 X0, show Y / X = 1 / (X / Y) by field_simp] at hZ
  have hXY : X / Y * Y = X := by field_simp
  have hx1 : 1 ≤ X / Y := by rw [le_div_iff₀ Y0]; linarith only [hYX]
  rcases he with ⟨-, h2, rfl⟩ | ⟨h1, rfl⟩
  · have g := gA hx1 (by rw [div_le_iff₀ Y0]; linarith only [h2, Y0])
    have g2 := mul_le_mul_of_nonneg_left g Y0.le
    have i := one_div_le_one_div_of_le (by norm_num) (hY.trans hYX)
    have e : Y * (X / Y * (55 / 2) + 102) = X * (55 / 2) + Y * 102 := by linear_combination (55 / 2) * hXY
    rw [e, mul_left_comm] at g2
    generalize Y * (Real.log (1 + X / Y) + X / Y * Real.log (1 + 1 / (X / Y))) = G at *
    linarith only [g2, hZ, i, Y0, X0]
  · have hx : 5119 / 100 ≤ X / Y := by
      rw [div_le_iff₀ X0] at h1
      rw [le_div_iff₀ Y0]; linarith only [h1, X0, Y0]
    have g2 := mul_le_mul_of_nonneg_left (gB hx) Y0.le
    have Yb : Y * (493 / 100) ≤ Z := g2.trans hZ
    have i : 1 / X ≤ 1 / 819 := one_div_le_one_div_of_le (by norm_num) (by
      have := (le_div_iff₀ Y0).1 hx; linarith only [this, hY])
    have r0 : 0 < Y / X := by positivity
    generalize Y / X = r at *
    have B1 : Y * r * r ≤ Y * (38148 / 100000000) := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ((mul_le_mul h1 h1 r0.le (by positivity)).trans (by norm_num)) Y0.le
    rcases le_total (r / 2) (Y * r * r / 3) with m | m
    · rw [max_eq_right m]; linarith only [B1, Yb, i, h1, Y0]
    · rw [max_eq_left m]; linarith only [B1, Yb, i, h1, hY, m]

/-- The error for `b < 16`. -/
theorem small_err {X Y ε : ℝ} (hX : 16 ≤ X) (hY0 : 0 < Y) (hY : Y < 16) (he : FarErr X Y ε) :
    ε + Y * (102 / 2 ^ 73) + 1 / X / 2 ^ 54 ≤ 25 / 100 / 2 ^ 54 := by
  have X0 : 0 < X := by linarith only [hX]
  have i := one_div_le_one_div_of_le (by norm_num) hX
  rcases he with ⟨-, h2, rfl⟩ | ⟨h1, rfl⟩
  · linarith only [h2, hY, i]
  · have r0 : 0 < Y / X := by positivity
    generalize Y / X = r at *
    have B1 : Y * r * r ≤ 16 * (38148 / 100000000) := by
      rw [mul_assoc]; exact mul_le_mul hY.le ((mul_le_mul h1 h1 r0.le (by positivity)).trans (by norm_num)) (by positivity) (by norm_num)
    have m : max (r / 2) (Y * r * r / 3) ≤ 1 / 100 := max_le (by linarith only [h1]) (by linarith only [B1])
    linarith only [B1, m, h1, i, hY]

/-! ## The value -/

/-- `log(1 + b/a)`. -/
private theorem log_ratio {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X) :
    0 ≤ Real.log ((X + Y) / X) ∧ Real.log ((X + Y) / X) ≤ 7 / 10 := by
  have h1 : 1 ≤ (X + Y) / X := by rw [le_div_iff₀ hX]; linarith only [hY]
  have h2 : (X + Y) / X ≤ 2 := by rw [div_le_iff₀ hX]; linarith only [hYX]
  exact ⟨Real.log_nonneg h1, (Real.log_le_log (by linarith only [h1]) h2).trans (Mathri.Real.log2_lt.le.trans (by norm_num))⟩

/-- `farR` against `log B`, for `b ≥ 16`. -/
theorem farR_near {X Y : ℝ} (hY : 16 ≤ Y) (hYX : Y ≤ X) : |farR false X Y - lB X Y| ≤ 2 / 2 ^ 62 := by
  have h1 := abs_le.1 (lB_far (hY.trans hYX) (show 0 < Y by linarith only [hY]))
  have h2 := abs_le.1 (lG_stir hY)
  unfold farR farGR
  simp only [Bool.false_eq_true, ite_false, ite_eq_right (not_lt.2 hY)]
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- `farR` for `b < 16`. -/
theorem farR_near_lt {X Y : ℝ} (hX : 16 ≤ X) (hY0 : 0 < Y) (hY : Y < 16) :
    |farR false X Y - (lB X Y + if Y < 1 then Real.log Y else 0)| ≤ 1 / 2 ^ 62 := by
  have h1 := abs_le.1 (lB_far hX hY0)
  have h3 : lG (argR (decide (Y < 1)) Y) = lG Y + if Y < 1 then Real.log Y else 0 := by
    unfold argR
    by_cases h : Y < 1
    · simp only [h, decide_true, ite_true]; rw [lG_step hY0]; ring
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, add_zero]
  unfold farR farGR
  simp only [Bool.false_eq_true, ite_false, ite_eq_left hY]
  rw [h3, abs_le]; constructor <;> linarith only [h1.1, h1.2]

/-- `farR` with `z`. -/
theorem farR_z {X Y : ℝ} (hY : 16 ≤ Y) (hYX : Y ≤ X) : farR true X Y = -lam X Y := by
  have Y0 : 0 < Y := by linarith only [hY]
  have X0 : 0 < X := by linarith only [Y0, hYX]
  have S0 : 0 < X + Y := by linarith only [Y0, X0]
  unfold farR farGR lam
  simp only [ite_true, ite_eq_right (not_lt.2 hY)]
  rw [Real.log_div S0.ne' Y0.ne', Real.log_div S0.ne' X0.ne', Real.log_div X0.ne' S0.ne']; ring

/-- **The error of `farV`**, `b ≥ 16`. -/
theorem far_err (z : Bool) {X Y ε : ℝ} (hY : 16 ≤ Y) (hYX : Y ≤ X) (he : FarErr X Y ε) :
    ε + (if Y < 16 then 4 / 5 / 2 ^ 57 + 27 / 2 ^ 62 else 44 / 2 ^ 62) + Y * (102 / 2 ^ 73) + 1 / X / 2 ^ 54 + 1 / 2 ^ 68 ≤
      73 / 100 / 2 ^ 54 * max 1 (|farR z X Y| / 746) ∧ farR z X Y ≤ -16 := by
  have Y0 : 0 < Y := by linarith only [hY]
  have X0 : 0 < X := by linarith only [Y0, hYX]
  obtain ⟨l0, l1⟩ := log_ratio X0 Y0 hYX
  have hV : lam X Y ≤ -farR z X Y := by
    cases z
    · have h1 := abs_le.1 (farR_near hY hYX)
      have h2 := (lB_le hY hYX).1
      unfold lam; linarith only [h1.2, h2, l1, show (2 : ℝ) / 2 ^ 62 ≤ 1 / 100 by norm_num]
    · rw [farR_z hY hYX, neg_neg]
  have hL : 16 ≤ lam X Y := by
    rw [lam_eq Y0 X0, show Y / X = 1 / (X / Y) by field_simp]
    have hx1 : 1 ≤ X / Y := by rw [le_div_iff₀ Y0]; linarith only [hYX]
    have p := log_pow_mul (k := 1) (t := 0) (x := 1 + X / Y) le_rfl (by linarith only [hx1])
    have q := second_ge (d := 66 / 100) one_pos hx1 (by norm_num)
    have : 1 ≤ Real.log (1 + X / Y) + X / Y * Real.log (1 + 1 / (X / Y)) := by push_cast at p; linarith only [p, q]
    have := mul_le_mul_of_nonneg_left this Y0.le
    linarith only [this, hY]
  have e := lam_err hY hYX he hV
  rw [ite_eq_right (not_lt.2 hY)]
  refine ⟨?_, by linarith only [hL, hV]⟩
  rw [abs_of_neg (by linarith only [hL, hV] : farR z X Y < 0)]
  have m1 := le_max_left 1 (-farR z X Y / 746)
  have m2 := le_max_right 1 (-farR z X Y / 746)
  linarith only [e, m1, m2]

end Mathri.Special.Beta.F64
