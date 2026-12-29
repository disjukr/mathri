/-
The kernel of `powm1f`: `E = e(y·l(a))` is `a^y - 1` within `2^-32` relatively, or `+∞` far above the binary32
range (`ker_close`), for a binary64 `log` within 8 ulp and a binary64 `expm1` within `2^17`.
-/
module

public import Mathri.Special.Powm1.F32.P0.Fn
public import Mathri.Expm1.Spec
public import Mathri.Log.Spec
import Mathri.Special.Powm1.Real
import Mathri.Pow.F32.Shell
import Mathri.Special.F32.Via64
import Mathri.Special.F64.UlpRel
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Powm1.F32

open Mathri.F32 FloatLib.Floats Mathri.Pow
open Mathri.F64 (extF rndF d64 Fin64)

set_option exponentiation.threshold 2000

private theorem log_size {a : ℝ} (h0 : 1 / 2 ^ 149 ≤ a) (h1 : a ≤ 2 ^ 128) : |Real.log a| ≤ 128 := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) h0
  have l1 := Real.log_two_lt_d9
  have u := Real.log_le_log hp h1
  have d := Real.log_le_log (by positivity) h0
  rw [Real.log_pow] at u
  rw [one_div, Real.log_inv, Real.log_pow] at d
  push_cast at u d
  rw [abs_le]; constructor <;> linarith only [u, d, l1]

/-- `T = y·l(a)` against `t = y·log a`. -/
private theorem arg_close {l : Binary64 → Binary64} (hl : Mathri.Log.LogSpec64 l 3) {a y : Binary32}
    (fa : Fin32 a) (fy : Fin32 y) (ha : 0 < val a) :
    Fin64 (extF y * l (extF a)) ∧
      |F64.val (extF y * l (extF a)) - val y * Real.log (val a)| ≤
        1 / 2 ^ 48 * |val y * Real.log (val a)| + 1 / 2 ^ 350 := by
  obtain ⟨fA, vA⟩ := F64.ext_spec fa
  obtain ⟨fY, vY⟩ := F64.ext_spec fy
  obtain ⟨b1, b2⟩ := abs_bounds32 fa ha.ne'
  rw [abs_of_pos ha] at b1 b2
  have hg := log_size b1 b2
  obtain ⟨fL, eL⟩ := hl.1 (extF a) fA (by rw [vA]; exact ha)
  rw [vA] at eL
  have hu := Mathri.F64.ulp_le_add (Real.log (val a))
  have hy : |val y| ≤ 2 ^ 128 := by have := abs_le_128 fy; exact_mod_cast this
  set g := Real.log (val a)
  set Y := val y
  have eL' : |F64.val (l (extF a)) - g| ≤ 1 / 2 ^ 49 * |g| + 1 / 2 ^ 497 := by
    refine eL.trans ?_
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num, show (1 : ℝ) / 2 ^ 49 = 8 * (1 / 2 ^ 52) by norm_num,
      show (1 : ℝ) / 2 ^ 497 = 8 * (1 / 2 ^ 500) by
        rw [show (2 : ℝ) ^ 500 = 8 * 2 ^ 497 by rw [show (500 : ℕ) = 3 + 497 by norm_num, pow_add]; norm_num]
        field_simp]
    linarith only [hu]
  have a0 := abs_nonneg Y
  have e1 : |Y * F64.val (l (extF a)) - Y * g| ≤ 1 / 2 ^ 49 * |Y * g| + 1 / 2 ^ 369 := by
    rw [← mul_sub, abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left eL' a0
    have h2 := mul_le_mul_of_nonneg_right hy (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 497)
    have h3 : (2 : ℝ) ^ 128 * (1 / 2 ^ 497) = 1 / 2 ^ 369 := by
      rw [show (497 : ℕ) = 128 + 369 by norm_num, pow_add]; field_simp
    linarith only [h1, h2, h3]
  have sz : |Y * g| ≤ 2 ^ 135 := by
    rw [abs_mul]
    calc |Y| * |g| ≤ 2 ^ 128 * 128 := mul_le_mul hy hg (abs_nonneg _) (by positivity)
      _ = 2 ^ 135 := by norm_num
  have t369 : (1 : ℝ) / 2 ^ 369 ≤ 1 / 2 ^ 351 / 4 := by
    rw [show (369 : ℕ) = 351 + 18 by norm_num, pow_add, div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have t351 : (1 : ℝ) / 2 ^ 350 = 2 * (1 / 2 ^ 351) := by
    rw [show (351 : ℕ) = 350 + 1 by norm_num, pow_add]; field_simp
  have q0 : (0 : ℝ) < 1 / 2 ^ 351 := by positivity
  have q1 : (1 : ℝ) / 2 ^ 351 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have k := abs_sub_abs_le_abs_sub (Y * F64.val (l (extF a))) (Y * g)
  have hη0 : F64.η ≤ 1 / 2 ^ 351 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  generalize hq : (1 : ℝ) / 2 ^ 351 = q at *
  generalize (1 : ℝ) / 2 ^ 369 = q' at *
  have fT : Fin64 (extF y * l (extF a)) := F64.mul_fin fY fL (by
    rw [vY]
    have : (2 : ℝ) ^ 136 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e : (2 : ℝ) ^ 136 = 2 * 2 ^ 135 := by norm_num
    refine le_trans ?_ this
    linarith only [k, e1, sz, t369, q1, e, show (4 : ℝ) ≤ 2 ^ 135 by norm_num, q0])
  refine ⟨fT, ?_⟩
  have r := F64.roundAt_err (Y * F64.val (l (extF a)))
  rw [← vY, ← F64.mul_val fT, vY] at r
  have hη : F64.η ≤ q := by exact hη0
  have hu' : F64.u = 1 / 2 ^ 53 := by unfold F64.u; norm_num
  rw [hu'] at r
  have := abs_sub_le (F64.val (extF y * l (extF a))) (Y * F64.val (l (extF a))) (Y * g)
  linarith only [this, r, hη, e1, k, t369, t351, q0, abs_nonneg (Y * g)]

/-- `e^x ≥ 2^n` from `n` up. -/
private theorem exp_big {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : (2 : ℝ) ^ n ≤ Real.exp x := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith only [this]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp x := Real.exp_le_exp.2 h

/-- `e^T - 1` against `e^t - 1` for `t ≤ 800`. -/
private theorem expm1_close {t T : ℝ} (h : |T - t| ≤ 1 / 2 ^ 48 * |t| + 1 / 2 ^ 350) (h8 : t ≤ 800) :
    |(Real.exp T - 1) - (Real.exp t - 1)| ≤ 1 / 2 ^ 37 * |Real.exp t - 1| + 1 / 2 ^ 348 := by
  have q1 : (1 : ℝ) / 2 ^ 350 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 2 ≤ 350 by norm_num)))
  have q2 : (1 : ℝ) / 2 ^ 348 = 4 * (1 / 2 ^ 350) := by
    rw [show (350 : ℕ) = 348 + 2 by norm_num, pow_add]; field_simp; norm_num
  have q0 : (0 : ℝ) < 1 / 2 ^ 350 := by positivity
  have q3 : (1 : ℝ) / 2 ^ 350 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [q2]
  generalize (1 : ℝ) / 2 ^ 350 = q at *
  have v0 := abs_nonneg (Real.exp t - 1)
  by_cases hb : |t| ≤ 1000
  · have k := expm1_arg (by positivity) q0.le h (by linarith only [h, hb, q1])
    have k1 := mul_le_mul_of_nonneg_right (by linarith only [hb] : 1 + |t| ≤ 1001) v0
    have k2 := mul_le_mul_of_nonneg_right q3 v0
    linarith only [k, k1, k2, v0, q0]
  · -- `t < -1000`: both exponentials vanish
    have ht : t < -1000 := by
      rcases abs_cases t with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] at hb <;> linarith only [hb, h8]
    rw [abs_of_neg (by linarith only [ht] : t < 0)] at h
    have hT : T ≤ -900 := by linarith only [(abs_le.1 h).2, ht, q1]
    have b : ∀ {x : ℝ}, x ≤ -900 → Real.exp x ≤ 1 / 2 ^ 45 := fun {x} hx => by
      have h1 := exp_big (x := -x) (n := 45) (by push_cast; linarith only [hx])
      rw [Real.exp_neg] at h1
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rwa [mul_inv_cancel₀ (Real.exp_pos x).ne'] at this
    have b1 := b hT
    have b2 := b (x := t) (by linarith only [ht])
    have p1 := Real.exp_pos T
    have p2 := Real.exp_pos t
    have w : 1 / 2 ≤ |Real.exp t - 1| := by
      rw [abs_of_neg (by linarith only [b2])]; linarith only [b2]
    have : |(Real.exp T - 1) - (Real.exp t - 1)| ≤ 1 / 2 ^ 45 := by
      rw [abs_le]; constructor <;> linarith only [b1, b2, p1, p2]
    linarith only [this, w, q0]

/-- **The kernel.** -/
theorem ker_close {e l : Binary64 → Binary64} (he : Mathri.Expm1.Expm1Spec64 e 17)
    (hl : Mathri.Log.LogSpec64 l 3) {a y : Binary32} (fa : Fin32 a) (fy : Fin32 y) (ha : 0 < val a) :
    (Fin64 (ker e l a y) ∧ |F64.val (ker e l a y) - (val a ^ val y - 1)| ≤
        1 / 2 ^ 32 * |val a ^ val y - 1| + 1 / 2 ^ 300) ∨
      (ker e l a y = F64.inf64 ∧ 2 ^ 200 ≤ val a ^ val y - 1) := by
  obtain ⟨fT, eT⟩ := arg_close hl fa fy ha
  rw [Real.rpow_def_of_pos ha, mul_comm (Real.log (val a))]
  unfold ker
  set T := extF y * l (extF a)
  set t := val y * Real.log (val a)
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have q1 : (1 : ℝ) / 2 ^ 350 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have big : 700 ≤ t → 2 ^ 200 ≤ Real.exp t - 1 := fun h => by
    have := exp_big (x := t) (n := 201) (by push_cast; linarith only [h])
    rw [pow_succ] at this
    linarith only [this, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 200)]
  rcases le_or_gt (1024 * Real.log 2) (F64.val T) with hT | hT
  · right
    refine ⟨he.2.1 T fT hT, big ?_⟩
    have h1 := (abs_le.1 eT).2
    rcases abs_cases t with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [c] at h1 <;> linarith only [h1, hT, l1, q1, d]
  · left
    obtain ⟨fE, eE⟩ := he.1 T fT hT
    refine ⟨fE, ?_⟩
    have h8 : t ≤ 800 := by
      have h1 := (abs_le.1 eT).1
      rcases abs_cases t with ⟨c, -⟩ | ⟨c, d⟩
      · rw [c] at h1; linarith only [h1, hT, l2, q1]
      · linarith only [d]
    have k := expm1_close eT h8
    have hu := Mathri.F64.ulp_le_add (Real.exp (F64.val T) - 1)
    rw [show (2 : ℝ) ^ (17 : ℤ) = 2 ^ 17 by norm_num] at eE
    have q5 : (2 : ℝ) ^ 17 * (1 / 2 ^ 500) ≤ 1 / 2 ^ 348 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have q6 : (1 : ℝ) / 2 ^ 348 ≤ 1 / 2 ^ 300 / 4 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    have q7 : (0 : ℝ) < 1 / 2 ^ 348 := by positivity
    generalize (1 : ℝ) / 2 ^ 300 = z at *
    generalize (1 : ℝ) / 2 ^ 348 = w at *
    generalize (1 : ℝ) / 2 ^ 500 = r at *
    have s := abs_sub_abs_le_abs_sub (Real.exp (F64.val T) - 1) (Real.exp t - 1)
    have m := abs_sub_le (F64.val (e T)) (Real.exp (F64.val T) - 1) (Real.exp t - 1)
    have v0 := abs_nonneg (Real.exp t - 1)
    linarith only [s, m, v0, eE, hu, k, q5, q6, q7]

end Mathri.Special.Powm1.F32
