/-
Relative errors of single operations on doubles: `Rl a A e` says that `a` is within `e·2^-53·A` of `A > 0`. A product, a quotient and a square root
add the errors of what they are computed from and one rounding, but for `2^-30` of a unit.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `a = A·(1 + δ)`, `|δ| ≤ e·2^-53`, `A > 0`. -/
structure Rl (a : Binary64) (A e : ℝ) : Prop where
  f : Fin64 a
  p : 0 < A
  e : |val a - A| ≤ e / 2 ^ 53 * A

variable {a b : Binary64} {A B α β γ : ℝ}

theorem Rl.mono (h : Rl a A α) (h1 : α ≤ γ) : Rl a A γ :=
  ⟨h.f, h.p, h.e.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) h.p.le)⟩

theorem Rl.nn (h : Rl a A α) : 0 ≤ α := by
  have a := (abs_nonneg _).trans h.e
  by_contra c
  exact absurd a (not_le.2 (mul_neg_of_neg_of_pos (by linarith only [c]) h.p))

theorem Rl.exact (f : Fin64 a) (p : 0 < val a) : Rl a (val a) 0 := ⟨f, p, by rw [sub_self, abs_zero]; simp⟩

/-- The bounds of the value. -/
theorem Rl.bd (h : Rl a A α) (hα : α ≤ 2 ^ 10) : (1 - 1 / 2 ^ 43) * A ≤ val a ∧ val a ≤ (1 + 1 / 2 ^ 43) * A := by
  have q := abs_le.1 (h.e.trans (mul_le_mul_of_nonneg_right (by linarith only [hα] : α / 2 ^ 53 ≤ 1 / 2 ^ 43) h.p.le))
  constructor <;> linarith only [q.1, q.2]

theorem Rl.pos (h : Rl a A α) (hα : α ≤ 2 ^ 10) : 0 < val a := lt_of_lt_of_le (mul_pos (by norm_num) h.p) (h.bd hα).1

/-- A rounding of a number near `Z`. -/
theorem rl_round {r z Z e : ℝ} (hr : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z - Z| ≤ e / 2 ^ 53 * Z) (he : e ≤ 2 ^ 12) (Z0 : 1 / 2 ^ 900 ≤ Z) :
    |r - Z| ≤ (e + 1 + 1 / 2 ^ 40) / 2 ^ 53 * Z := by
  have p : 0 < Z := lt_of_lt_of_le (by positivity) Z0
  have t := abs_sub_abs_le_abs_sub z Z
  rw [abs_of_pos p] at t
  have s := abs_sub_le r z Z
  have k := mul_le_mul_of_nonneg_right he p.le
  have u : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 97 * Z := by
    have := mul_le_mul_of_nonneg_left Z0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 97)
    refine le_trans ?_ this; norm_num
  linarith only [hr, hz, t, s, k, u, p]

private theorem prod_near {x y : ℝ} (A0 : 0 < A) (B0 : 0 < B) (hx : |x - A| ≤ α / 2 ^ 53 * A) (hy : |y - B| ≤ β / 2 ^ 53 * B) (a0 : 0 ≤ α) (b0 : 0 ≤ β)
    (a1 : α ≤ 2 ^ 10) (b1 : β ≤ 2 ^ 10) : |x * y - A * B| ≤ (α + β + 1 / 2 ^ 33) / 2 ^ 53 * (A * B) := by
  rw [show x * y - A * B = (x - A) * (y - B) + (A * (y - B) + (x - A) * B) by ring]
  have h1 : |(x - A) * (y - B)| ≤ (α / 2 ^ 53 * A) * (β / 2 ^ 53 * B) := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have h2 : |A * (y - B)| ≤ A * (β / 2 ^ 53 * B) := by rw [abs_mul, abs_of_pos A0]; exact mul_le_mul_of_nonneg_left hy A0.le
  have h3 : |(x - A) * B| ≤ α / 2 ^ 53 * A * B := by rw [abs_mul, abs_of_pos B0]; exact mul_le_mul_of_nonneg_right hx B0.le
  have AB := mul_pos A0 B0
  have h4 : α * β * (A * B) ≤ 2 ^ 20 * (A * B) := mul_le_mul_of_nonneg_right ((mul_le_mul a1 b1 b0 (by norm_num)).trans (by norm_num)) AB.le
  refine (abs_add_le _ _).trans ((add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3))).trans ?_)
  linarith only [h4]

theorem Rl.mul (ha : Rl a A α) (hb : Rl b B β) (a1 : α ≤ 2 ^ 10) (b1 : β ≤ 2 ^ 10) (l : 1 / 2 ^ 900 ≤ A * B) (u : A * B ≤ 2 ^ 900)
    (h : α + β + 1 + 1 / 2 ^ 30 ≤ γ) : Rl (a * b) (A * B) γ := by
  have p := prod_near ha.p hb.p ha.e hb.e ha.nn hb.nn a1 b1
  have AB := mul_pos ha.p hb.p
  have t := abs_sub_abs_le_abs_sub (val a * val b) (A * B)
  rw [abs_of_pos AB] at t
  have k := mul_le_mul_of_nonneg_right (add_le_add a1 b1) AB.le
  obtain ⟨f, -, e⟩ := op_mul ha.f hb.f (by linarith only [t, p, k, u, AB, (by norm_num : (2 : ℝ) ^ 900 * 4 ≤ 2 ^ 1000)])
  exact ⟨f, AB, (rl_round e p (by linarith only [a1, b1]) l).trans (mul_le_mul_of_nonneg_right (by linarith only [h]) AB.le)⟩

private theorem quo_near {x y : ℝ} (A0 : 0 < A) (B0 : 0 < B) (hx : |x - A| ≤ α / 2 ^ 53 * A) (hy : |y - B| ≤ β / 2 ^ 53 * B) (a0 : 0 ≤ α) (b0 : 0 ≤ β)
    (a1 : α ≤ 2 ^ 9) (b1 : β ≤ 2 ^ 9) (hv : (1 - 1 / 2 ^ 43) * B ≤ y) : |x / y - A / B| ≤ (α + β + 1 / 2 ^ 32) / 2 ^ 53 * (A / B) := by
  have y0 : 0 < y := lt_of_lt_of_le (mul_pos (by norm_num) B0) hv
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A / B := ⟨_, rfl⟩
  have Q0 : 0 < Q := hQ ▸ div_pos A0 B0
  have e : A = Q * B := by rw [hQ]; field_simp
  rw [← hQ, show x / y - Q = (x - A - Q * (y - B)) / y by rw [e]; field_simp; ring, abs_div, abs_of_pos y0, div_le_iff₀ y0]
  have t := (abs_sub (x - A) (Q * (y - B))).trans (add_le_add hx (le_of_eq (abs_mul _ _)))
  rw [abs_of_pos Q0, e] at t
  rw [e]
  have t2 := mul_le_mul_of_nonneg_left hy Q0.le
  have QB := mul_pos Q0 B0
  have k := mul_le_mul_of_nonneg_right (add_le_add a1 b1) QB.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (α + β + 1 / 2 ^ 32) / 2 ^ 53 * Q))
  linarith only [t, t2, k, QB]

theorem Rl.div (ha : Rl a A α) (hb : Rl b B β) (a1 : α ≤ 2 ^ 9) (b1 : β ≤ 2 ^ 9) (l : 1 / 2 ^ 900 ≤ A / B) (u : A / B ≤ 2 ^ 900)
    (h : α + β + 1 + 1 / 2 ^ 30 ≤ γ) : Rl (a / b) (A / B) γ := by
  have B0 := hb.p
  have hv := hb.pos (b1.trans (by norm_num))
  have bb := (hb.bd (b1.trans (by norm_num))).1
  have AB := div_pos ha.p hb.p
  have p := quo_near ha.p hb.p ha.e hb.e ha.nn hb.nn a1 b1 bb
  have t := abs_sub_abs_le_abs_sub (val a / val b) (A / B)
  rw [abs_of_pos AB] at t
  have k := mul_le_mul_of_nonneg_right (add_le_add a1 b1) AB.le
  have f := div_fin ha.f hb.f hv.ne' (le_trans (by linarith only [t, p, k, u, AB, (by norm_num : (2 : ℝ) ^ 900 * 4 ≤ 2 ^ 1000)] : _ ≤ (2 : ℝ) ^ 1000)
    (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have e := Mathri.F64.rerr (val a / val b)
  rw [← div_val hb.f f] at e
  exact ⟨f, AB, (rl_round e p (by linarith only [a1, b1]) l).trans (mul_le_mul_of_nonneg_right (by linarith only [h]) AB.le)⟩

theorem Rl.sqrt (ha : Rl a A α) (a1 : α ≤ 2 ^ 10) (l : 1 / 2 ^ 900 ≤ A) (h : α / 2 + 1 + 1 / 2 ^ 30 ≤ γ) : Rl (ExecFloat.Binary.sqrt a) √A γ := by
  have v0 := ha.pos a1
  have f := sqrt_fin ha.f v0.le
  have e := Mathri.F64.rerr √(val a)
  rw [← sqrt_val ha.f v0.le] at e
  have s0 : 0 < √A := Real.sqrt_pos.2 ha.p
  have s1 : 0 < √(val a) := Real.sqrt_pos.2 v0
  have q0 : √A ^ 2 = A := Real.sq_sqrt ha.p.le
  have q1 : √(val a) ^ 2 = val a := Real.sq_sqrt v0.le
  have b := (ha.bd a1).1
  have g : (1 - 1 / 2 ^ 43) * √A ≤ √(val a) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, q0]
    refine le_trans (mul_le_mul_of_nonneg_right (by norm_num) ha.p.le) b
  have p : |√(val a) - √A| ≤ (α / 2 + 1 / 2 ^ 33) / 2 ^ 53 * √A := by
    have e : (√(val a) - √A) * (√(val a) + √A) = val a - A := by rw [← q0, ← q1, Real.sqrt_sq s0.le, Real.sqrt_sq s1.le]; ring
    have S : 0 < √(val a) + √A := by positivity
    have h' : |√(val a) - √A| * (√(val a) + √A) ≤ α / 2 ^ 53 * (√A * √A) := by
      rw [← abs_of_pos S, ← abs_mul, e, ← sq, q0]; exact ha.e
    refine le_of_mul_le_mul_right (h'.trans ?_) S
    have n := ha.nn
    have k0 : 0 ≤ (α / 2 + 1 / 2 ^ 33) / 2 ^ 53 * √A := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left g √A) k0)
    have k := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ √A * √A)
    have z : 0 < √A * √A := by positivity
    linarith only [k, z]
  refine ⟨f, s0, (rl_round e p (by linarith only [a1]) ?_).trans (mul_le_mul_of_nonneg_right (by linarith only [h]) s0.le)⟩
  refine Real.le_sqrt_of_sq_le (le_trans ?_ l)
  norm_num

end Mathri.Special.BesselN.F64
