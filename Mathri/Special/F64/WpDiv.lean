/-
The quotient and the square root of the pairs of `Mathri.Special.F64.Wp` (`Wp.div`, `Wp.sqrt`).
-/
module

public import Mathri.Special.F64.WpDivc
import Mathri.F64.Sqrt
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j l i : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- **The quotient.** -/
theorem Wp.div (b : Bool) (hp : Wp k l n p X) (hq : Wp j i m q Y) (hk : k ≤ 2 ^ 47) (hj : j ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hi : i ≤ 2 ^ 10)
    (hnm : n + m ≤ 470) (X0 : X ≠ 0) (Y0 : Y ≠ 0) :
    Wp (k + j + 2 ^ 17) (l + i + 4) (n + m) (pDiv b p q) (X / Y) := by
  obtain ⟨-, x1, x3⟩ := hp.nz X0
  obtain ⟨-, y1, y3⟩ := hq.nz Y0
  have Y0' : 0 < |Y| := abs_pos.2 Y0
  have yi : 1 / 2 ^ m ≤ |Y⁻¹| ∧ |Y⁻¹| ≤ 2 ^ m := by
    rw [abs_inv, ← one_div]
    exact ⟨one_div_le_one_div_of_le Y0' y3, by rw [one_div_le Y0' (by positivity)]; exact y1⟩
  obtain ⟨z1, z2⟩ := wp_size_mul ⟨X0, x1, x3⟩ ⟨inv_ne_zero Y0, yi.1, yi.2⟩
  exact hp.divc b hq hk hj hl hi (by omega) (by omega) hnm X0 Y0 z1 z2

/-- `√(1 + x)`. -/
private theorem root_near {x : ℝ} (h : |x| ≤ 1 / 2 ^ 42) : √(1 + x) * √(1 + x) = 1 + x ∧ |√(1 + x) - 1| ≤ 1 / 2 ^ 42 := by
  have x' := abs_le.1 h
  have p0 : 0 < 1 + x := by linarith only [x'.1]
  have ww : √(1 + x) * √(1 + x) = 1 + x := Real.mul_self_sqrt p0.le
  have w0 : 0 < √(1 + x) := Real.sqrt_pos.2 p0
  refine ⟨ww, ?_⟩
  have e : (√(1 + x) - 1) * (√(1 + x) + 1) = x := by linear_combination ww
  have e' : |√(1 + x) - 1| * (√(1 + x) + 1) = |x| := by
    rw [← abs_of_pos (show 0 < √(1 + x) + 1 by linarith only [w0]), ← abs_mul, e]
  have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ √(1 + x) + 1 by linarith only [w0]) (abs_nonneg (√(1 + x) - 1))
  linarith only [this, e', h]

/-- Sizes of a root and of its reciprocal. -/
private theorem root_size (X0 : 0 < X) (h1 : 1 / 2 ^ n ≤ X) (h2 : X ≤ 2 ^ n) :
    (1 / 2 ^ n ≤ √X ∧ √X ≤ 2 ^ n) ∧ 1 / 2 ^ n ≤ (√X)⁻¹ ∧ (√X)⁻¹ ≤ 2 ^ n := by
  have T1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have R0 : 0 < √X := Real.sqrt_pos.2 X0
  have r1 : 1 / 2 ^ n ≤ √X := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h1)
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by positivity)]; exact T1)
  have r2 : √X ≤ 2 ^ n := Real.sqrt_le_iff.2 ⟨by positivity, h2.trans (by rw [sq]; exact le_mul_of_one_le_left (by positivity) T1)⟩
  exact ⟨⟨r1, r2⟩, by rw [← one_div]; exact one_div_le_one_div_of_le R0 r2, by rw [inv_le_comm₀ R0 (by positivity), ← one_div]; exact r1⟩

private theorem small_mul {Z t : ℝ} (hZ : |Z| ≤ 2 ^ 470) (ht : |t| ≤ 2) : |Z * t| ≤ 2 ^ 1000 := by
  rw [abs_mul]
  have := mul_le_mul hZ ht (abs_nonneg _) (by positivity)
  linarith only [this, (by norm_num : (2 : ℝ) ^ 470 * 2 ≤ 2 ^ 1000)]

/-- The root of the high part. -/
private theorem root_head {a : Binary64} {x : ℝ} (fa : Fin64 a) (X0 : 0 < X) (ex : val a = X * (1 + x)) (hx : |x| ≤ 1 / 2 ^ 42)
    (h1 : 1 / 2 ^ 470 ≤ √X) (h2 : √X ≤ 2 ^ 470) : ∃ ρ, Fin64 (ExecFloat.Binary.sqrt a) ∧ val (ExecFloat.Binary.sqrt a) = √X * ρ ∧
      |ρ - 1| ≤ 1 / 2 ^ 41 ∧ |(1 + x) - ρ * ρ| ≤ (2 + 1 / 2 ^ 30) / 2 ^ 53 ∧
      1 / 2 ^ 480 ≤ |val (ExecFloat.Binary.sqrt a)| ∧ |val (ExecFloat.Binary.sqrt a)| ≤ 2 ^ 500 := by
  obtain ⟨ww, w1⟩ := root_near hx
  set w := √(1 + x) with hw
  have x' := abs_le.1 hx
  have w' := abs_le.1 w1
  have p0 : 0 < 1 + x := by linarith only [x'.1]
  have w0 : 0 < w := Real.sqrt_pos.2 p0
  have R0 : 0 < √X := Real.sqrt_pos.2 X0
  have aR : |√X| = √X := abs_of_pos R0
  have aw : |w| ≤ 1 + 1 / 2 ^ 42 := by rw [abs_of_pos w0]; linarith only [w'.2]
  have h0 : 0 < val a := by rw [ex]; exact mul_pos X0 p0
  have es := sqrt_err fa h0.le
  have e1 : √(val a) = √X * w := by rw [ex, Real.sqrt_mul X0.le]
  have e2 : |val (ExecFloat.Binary.sqrt a) - √(val a)| ≤ 1 / 2 ^ 53 * |√(val a)| + 1 / 2 ^ 1000 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have := η_le'
    rw [show u = 1 / 2 ^ 53 by norm_num] at es
    linarith only [es, this]
  obtain ⟨d1, hd1, w2⟩ := wp_rnd (Z := √X) (τ := w) (by rw [aR]; exact (wp_two (by norm_num)).1.trans h1) e1 e2
  have hd1' : |d1| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 := by linarith only [hd1, aw]
  have d1' := abs_le.1 hd1'
  have ρ1 : |w + d1 - 1| ≤ 1 / 2 ^ 41 := by rw [abs_le]; constructor <;> linarith only [w'.1, w'.2, d1'.1, d1'.2]
  have ρ' := abs_le.1 ρ1
  refine ⟨w + d1, sqrt_fin fa h0.le, w2, ρ1, ?_, ?_, ?_⟩
  · have b1 := abs_le.1 (wp_bmul aw hd1')
    have b2 := abs_le.1 (wp_bmul hd1' hd1')
    rw [show 1 + x - (w + d1) * (w + d1) = -(2 * (w * d1)) - d1 * d1 by linear_combination (-1 : ℝ) * ww, abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2]
  · rw [w2, abs_mul, aR, abs_of_pos (by linarith only [ρ'.1] : 0 < w + d1)]
    have := mul_le_mul h1 (show 1 / 2 ≤ w + d1 by linarith only [ρ'.1]) (by norm_num) R0.le
    exact le_trans (by norm_num) this
  · rw [w2, abs_mul, aR, abs_of_pos (by linarith only [ρ'.1] : 0 < w + d1)]
    have := mul_le_mul h2 (show w + d1 ≤ 2 by linarith only [ρ'.2]) (by linarith only [ρ'.1]) (by positivity)
    linarith only [this, (by norm_num : (2 : ℝ) * 2 ^ 470 ≤ 2 ^ 500)]

/-- The end of the root: `(ρ + L)² = 1 + x + x₂ + small`. -/
private theorem root_end {x x2 κ a ρ g d3 d4 d5 d6 : ℝ} (ρ1 : |ρ - 1| ≤ 1 / 2 ^ 41) (hx : |x + x2| ≤ κ) (hκ : κ ≤ 1 / 2 ^ 53) (ha : a ≤ 1 / 2 ^ 43)
    (hg : g = (1 + x) - ρ * ρ + d3 + x2) (g4 : |g + d4| ≤ a + (2 + 1 / 2 ^ 19) / 2 ^ 53) (hd3 : |d3| ≤ 1 / 2 ^ 101) (hd4 : |d4| ≤ 1 / 2 ^ 95)
    (hd5 : |d5| ≤ 1 / 2 ^ 53) (hd6 : |d6| ≤ 1 / 2 ^ 95) (Lb : |(g + d4) * (1 / 2 * ρ⁻¹ + d5) + d6| ≤ a / 2 + 2 / 2 ^ 53) :
    |ρ + ((g + d4) * (1 / 2 * ρ⁻¹ + d5) + d6) - 1| ≤ κ / 2 + 2 ^ 15 / 2 ^ 100 := by
  have ρ' := abs_le.1 ρ1
  have ρ0 : 0 < ρ := by linarith only [ρ'.1]
  have aρ : |ρ| ≤ 1 + 1 / 2 ^ 41 := by rw [abs_of_pos ρ0]; linarith only [ρ'.2]
  have ρρ : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ ρ0.ne'
  set L := (g + d4) * (1 / 2 * ρ⁻¹ + d5) + d6 with hL
  set D := d3 + d4 + 2 * ((g + d4) * (ρ * d5)) + 2 * (ρ * d6) + L * L with hD
  have t : 2 * (ρ * L) = g + d4 + 2 * ((g + d4) * (ρ * d5)) + 2 * (ρ * d6) := by rw [hL]; linear_combination (g + d4) * ρρ
  have key : (ρ + L) * (ρ + L) = 1 + (x + x2) + D := by rw [hD]; linear_combination t + hg
  have L2 : |L| ≤ 1 / 2 ^ 43 := Lb.trans (by linarith only [ha])
  have Db : |D| ≤ 1 / 2 ^ 85 := by
    have b1 := abs_le.1 hd3
    have b3 := abs_le.1 hd4
    have b4 := abs_le.1 (wp_bmul (g4.trans (show _ ≤ (1 : ℝ) / 2 ^ 42 by linarith only [ha])) (wp_bmul aρ hd5))
    have b5 := abs_le.1 (wp_bmul aρ hd6)
    have b6 := abs_le.1 (wp_bmul L2 L2)
    rw [hD, abs_le]
    constructor <;> linarith only [b1.1, b1.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]
  have L' := abs_le.1 L2
  have pp : 0 < ρ + L + 1 := by linarith only [ρ'.1, L'.1]
  have ek : ρ + L - 1 = ((x + x2) + D) / (ρ + L + 1) := by rw [eq_div_iff pp.ne']; linear_combination key
  rw [ek, abs_div, abs_of_pos pp, div_le_iff₀ pp]
  refine (abs_add_le _ _).trans ?_
  have K0 : 0 ≤ κ := (abs_nonneg _).trans hx
  have h2 : 2 - 1 / 2 ^ 40 ≤ ρ + L + 1 := by linarith only [ρ'.1, L'.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ / 2 + 2 ^ 15 / 2 ^ 100 by positivity))
  linarith only [hx, Db, hκ, K0]

/-- **The square root.** -/
theorem Wp.sqrt (b : Bool) (hp : Wp k l n p X) (X0 : 0 < X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hn : n ≤ 470) :
    Wp (k / 2 + 2 ^ 15) (l / 2 + 2) n (pSqrt b p) √X := by
  obtain ⟨-, x1, x3⟩ := hp.nz X0.ne'
  obtain ⟨x, x2, hx2, hx, ex, ex2⟩ := hp.parts X0.ne'
  have R0 : 0 < √X := Real.sqrt_pos.2 X0
  have RR : √X * √X = X := Real.mul_self_sqrt X0.le
  rw [abs_of_pos X0] at x1 x3
  obtain ⟨⟨r1, r2⟩, i1, i2⟩ := root_size X0 x1 x3
  have aR : |√X| = √X := abs_of_pos R0
  have aI : |(√X)⁻¹| = (√X)⁻¹ := abs_of_pos (inv_pos.2 R0)
  have aX : |X| = X := abs_of_pos X0
  have p8 := (wp_two (show n ≤ 800 by omega)).1
  have p4 := wp_two hn
  have lc := wp_cap hl
  have l0 : 0 ≤ l / 2 ^ 53 := (abs_nonneg _).trans hx2
  have X1 : 1 / 2 ^ 800 ≤ |X| := by rw [aX]; exact p8.trans x1
  have X2 : |X| ≤ 2 ^ 470 := by rw [aX]; exact x3.trans p4.2
  obtain ⟨ρ, fs, w2, ρ1, hqv, rs⟩ := root_head hp.fh X0 ex (wp_hd hx2 hx lc (wp_capk hk)) (p4.1.trans r1) (r2.trans p4.2)
  have ρ' := abs_le.1 ρ1
  have ρ0 : 0 < ρ := by linarith only [ρ'.1]
  have aρ : |ρ| ≤ 1 + 1 / 2 ^ 41 := by rw [abs_of_pos ρ0]; linarith only [ρ'.2]
  set r := ExecFloat.Binary.sqrt p.1 with hr
  -- the residual
  obtain ⟨f3, d3, hd3, w3⟩ := res_rel b fs fs hp.fh (X := X) (s := ρ * ρ) (t := 1 + x) X1 (X2.trans (wp_two (by norm_num)).2)
    rs.1 rs.2 rs.1 rs.2 (by rw [w2]; linear_combination (ρ * ρ) * RR) ex (by have := wp_bmul aρ aρ; linarith only [this]) (hqv.trans (by norm_num))
  obtain ⟨g, hg⟩ : ∃ g, g = (1 + x) - ρ * ρ + d3 + x2 := ⟨_, rfl⟩
  have e4 : val (pRes b r r p.1) + val p.2 = X * g := by rw [w3, ex2, hg]; ring
  have gb : |g| ≤ (l + 2 + 1 / 2 ^ 20) / 2 ^ 53 := by
    have := abs_add_three ((1 + x) - ρ * ρ) d3 x2
    rw [hg]; linarith only [this, hqv, hd3, hx2]
  obtain ⟨f4, -, e4'⟩ := op_add f3 hp.fl (by rw [e4]; exact small_mul X2 (by linarith only [gb, lc]))
  obtain ⟨d4, hd4, w4⟩ := wp_rnd X1 e4 e4'
  have hd4' : |d4| ≤ 1 / 2 ^ 95 := by linarith only [hd4, gb, lc]
  have g4 : |g + d4| ≤ l / 2 ^ 53 + (2 + 1 / 2 ^ 19) / 2 ^ 53 := by
    have := abs_add_le g d4
    linarith only [this, gb, hd4']
  -- half the reciprocal of the root
  obtain ⟨fh, vh⟩ := dq_half_ok
  have r0 : val r ≠ 0 := by rw [w2]; exact (mul_pos R0 ρ0).ne'
  have ah : |1 / 2 * ρ⁻¹| ≤ (1 + 1 / 2 ^ 40) / 2 := by
    have : ρ⁻¹ ≤ 1 + 1 / 2 ^ 40 := by
      rw [inv_le_comm₀ ρ0 (by norm_num)]
      exact le_trans (by norm_num) (show 1 - 1 / 2 ^ 41 ≤ ρ by linarith only [ρ'.1])
    rw [abs_of_pos (mul_pos (by norm_num) (inv_pos.2 ρ0))]; linarith only [this]
  have e5 : val (d64 0x3fe0000000000000) / val r = (√X)⁻¹ * (1 / 2 * ρ⁻¹) := by rw [vh, w2]; field_simp
  obtain ⟨f5, e5'⟩ := op_quo fh fs r0 (by rw [e5]; exact small_mul (by rw [aI]; exact i2.trans p4.2) (by linarith only [ah]))
  obtain ⟨d5, hd5, w5⟩ := wp_rnd (Z := (√X)⁻¹) (by rw [aI]; exact p8.trans i1) e5 e5'
  have hd5' : |d5| ≤ 1 / 2 ^ 53 := by linarith only [hd5, ah]
  have a5 : |1 / 2 * ρ⁻¹ + d5| ≤ (1 + 1 / 2 ^ 39) / 2 := by
    have := abs_add_le (1 / 2 * ρ⁻¹) d5
    linarith only [this, ah, hd5']
  -- the low part
  have XI : X * (√X)⁻¹ = √X := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have e6 : val (pRes b r r p.1 + p.2) * val (d64 0x3fe0000000000000 / r) = √X * ((g + d4) * (1 / 2 * ρ⁻¹ + d5)) := by
    rw [w4, w5]; linear_combination ((g + d4) * (1 / 2 * ρ⁻¹ + d5)) * XI
  have a6 := wp_bmul g4 a5
  have a6' : |(g + d4) * (1 / 2 * ρ⁻¹ + d5)| ≤ l / 2 ^ 53 / 2 + 3 / 2 / 2 ^ 53 := by linarith only [a6, lc]
  obtain ⟨f6, -, e6'⟩ := op_mul f4 f5 (by rw [e6]; exact small_mul (by rw [aR]; exact r2.trans p4.2) (by linarith only [a6', lc]))
  obtain ⟨d6, hd6, w6⟩ := wp_rnd (Z := √X) (by rw [aR]; exact p8.trans r1) e6 e6'
  have hd6' : |d6| ≤ 1 / 2 ^ 95 := by linarith only [hd6, a6', lc]
  have Lb : |(g + d4) * (1 / 2 * ρ⁻¹ + d5) + d6| ≤ l / 2 ^ 53 / 2 + 2 / 2 ^ 53 := by
    have := abs_add_le ((g + d4) * (1 / 2 * ρ⁻¹ + d5)) d6
    linarith only [this, a6', hd6']
  refine ⟨fs, f6, .inr (by rw [aR]; exact r1), by rw [aR]; exact r2, ?_, ?_⟩
  · change |val ((pRes b r r p.1 + p.2) * (d64 0x3fe0000000000000 / r))| ≤ _
    rw [w6, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Lb.trans (le_of_eq (by ring))) (abs_nonneg _)
  · change |val r + val ((pRes b r r p.1 + p.2) * (d64 0x3fe0000000000000 / r)) - √X| ≤ _
    rw [w2, w6, ← mul_add, show ∀ t : ℝ, √X * t - √X = √X * (t - 1) by intro t; ring, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (root_end ρ1 hx (wp_capk hk) lc hg g4 hd3 hd4' hd5' hd6' Lb).trans (le_of_eq (by ring))

end Mathri.Special.F64
