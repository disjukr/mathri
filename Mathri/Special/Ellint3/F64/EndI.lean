/-
Parts of the arithmetic of the end of the binary64 `ellint_3` (`Mathri.Special.Ellint3.F64.EndE`): its constant, its roundings, the sum of
the errors, and the inverse of the high part of `W` (`endI_ok`).
-/
module

public import Mathri.Special.F64.WpMore
public import Mathri.Special.F64.Plain
import Mathri.F64.Exact
import Mathri.F64.Sqrt
import Mathri.Special.F64.RootScale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.RootFaithful FloatLib.Floats

set_option exponentiation.threshold 2000

namespace EndI

theorem rl {v Z : ℝ} (h : |v - Z| ≤ 1 / 2 ^ 53 * |Z| + 1 / 2 ^ 1000) (hZ : 1 / 2 ^ 800 ≤ |Z|) : ∃ d, |d| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 ∧ v = Z * (1 + d) := by
  obtain ⟨d, h1, h2⟩ := wp_rnd (τ := 1) hZ (mul_one Z).symm h
  exact ⟨d, h1.trans (by norm_num), h2⟩

theorem c5 : ∃ d, |d| ≤ (28 / 100) / 2 ^ 53 ∧ val (d64 0x400dd072035297c2) = 5 * √5 / 3 * (1 + d) ∧ Fin64 (d64 0x400dd072035297c2) := by
  have h := of_decodes (w := 0x400dd072035297c2) (q := 4195981212601313 / 1125899906842624) (by decide +kernel)
  have a : (223606797749978969640 / 10 ^ 20 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √5 ≤ (223606797749978969641 / 10 ^ 20 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have k : 0 < 5 * √5 / 3 := by linarith only [a]
  refine ⟨(4195981212601313 / 1125899906842624 - 5 * √5 / 3) / (5 * √5 / 3), ?_, ?_, h.1⟩
  · rw [abs_div, abs_of_pos k, div_le_iff₀ k, abs_le]
    constructor <;> linarith only [a, b]
  · rw [h.2]; push_cast; field_simp; ring

/-- `(1 + x)^(-3/2)`. -/
theorem p32 {x : ℝ} (h : |x| ≤ 1 / 2 ^ 42) : ∃ ρ, |ρ| ≤ 1 / 2 ^ 80 ∧ (1 - 3 / 2 * x + ρ) * ((1 + x) * √(1 + x)) = 1 := by
  have h' := abs_le.1 h
  have p : 0 < 1 + x := by linarith only [h'.1]
  have s0 := Real.sqrt_pos.2 p
  have ss := Real.mul_self_sqrt p.le
  set s := √(1 + x)
  obtain ⟨c, hc⟩ : ∃ c, c = s - 1 := ⟨_, rfl⟩
  have e : c * (c + 2) = x := by rw [hc]; linear_combination ss
  have c0 : -(1 : ℝ) < c := by rw [hc]; linarith only [s0]
  have ca : |c| ≤ 1 / 2 ^ 42 := by
    have := congrArg abs e
    rw [abs_mul, abs_of_pos (by linarith only [c0] : 0 < c + 2)] at this
    have := mul_le_mul_of_nonneg_left (by linarith only [c0] : (1 : ℝ) ≤ c + 2) (abs_nonneg c)
    linarith only [this, h, ‹|c| * (c + 2) = |x|›]
  have cc := wp_bmul ca ca
  have ccc := wp_bmul cc ca
  have c4 := wp_bmul cc cc
  have c5 := wp_bmul c4 ca
  have q : 0 < (1 + x) * s := mul_pos p s0
  refine ⟨((1 + x) * s)⁻¹ - (1 - 3 / 2 * x), ?_, by field_simp; ring⟩
  have k : (((1 + x) * s)⁻¹ - (1 - 3 / 2 * x)) * ((1 + x) * s) = 15 / 2 * (c * c) + 25 / 2 * (c * c * c) + 15 / 2 * (c * c * (c * c)) + 3 / 2 * (c * c * (c * c) * c) := by
    rw [sub_mul, inv_mul_cancel₀ q.ne', ← ss, show s = 1 + c by rw [hc]; ring, show x = c * (c + 2) from e.symm]; ring
  have q1 : 1 / 2 ≤ (1 + x) * s := by
    have a := abs_le.1 ca
    have : 9 / 10 ≤ s := by rw [show s = 1 + c by rw [hc]; ring]; linarith only [a.1]
    exact (by norm_num : (1 : ℝ) / 2 ≤ 9 / 10 * (9 / 10)).trans (mul_le_mul (by linarith only [h'.1]) this (by norm_num) p.le)
  have := congrArg abs k
  rw [abs_mul, abs_of_pos q] at this
  have m := mul_le_mul_of_nonneg_left q1 (abs_nonneg (((1 + x) * s)⁻¹ - (1 - 3 / 2 * x)))
  have g : |15 / 2 * (c * c) + 25 / 2 * (c * c * c) + 15 / 2 * (c * c * (c * c)) + 3 / 2 * (c * c * (c * c) * c)| ≤ 1 / 2 ^ 81 := by
    have a := abs_le.1 cc; have b := abs_le.1 ccc; have d := abs_le.1 c4; have e := abs_le.1 c5
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, d.1, d.2, e.1, e.2]
  linarith only [this, m, g]

/-- The four roundings. -/
theorem four {d1 d2 d3 dC a : ℝ} (h1 : |d1| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53) (h2 : |d2| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53)
    (h3 : |d3| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53) (hC : |dC| ≤ (28 / 100) / 2 ^ 53) (h : (1 + a) * ((1 + d1) * (1 + d2)) = (1 + dC) * (1 + d3)) :
    |a| ≤ (329 / 100) / 2 ^ 53 := by
  have m1 := abs_le.1 (wp_bmul h1 h2)
  have m2 := abs_le.1 (wp_bmul hC h3)
  have a1 := abs_le.1 h1; have a2 := abs_le.1 h2; have a3 := abs_le.1 h3; have a4 := abs_le.1 hC
  have k : a * (1 + (d1 + d2 + d1 * d2)) = dC + d3 + dC * d3 - (d1 + d2 + d1 * d2) := by linear_combination h
  have p : 1 - 1 / 2 ^ 50 ≤ 1 + (d1 + d2 + d1 * d2) := by linarith only [m1.1, a1.1, a2.1]
  have := congrArg abs k
  rw [abs_mul, abs_of_pos (by linarith only [p] : 0 < 1 + (d1 + d2 + d1 * d2))] at this
  have m := mul_le_mul_of_nonneg_left p (abs_nonneg a)
  have g : |dC + d3 + dC * d3 - (d1 + d2 + d1 * d2)| ≤ (3285 / 1000) / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, m2.1, m2.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  linarith only [this, m, g]

/-- The sum of the errors. -/
theorem sum_err {x x2 κ a ρ g d δ φ : ℝ} (hκ : |x + x2| ≤ κ) (h2 : |x2| ≤ 1 / 2 ^ 45) (h1 : |x| ≤ 1 / 2 ^ 44) (hρ : |ρ| ≤ 1 / 2 ^ 80)
    (ha : |a| ≤ (329 / 100) / 2 ^ 53) (hg : |g + 3 / 2 * x2 - φ| ≤ δ) (hδ : δ ≤ 1 / 2 ^ 50) (gd : |d| ≤ 1 / 2 ^ 63) (hφ : |φ| ≤ 1 / 2 ^ 12) :
    |(1 - 3 / 2 * x + ρ) * (1 + a) * (1 + (g + d)) - (1 + φ)| ≤ 3 / 2 * κ + δ + (36 / 10) / 2 ^ 53 := by
  have g1 : |g| ≤ 1 / 2 ^ 11 := by
    have a := abs_le.1 hg; have b := abs_le.1 h2; have c := abs_le.1 hφ
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, hδ]
  have xg := wp_bmul h1 hφ
  obtain ⟨r, hr⟩ : ∃ r, r = g + 3 / 2 * x2 - φ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 3 / 2 * x2 := ⟨_, rfl⟩
  have r1 : |r| ≤ 1 / 2 ^ 50 := by rw [hr]; exact hg.trans hδ
  have xr := wp_bmul h1 r1
  have t1 : |t| ≤ 1 / 2 ^ 44 := by rw [ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [h2]
  have xt := wp_bmul h1 t1
  have p1 : |-(3 / 2) * x + ρ| ≤ 1 / 2 ^ 43 := by
    have a := abs_le.1 h1; have b := abs_le.1 hρ
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
  have g2 : |g + d| ≤ 1 / 2 ^ 10 := (abs_add_le _ _).trans (by linarith only [g1, gd])
  have ρg := wp_bmul hρ g2
  have pa := wp_bmul p1 ha
  have ag := wp_bmul ha g2
  have pag := wp_bmul p1 ag
  have xgd := wp_bmul h1 gd
  have e : (1 - 3 / 2 * x + ρ) * (1 + a) * (1 + (g + d)) - (1 + φ) = -(3 / 2) * (x + x2) + r + a + ρ + d + ρ * (g + d)
      - 3 / 2 * (x * φ + x * r - x * t + x * d) + (-(3 / 2) * x + ρ) * a + a * (g + d) + (-(3 / 2) * x + ρ) * (a * (g + d)) := by
    rw [hr, ht]; ring
  rw [e]
  rw [← hr] at hg
  have b1 := abs_le.1 hκ; have b2 := abs_le.1 hg; have b3 := abs_le.1 ha; have b4 := abs_le.1 hρ; have b5 := abs_le.1 gd; have b6 := abs_le.1 ρg
  have b7 := abs_le.1 xg; have b8 := abs_le.1 xr; have b9 := abs_le.1 xt; have c1 := abs_le.1 xgd; have c2 := abs_le.1 pa; have c3 := abs_le.1 ag
  have c4 := abs_le.1 pag
  rw [abs_le]
  constructor
  · linarith only [b1.2, b2.1, b3.1, b4.1, b5.1, b6.1, b7.2, b8.2, b9.1, c1.2, c2.1, c3.1, c4.1]
  · linarith only [b1.1, b2.2, b3.2, b4.2, b5.2, b6.2, b7.1, b8.1, b9.2, c1.1, c2.2, c3.2, c4.2]

end EndI

open EndI

variable {k l : ℝ} {n m : ℕ} {W φ δ : ℝ} {B : Pair}

/-- The inverse of the high part. -/
theorem endI_ok (h : Wp k l m B W) (W0 : 1 ≤ W) (W1 : W ≤ 2 ^ 24) (hk : k ≤ 2 ^ 46) (hl : l ≤ 2 ^ 8) :
    Fin64 (d64 0x3ff0000000000000 / B.1) ∧ |val (d64 0x3ff0000000000000 / B.1) - 1 / W| ≤ (l + 2) / 2 ^ 53 * (1 / W) := by
  have W0' : 0 < W := by linarith only [W0]
  obtain ⟨x, x2, h2, h1, e1, -⟩ := h.parts W0'.ne'
  have x1 := wp_hd h2 h1 ((div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num)) (wp_capk (hk.trans (by norm_num)))
  obtain ⟨fo, vo⟩ := dq_one_ok
  have l0 : 0 ≤ l / 2 ^ 53 := (abs_nonneg _).trans h2
  have x3 : |x| ≤ (l + 1 / 2) / 2 ^ 53 := by
    have := abs_sub (x + x2) x2
    rw [add_sub_cancel_right] at this
    have a : k / 2 ^ 100 ≤ (1 / 2) / 2 ^ 53 := (div_le_div_of_nonneg_right hk (by positivity)).trans (by norm_num)
    rw [add_div]
    linarith only [this, h1, h2, a]
  have x1' : |x| ≤ 1 / 2 ^ 44 := by
    have := abs_sub (x + x2) x2
    rw [add_sub_cancel_right] at this
    have a := wp_capk (hk.trans (by norm_num : (2 : ℝ) ^ 46 ≤ 2 ^ 47))
    have b : l / 2 ^ 53 ≤ 1 / 2 ^ 45 := (div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num)
    linarith only [this, h1, h2, a, b]
  have a := abs_le.1 x1'
  have q : 0 < 1 + x := by linarith only [a.1]
  have iW : 0 < 1 / W := by positivity
  have iW1 : 1 / W ≤ 1 := by rw [div_le_one W0']; exact W0
  have iW2 : (1 : ℝ) / 2 ^ 24 ≤ 1 / W := one_div_le_one_div_of_le W0' W1
  have b0 : val B.1 ≠ 0 := by rw [e1]; positivity
  have v : val (d64 0x3ff0000000000000) / val B.1 = 1 / W * (1 + x)⁻¹ := by rw [vo, e1]; field_simp
  have t : |(1 + x)⁻¹ - 1| ≤ (l + 1 / 2) / 2 ^ 53 + (1 / 4) / 2 ^ 53 := by
    rw [show (1 + x)⁻¹ - 1 = -x / (1 + x) by field_simp; ring, abs_div, abs_neg, abs_of_pos q, div_le_iff₀ q]
    have b : l / 2 ^ 53 ≤ 1 / 2 ^ 45 := (div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num)
    have c : 0 ≤ (l + 1 / 2) / 2 ^ 53 + (1 / 4) / 2 ^ 53 := by linarith only [l0]
    have d := mul_le_mul_of_nonneg_left (by linarith only [a.1] : 1 - 1 / 2 ^ 44 ≤ 1 + x) c
    linarith only [d, x3, b, l0]
  have t' := abs_le.1 t
  have z0 : 0 < (1 + x)⁻¹ := inv_pos.2 q
  have lb : l / 2 ^ 53 ≤ 1 / 2 ^ 45 := (div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num)
  have m1 := mul_le_mul_of_nonneg_left (show (1 + x)⁻¹ ≤ 17 / 16 by linarith only [t'.2, lb]) iW.le
  obtain ⟨f, e⟩ := op_quo fo h.fh b0 (by rw [v, abs_of_pos (mul_pos iW z0)]; linarith only [m1, iW1, iW, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000)])
  refine ⟨f, ?_⟩
  rw [v, abs_of_pos (mul_pos iW z0)] at e
  have := abs_add_le (val (d64 0x3ff0000000000000 / B.1) - 1 / W * (1 + x)⁻¹) (1 / W * ((1 + x)⁻¹ - 1))
  rw [show val (d64 0x3ff0000000000000 / B.1) - 1 / W * (1 + x)⁻¹ + 1 / W * ((1 + x)⁻¹ - 1) = val (d64 0x3ff0000000000000 / B.1) - 1 / W by ring, abs_mul (1 / W), abs_of_pos iW] at this
  have m2 := mul_le_mul_of_nonneg_left t iW.le
  linarith only [this, m1, m2, e, iW2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * (1 / 2 ^ 24))]

end Mathri.Special.Ellint3.F64
