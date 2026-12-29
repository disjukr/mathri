/-
The quotient of the pairs of `Mathri.Special.F64.Wp` by its own size (`Wp.divc`), and the residual of a quotient or a root (`res_rel`).
-/
module

public import Mathri.Special.F64.Wp
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j l i : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- `w - u·v` for `u·v` near `w`, relative to `X`. -/
theorem res_rel (b : Bool) {u v w : Binary64} (fu : Fin64 u) (fv : Fin64 v) (fw : Fin64 w) {X s t : ℝ} (hX : 1 / 2 ^ 800 ≤ |X|)
    (hX2 : |X| ≤ 2 ^ 800) (hu0 : 1 / 2 ^ 480 ≤ |val u|) (hu1 : |val u| ≤ 2 ^ 500) (hv0 : 1 / 2 ^ 480 ≤ |val v|) (hv1 : |val v| ≤ 2 ^ 500)
    (h1 : val u * val v = X * s) (h2 : val w = X * t) (hs : |s| ≤ 2) (hts : |t - s| ≤ 1 / 2 ^ 51) :
    Fin64 (pRes b u v w) ∧ ∃ d, |d| ≤ 1 / 2 ^ 101 ∧ val (pRes b u v w) = X * (t - s + d) := by
  have X0 := abs_nonneg X
  have B9 : (2 : ℝ) * 2 ^ 800 ≤ 2 ^ 900 := by norm_num
  have B10 : (4 : ℝ) * 2 ^ 800 ≤ 2 ^ 1000 := by norm_num
  have sz : ∀ {t c : ℝ}, |t| ≤ c → c ≤ 4 → |X * t| ≤ 2 ^ 1000 := fun {t c} ht hc => by
    rw [abs_mul]
    have := mul_le_mul hX2 (ht.trans hc) (abs_nonneg _) (by positivity)
    linarith only [this, B10]
  have huv : |val u * val v| ≤ 2 * |X| := by
    rw [h1, abs_mul]
    have := mul_le_mul_of_nonneg_left hs X0
    linarith only [this]
  cases b
  · obtain ⟨f1, f2, e1, e2⟩ := wp_mulE false fu fv hu0 hu1 hv0 hv1 (by linarith only [huv, hX2, B9])
    obtain ⟨d1, hd1, w1⟩ := wp_rnd hX h1 e1
    have d1' : |d1| ≤ 5 / 2 / 2 ^ 53 := by linarith only [hd1, hs]
    have a1 : |t - s - d1| ≤ 7 / 2 ^ 53 := by
      have := abs_sub (t - s) d1
      linarith only [this, hts, d1']
    have e3 : val w - val (u * v) = X * (t - s - d1) := by rw [w1, h2]; ring
    obtain ⟨f3, -, e3'⟩ := op_sub fw f1 (by rw [e3]; exact sz a1 (by norm_num))
    obtain ⟨d3, hd3, w3⟩ := wp_rnd hX e3 e3'
    have hd3' : |d3| ≤ 1 / 2 ^ 103 := by linarith only [hd3, a1]
    have t2 : |val (mulE false u v (u * v)) - (val u * val v - val (u * v))| ≤ (1 / 2 ^ 104 + 1 / 2 ^ 199) * |X| := by
      linarith only [e2, huv, hX, (by norm_num : (1 : ℝ) / 2 ^ 999 = 1 / 2 ^ 199 * (1 / 2 ^ 800))]
    obtain ⟨d2, hd2, w2⟩ := wp_rel_zero (abs_pos.1 (lt_of_lt_of_le (by positivity) hX)) t2
    have e4 : val (w - u * v) - val (mulE false u v (u * v)) = X * (t - s + (d3 - d2)) := by
      rw [w3]; rw [h1, w1] at w2; linarith only [w2]
    have a4 : |d3 - d2| ≤ 1 / 2 ^ 102 := by
      have := abs_sub d3 d2
      linarith only [this, hd3', hd2]
    have a5 : |t - s + (d3 - d2)| ≤ 1 / 2 ^ 50 := by
      have := abs_add_le (t - s) (d3 - d2)
      linarith only [this, hts, a4]
    obtain ⟨f4, -, e4'⟩ := op_sub f3 f2 (by rw [e4]; exact sz a5 (by norm_num))
    obtain ⟨d4, hd4, w4⟩ := wp_rnd hX e4 e4'
    refine ⟨f4, d3 - d2 + d4, ?_, by change val (w - u * v - mulE false u v (u * v)) = _; rw [w4]; ring⟩
    have := abs_add_le (d3 - d2) d4
    linarith only [this, a4, hd4, a5]
  · have e : val (-u) * val v + val w = X * (t - s) := by
      rw [val_neg fu, h2]; linarith only [h1]
    obtain ⟨f, e'⟩ := op_fma (neg_fin fu) fv fw (by rw [e]; exact sz hts (by norm_num))
    obtain ⟨d, hd, w⟩ := wp_rnd hX e e'
    exact ⟨f, d, by linarith only [hd, hts], w⟩

/-- `1/(1 + x)`. -/
private theorem inv_near {x : ℝ} (h : |x| ≤ 1 / 2 ^ 42) : |(1 + x)⁻¹| ≤ 1 + 1 / 2 ^ 41 ∧ (1 + x) * (1 + x)⁻¹ = 1 := by
  have a := abs_le.1 h
  have p : 0 < 1 + x := by linarith only [a.1]
  refine ⟨?_, mul_inv_cancel₀ p.ne'⟩
  rw [abs_of_pos (inv_pos.2 p), inv_le_comm₀ p (by norm_num)]
  refine le_trans ?_ (show 1 - 1 / 2 ^ 42 ≤ 1 + x by linarith only [a.1])
  norm_num

/-- **The quotient**, by its own size. -/
theorem Wp.divc {c : ℕ} (b : Bool) (hp : Wp k l n p X) (hq : Wp j i m q Y) (hk : k ≤ 2 ^ 47) (hj : j ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hi : i ≤ 2 ^ 10)
    (hn : n ≤ 470) (hm : m ≤ 470) (hc : c ≤ 470) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (z1 : 1 / 2 ^ c ≤ |X * Y⁻¹|) (z2 : |X * Y⁻¹| ≤ 2 ^ c) :
    Wp (k + j + 2 ^ 17) (l + i + 4) c (pDiv b p q) (X / Y) := by
  obtain ⟨-, x1, x3⟩ := hp.nz X0
  obtain ⟨-, y1, y3⟩ := hq.nz Y0
  obtain ⟨x, x2, hx2, hx, ex, ex2⟩ := hp.parts X0
  obtain ⟨y, y2, hy2, hy, ey, ey2⟩ := hq.parts Y0
  have Y0' : 0 < |Y| := abs_pos.2 Y0
  have yi : 1 / 2 ^ m ≤ |Y⁻¹| ∧ |Y⁻¹| ≤ 2 ^ m := by
    rw [abs_inv, ← one_div]
    exact ⟨one_div_le_one_div_of_le Y0' y3, by rw [one_div_le Y0' (by positivity)]; exact y1⟩
  have Z1 := (wp_two (show c ≤ 800 by omega)).1.trans z1
  have Z2 := z2.trans (wp_two hc).2
  have W1 := (wp_two (show m ≤ 800 by omega)).1.trans yi.1
  have W2 := yi.2.trans (wp_two (show m ≤ 470 by omega)).2
  have X1 := (wp_two (show n ≤ 800 by omega)).1.trans x1
  have X2 := x3.trans (wp_two (show n ≤ 470 by omega)).2
  have Y1 := (wp_two (show m ≤ 470 by omega)).1.trans y1
  have Y2 := y3.trans (wp_two (show m ≤ 470 by omega)).2
  have Z1' := (wp_two hc).1.trans z1
  have lc := wp_cap hl
  have ic := wp_cap hi
  have l0 : 0 ≤ l / 2 ^ 53 := (abs_nonneg _).trans hx2
  have i0 : 0 ≤ i / 2 ^ 53 := (abs_nonneg _).trans hy2
  have hdx := wp_hd hx2 hx lc (wp_capk hk)
  have hdy := wp_hd hy2 hy ic (wp_capk hj)
  have x' := abs_le.1 hdx
  have y' := abs_le.1 hdy
  have ax : |1 + x| ≤ 1 + 1 / 2 ^ 42 := by rw [abs_le]; constructor <;> linarith only [x'.1, x'.2]
  have ay : |1 + y| ≤ 1 + 1 / 2 ^ 42 := by rw [abs_le]; constructor <;> linarith only [y'.1, y'.2]
  obtain ⟨av, ev⟩ := inv_near hdy
  set v := (1 + y)⁻¹ with hv
  have y0 : val q.1 ≠ 0 := by rw [ey]; exact mul_ne_zero Y0 (by intro h; rw [h, zero_mul] at ev; exact zero_ne_one ev)
  obtain ⟨fo, vo⟩ := dq_one_ok
  have B : (2 : ℝ) * 2 ^ 470 ≤ 2 ^ 500 := by norm_num
  have B10 : (2 : ℝ) ^ 500 ≤ 2 ^ 1000 := by norm_num
  have sm : ∀ {Z t : ℝ}, |Z| ≤ 2 ^ 470 → |t| ≤ 2 → |Z * t| ≤ 2 ^ 1000 := fun {Z t} hZ ht => by
    rw [abs_mul]
    have := mul_le_mul hZ ht (abs_nonneg _) (by positivity)
    linarith only [this, B, B10]
  -- the reciprocal
  have e1 : val (d64 0x3ff0000000000000) / val q.1 = Y⁻¹ * v := by rw [vo, ey, hv, one_div, mul_inv]
  obtain ⟨f1, e1'⟩ := op_quo fo hq.fh y0 (by rw [e1]; exact sm W2 (by linarith only [av]))
  obtain ⟨d1, hd1, w1⟩ := wp_rnd W1 e1 e1'
  have hd1' : |d1| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 := by linarith only [hd1, av]
  set I := d64 0x3ff0000000000000 / q.1 with hI
  -- the quotient of the high parts
  have a1 : |v + d1| ≤ 1 + 1 / 2 ^ 40 := by
    have := abs_add_le v d1
    linarith only [this, av, hd1']
  have e2 : val p.1 * val I = X * Y⁻¹ * ((1 + x) * (v + d1)) := by rw [w1, ex]; ring
  have a2 := wp_bmul ax a1
  obtain ⟨f2, -, e2'⟩ := op_mul hp.fh f1 (by rw [e2]; exact sm Z2 (by linarith only [a2]))
  obtain ⟨d2, hd2, w2⟩ := wp_rnd Z1 e2 e2'
  have hd2' : |d2| ≤ (1 + 1 / 2 ^ 38) / 2 ^ 53 := by linarith only [hd2, a2]
  set Q := p.1 * I with hQ
  set r := (1 + x) * (v + d1) + d2 with hr
  have qv : (1 + x) - r * (1 + y) = -((1 + x) * (1 + y) * d1 + (1 + y) * d2) := by rw [hr]; linear_combination (-(1 + x)) * ev
  have hqv : |(1 + x) - r * (1 + y)| ≤ (2 + 1 / 2 ^ 30) / 2 ^ 53 := by
    rw [qv, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have := wp_bmul (wp_bmul ax ay) hd1'
    have := wp_bmul ay hd2'
    linarith only [‹|(1 + x) * (1 + y) * d1| ≤ _›, this]
  have hrb : |r - 1| ≤ 1 / 2 ^ 39 := by
    have e : r - 1 = (x - y) * v + (1 + x) * d1 + d2 := by rw [hr]; linear_combination ev
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have h1 := wp_bmul ((abs_sub x y).trans (add_le_add hdx hdy)) av
    have h2 := wp_bmul ax hd1'
    linarith only [h1, h2, hd2']
  have r' := abs_le.1 hrb
  have ar : |r| ≤ 1 + 1 / 2 ^ 39 := by rw [abs_le]; constructor <;> linarith only [r'.1, r'.2]
  -- the residual
  have Qs : 1 / 2 ^ 480 ≤ |val Q| ∧ |val Q| ≤ 2 ^ 500 := by
    have h1 : 1 / 2 ≤ |r| := by rw [le_abs]; left; linarith only [r'.1]
    rw [w2, abs_mul]
    constructor
    · have := mul_le_mul Z1' h1 (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
    · have := mul_le_mul Z2 ar (abs_nonneg _) (by positivity)
      linarith only [this, B, (by positivity : (0 : ℝ) < 2 ^ 470)]
  obtain ⟨sy, sy'⟩ := hq.head_size hj hi
  obtain ⟨f3, d3, hd3, w3⟩ := res_rel b f2 hq.fh hp.fh (X := X) (s := r * (1 + y)) (t := 1 + x) X1
    (X2.trans (wp_two (by norm_num)).2) Qs.1 Qs.2 (by linarith only [sy', Y1, (by norm_num : (1 : ℝ) / 2 ^ 480 ≤ 1 / 2 * (1 / 2 ^ 470)), Y0'])
    (by linarith only [sy, Y2, B, Y0']) (by rw [w2, ey]; field_simp) ex (by have := wp_bmul ar ay; linarith only [this])
    (hqv.trans (by norm_num))
  -- the low parts
  have qy := wp_bmul ar hy2
  obtain ⟨f4, d4, hd4, w4⟩ := wp_pFm b (neg_fin f2) hq.fl hp.fl (Z := X) (a := -(r * y2)) (c := x2) X1
    (X2.trans (wp_two (by norm_num)).2) (by rw [val_neg f2, w2, ey2]; field_simp) ex2 (by rw [abs_neg]; linarith only [qy, ic, i0])
    (by linarith only [hx2, lc])
  rw [abs_neg] at hd4
  have hd4' : |d4| ≤ 1 / 2 ^ 50 * (i / 2 ^ 53 + l / 2 ^ 53) + 1 / 2 ^ 198 := by linarith only [hd4, qy, hx2, i0, l0]
  set R := pRes b Q q.1 p.1
  set W := pFm b (-Q) q.2 p.2
  set g := (1 + x) - r * (1 + y) + d3 + (-(r * y2) + x2 + d4) with hg
  have e5 : val R + val W = X * g := by rw [w3, w4]; ring
  have gb : |g| ≤ (l + i + 2 + 1 / 2 ^ 20) / 2 ^ 53 := by
    have b1 := abs_le.1 hqv
    have b2 := abs_le.1 hd3
    have b3 := abs_le.1 qy
    have b4 := abs_le.1 hx2
    have b5 := abs_le.1 hd4'
    rw [hg, abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, lc, ic, l0, i0]
  obtain ⟨f5, -, e5'⟩ := op_add f3 f4 (by rw [e5]; exact sm X2 (by linarith only [gb, lc, ic]))
  obtain ⟨d5, hd5, w5⟩ := wp_rnd X1 e5 e5'
  have hd5' : |d5| ≤ 1 / 2 ^ 94 := by linarith only [hd5, gb, lc, ic]
  have g5 : |g + d5| ≤ (l + i + 2 + 1 / 2 ^ 19) / 2 ^ 53 := by
    have := abs_add_le g d5
    linarith only [this, gb, hd5']
  have e6 : val (R + W) * val I = X * Y⁻¹ * ((g + d5) * (v + d1)) := by rw [w5, w1]; ring
  have a6 := wp_bmul g5 a1
  have a6' : |(g + d5) * (v + d1)| ≤ (l + i + 3) / 2 ^ 53 := by linarith only [a6, lc, ic]
  obtain ⟨f6, -, e6'⟩ := op_mul f5 f1 (by rw [e6]; exact sm Z2 (by linarith only [a6', lc, ic]))
  obtain ⟨d6, hd6, w6⟩ := wp_rnd Z1 e6 e6'
  have hd6' : |d6| ≤ 1 / 2 ^ 94 := by linarith only [hd6, a6', lc, ic]
  set L := (g + d5) * (v + d1) + d6 with hL
  have Lb : |L| ≤ (l + i + 4) / 2 ^ 53 := by
    have := abs_add_le ((g + d5) * (v + d1)) d6
    linarith only [this, a6', hd6']
  have eXY : X / Y = X * Y⁻¹ := div_eq_mul_inv X Y
  rw [eXY]
  refine ⟨f2, f6, .inr z1, z2, ?_, ?_⟩
  · change |val ((R + W) * I)| ≤ _
    rw [w6, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right Lb (abs_nonneg _)
  · change |val Q + val ((R + W) * I) - X * Y⁻¹| ≤ _
    rw [w2, w6, show X * Y⁻¹ * r + X * Y⁻¹ * L - X * Y⁻¹ = X * Y⁻¹ * (r + L - 1) by ring, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    -- `(1 + y + y2)(r + L) = 1 + x + x2 + small`
    set D := d3 + d4 + d5 + (g + d5) * ((1 + y) * d1) + (1 + y) * d6 + L * y2 with hD
    have key : (1 + (y + y2)) * (r + L) = 1 + (x + x2) + D := by
      rw [hD, hL, hg]; linear_combination ((g + d5) * 1) * ev
    have Db : |D| ≤ 1 / 2 ^ 84 := by
      have b1 := abs_le.1 hd3
      have b2 := abs_le.1 hd4'
      have b3 := abs_le.1 hd5'
      have b4 := abs_le.1 (wp_bmul g5 (wp_bmul ay hd1'))
      have b5 := abs_le.1 (wp_bmul ay hd6')
      have b6 := abs_le.1 (wp_bmul (Lb.trans (show _ ≤ (1 + 1 / 2 ^ 8 : ℝ) / 2 ^ 42 by linarith only [lc, ic])) (hy2.trans ic))
      rw [hD, abs_le]
      constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, lc, ic]
    have a0 := abs_le.1 hx
    have a1 := abs_le.1 hy
    have a2 := abs_le.1 Db
    have kc := wp_capk hk
    have jc := wp_capk hj
    have s1 : |r + L| ≤ 2 := by
      have := abs_add_le r L
      linarith only [this, ar, Lb, lc, ic]
    have s2 : |r + L - 1| ≤ 1 / 2 ^ 51 := by
      rw [show r + L - 1 = (x + x2) + D - (y + y2) * (r + L) by linear_combination key]
      have := abs_le.1 (wp_bmul (hy.trans jc) s1)
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, a0.1, a0.2, a2.1, a2.2, kc]
    have b := abs_le.1 (wp_bmul (hy.trans jc) s2)
    rw [show r + L - 1 = (x + x2) - (y + y2) + D - (y + y2) * (r + L - 1) by linear_combination key, abs_le]
    constructor <;> linarith only [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, b.1, b.2]

end Mathri.Special.F64
