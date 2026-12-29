/-
Half, quotient and square root of the pairs of `Mathri.Special.F64.Dq`.
-/
module

public import Mathri.Special.F64.DqSqrt
public import Mathri.Special.F64.Dq
import Mathri.F64.Sqrt
import Mathri.Special.F64.NearU
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- The arithmetic of the quotient: `v = 1/y`, and everything relative to `z = x·v`. -/
private theorem div_real {x x2 y y2 X Y κ l Q s L : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) (x0 : 0 < x) (y0 : 0 < y)
    (hx2 : |x2| ≤ 1 / 2 ^ 50 * X) (hy2 : |y2| ≤ 1 / 2 ^ 50 * Y) (hx : |x + x2 - X| ≤ κ * X) (hy : |y + y2 - Y| ≤ l * Y)
    (κ0 : 0 ≤ κ) (l0 : 0 ≤ l) (hκ : κ ≤ 1 / 2 ^ 60) (hl : l ≤ 1 / 2 ^ 60)
    (hQ : |Q - x / y| ≤ 9 / 4 / 2 ^ 53 * (x / y)) (hs : |s - (x - Q * y + (-Q * y2 + x2))| ≤ 32 / 2 ^ 102 * x)
    (hL : |L - s / y| ≤ 5 / 2 / 2 ^ 53 * |s / y| + 1 / 2 ^ 110 * (x / y)) :
    |Q - X / Y| ≤ 1 / 2 ^ 47 * (X / Y) ∧ |L| ≤ 1 / 2 ^ 48 * (X / Y) ∧ |Q + L - X / Y| ≤ (κ + l + 64 / 2 ^ 100) * (X / Y) := by
  have z0 : 0 < x / y := div_pos x0 y0
  have Z0 : 0 < X / Y := div_pos X0 Y0
  have hx2' := abs_le.1 hx2
  have hy2' := abs_le.1 hy2
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  have kX : κ * X ≤ 1 / 2 ^ 60 * X := mul_le_mul_of_nonneg_right hκ X0.le
  have lY : l * Y ≤ 1 / 2 ^ 60 * Y := mul_le_mul_of_nonneg_right hl Y0.le
  have Xx : X ≤ (1 + 1 / 2 ^ 49) * x := by linarith only [hx'.1, hx2'.2, kX, X0, x0]
  have xX : x ≤ (1 + 1 / 2 ^ 49) * X := by linarith only [hx'.2, hx2'.1, kX, X0, x0]
  have Yy : Y ≤ (1 + 1 / 2 ^ 49) * y := by linarith only [hy'.1, hy2'.2, lY, Y0, y0]
  have yY : y ≤ (1 + 1 / 2 ^ 49) * Y := by linarith only [hy'.2, hy2'.1, lY, Y0, y0]
  -- `x/y` and `X/Y`
  have zZ : x / y ≤ (1 + 5 / 2 ^ 50) * (X / Y) := by
    rw [div_le_iff₀ y0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ Y0]
    have := mul_le_mul xX Yy Y0.le (by positivity)
    refine this.trans ?_
    rw [show (1 + 1 / 2 ^ 49) * X * ((1 + 1 / 2 ^ 49) * y) = (1 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 49) * (X * y) by ring, mul_assoc _ X y]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have Zz : X / Y ≤ (1 + 5 / 2 ^ 50) * (x / y) := by
    rw [div_le_iff₀ Y0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ y0]
    have := mul_le_mul Xx yY y0.le (by positivity)
    refine this.trans ?_
    rw [show (1 + 1 / 2 ^ 49) * x * ((1 + 1 / 2 ^ 49) * Y) = (1 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 49) * (x * Y) by ring, mul_assoc _ x Y]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hQ' := abs_le.1 hQ
  -- `w = y2/y`, `g = x2/y`
  have hw : |y2 / y| ≤ 9 / 8 / 2 ^ 50 := by
    rw [abs_div, abs_of_pos y0, div_le_iff₀ y0]; linarith only [hy2, Yy, y0]
  have hg : |x2 / y| ≤ 9 / 8 / 2 ^ 50 * (x / y) := by
    rw [abs_div, abs_of_pos y0, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith only [hx2, Xx, x0]) y0.le
  have hQw : |Q * (y2 / y)| ≤ 5 / 4 / 2 ^ 50 * (x / y) := by
    have q1 : |Q| ≤ (1 + 1 / 2 ^ 50) * (x / y) := by rw [abs_le]; constructor <;> linarith only [hQ'.1, hQ'.2, z0]
    rw [abs_mul]
    refine (mul_le_mul q1 hw (abs_nonneg _) (by positivity)).trans ?_
    linarith only [z0]
  have hsy : |s / y - (x / y - Q + (x2 / y - Q * (y2 / y)))| ≤ 32 / 2 ^ 102 * (x / y) := by
    have e : s / y - (x / y - Q + (x2 / y - Q * (y2 / y))) = (s - (x - Q * y + (-Q * y2 + x2))) / y := by field_simp; ring
    rw [e, abs_div, abs_of_pos y0, mul_div_assoc']; exact div_le_div_of_nonneg_right hs y0.le
  have g1 := abs_le.1 hg
  have g2 := abs_le.1 hQw
  have g3 := abs_le.1 hsy
  have hS : |s / y| ≤ 3 / 2 ^ 50 * (x / y) := by
    rw [abs_le]; constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, hQ'.1, hQ'.2, z0]
  have g4 := abs_le.1 hL
  have g5 := abs_le.1 hS
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hQ'.1, hQ'.2, zZ, Zz, Z0]
  · rw [abs_le]; constructor <;> linarith only [g4.1, g4.2, g5.1, g5.2, hS, zZ, Z0]
  · -- the quotient of the pairs
    have D0 : 0 < y + y2 := by linarith only [hy2'.1, Yy, yY, Y0, y0]
    have eN : |(x + x2) / (y + y2) - X / Y| ≤ (κ + l + 1 / 2 ^ 100) * (X / Y) := by
      have e : (x + x2) / (y + y2) - X / Y = ((x + x2 - X) * Y - X * (y + y2 - Y)) / ((y + y2) * Y) := by field_simp; ring
      rw [e, abs_div, abs_of_pos (mul_pos D0 Y0), div_le_iff₀ (mul_pos D0 Y0)]
      have h1 : |(x + x2 - X) * Y - X * (y + y2 - Y)| ≤ (κ + l) * (X * Y) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos Y0, abs_of_pos X0]
        have i1 := mul_le_mul_of_nonneg_right hx Y0.le
        have i2 := mul_le_mul_of_nonneg_left hy X0.le
        linarith only [i1, i2]
      refine h1.trans ?_
      rw [show (κ + l + 1 / 2 ^ 100) * (X / Y) * ((y + y2) * Y) = (κ + l + 1 / 2 ^ 100) * (X * (y + y2)) by field_simp]
      have h2 : (1 - 1 / 2 ^ 60) * Y ≤ y + y2 := by linarith only [hy'.1, lY]
      have h3 := mul_le_mul_of_nonneg_left h2 X0.le
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ κ + l + 1 / 2 ^ 100 by positivity)
      refine le_trans ?_ h4
      have P0 : 0 < X * Y := mul_pos X0 Y0
      have h5 : (κ + l) * (X * Y) ≤ 1 / 2 ^ 59 * (X * Y) := mul_le_mul_of_nonneg_right (by linarith only [hκ, hl]) P0.le
      have e2 : (κ + l + 1 / 2 ^ 100) * (X * ((1 - 1 / 2 ^ 60) * Y)) =
          (κ + l) * (X * Y) - 1 / 2 ^ 60 * ((κ + l) * (X * Y)) + 1 / 2 ^ 100 * (1 - 1 / 2 ^ 60) * (X * Y) := by ring
      rw [e2]
      linarith only [h5, P0]
    have eD : (x + x2) / (y + y2) = x / y + x2 / y - y2 / y * ((x + x2) / (y + y2)) := by field_simp; ring
    have hd : |(x + x2) / (y + y2) - Q| ≤ 3 / 2 ^ 47 * (x / y) := by
      have a := abs_le.1 eN
      have b : (κ + l + 1 / 2 ^ 100) * (X / Y) ≤ 1 / 2 ^ 58 * (X / Y) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ, hl]) Z0.le
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, b, hQ'.1, hQ'.2, zZ, Zz, z0, Z0]
    have hc : |y2 / y * ((x + x2) / (y + y2) - Q)| ≤ 27 / 2 ^ 100 * (x / y) := by
      rw [abs_mul]
      refine (mul_le_mul hw hd (abs_nonneg _) (by positivity)).trans ?_
      linarith only [z0]
    have a1 := abs_le.1 eN
    have a2 := abs_le.1 hc
    rw [show (κ + l + 64 / 2 ^ 100) * (X / Y) = (κ + l + 1 / 2 ^ 100) * (X / Y) + 63 / 2 ^ 100 * (X / Y) by ring]
    rw [mul_sub] at a2
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, eD, g3.1, g3.2, g4.1, g4.2, hS, zZ, Z0]

/-- **The quotient.** -/
theorem Pr.div (b : Bool) (hp : Prn k n p X) (hq : Prn j m q Y) (k0 : 0 ≤ k) (j0 : 0 ≤ j) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40)
    (hn : n ≤ 180) (hm : m ≤ 180) (hXY : X / Y ≤ 32) : Pr (k + j + 64) (n + 5) (pDiv b p q) (X / Y) := by
  have X0 := hp.pos
  have Y0 := hq.pos
  have Z0 : 0 < X / Y := div_pos X0 Y0
  obtain ⟨x0, x1, x2⟩ := hp.head_bounds (hk.trans (by norm_num))
  obtain ⟨y0, y1, y2⟩ := hq.head_bounds (hj.trans (by norm_num))
  obtain ⟨fo, vo⟩ := dq_one_ok
  have x3 : val p.1 ≤ 64 := by linarith only [x1, hp.hi, X0]
  have y3 : val q.1 ≤ 64 := by linarith only [y1, hq.hi, Y0]
  have x4 : (1 : ℝ) / 2 ^ 181 ≤ val p.1 := by
    have : (1 : ℝ) / 2 ^ 180 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) hp.lo
    linarith only [this, x2, (by norm_num : (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2)]
  have y4 : (1 : ℝ) / 2 ^ 181 ≤ val q.1 := by
    have : (1 : ℝ) / 2 ^ 180 ≤ Y := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)) hq.lo
    linarith only [this, y2, (by norm_num : (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2)]
  have hz0 : 0 < val p.1 / val q.1 := div_pos x0 y0
  have hv0 : 0 < 1 / val q.1 := by positivity
  have hv1 : 1 / val q.1 ≤ 2 ^ 181 := by
    rw [div_le_iff₀ y0]; linarith only [y4, (by norm_num : (2 : ℝ) ^ 181 * (1 / 2 ^ 181) = 1)]
  have hv2 : 1 / 64 ≤ 1 / val q.1 := one_div_le_one_div_of_le y0 y3
  have hz1 : (1 : ℝ) / 2 ^ 187 ≤ val p.1 / val q.1 := by
    rw [le_div_iff₀ y0]; linarith only [x4, y3, (by norm_num : (1 : ℝ) / 2 ^ 187 * 64 = 1 / 2 ^ 181)]
  have hz2 : val p.1 / val q.1 ≤ 40 := by
    have h := hp.toPr.head_bounds (hk.trans (by norm_num))
    rw [div_le_iff₀ y0]
    have := (div_le_iff₀ Y0).1 hXY
    linarith only [x1, y2, this, Y0]
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (val p.1 / val q.1) := by
    linarith only [hz1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 187))]
  have b1000 : (2 : ℝ) ^ 181 * 2 ^ 20 ≤ 2 ^ 1000 := by norm_num
  have b20 : (64 : ℝ) ≤ 2 ^ 20 := by norm_num
  have xyz : val p.1 / val q.1 = val p.1 * (1 / val q.1) := by ring
  -- the reciprocal
  obtain ⟨fi, ei⟩ := op_quo fo hq.fh y0.ne' (by
    rw [vo, abs_of_pos hv0]; linarith only [hv1, (by norm_num : (2 : ℝ) ^ 181 ≤ 2 ^ 1000)])
  rw [vo, abs_of_pos hv0] at ei
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / val q.1) := by
    linarith only [hv2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 64))]
  replace ei : |val (d64 0x3ff0000000000000 / q.1) - 1 / val q.1| ≤ 17 / 16 / 2 ^ 53 * (1 / val q.1) := by linarith only [ei, ti, hv0]
  set i := d64 0x3ff0000000000000 / q.1 with hi
  have xi : |val p.1 * val i - val p.1 / val q.1| ≤ 17 / 16 / 2 ^ 53 * (val p.1 / val q.1) := by
    rw [xyz, ← mul_sub, abs_mul, abs_of_pos x0]
    refine (mul_le_mul_of_nonneg_left ei x0.le).trans (le_of_eq (by ring))
  have xi' := abs_le.1 xi
  have xi1 : |val p.1 * val i| ≤ 9 / 8 * (val p.1 / val q.1) := by rw [abs_le]; constructor <;> linarith only [xi'.1, xi'.2, hz0]
  obtain ⟨fQ, -, eQ⟩ := op_mul hp.fh fi (by linarith only [xi1, hz2, (by norm_num : (45 : ℝ) ≤ 2 ^ 1000)])
  have xi2 : 1 / 2 ^ 53 * |val p.1 * val i| ≤ 17 / 16 / 2 ^ 53 * (val p.1 / val q.1) := by
    have : |val p.1 * val i| ≤ (1 + 1 / 2 ^ 10) * (val p.1 / val q.1) := by rw [abs_le]; constructor <;> linarith only [xi'.1, xi'.2, hz0]
    linarith only [this, hz0]
  have hQ : |val (p.1 * i) - val p.1 / val q.1| ≤ 9 / 4 / 2 ^ 53 * (val p.1 / val q.1) := by
    have a := abs_le.1 eQ
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, xi'.1, xi'.2, xi2, t1, hz0]
  set Q := p.1 * i with hQd
  have hQ' := abs_le.1 hQ
  have Q1 : |val Q| ≤ (1 + 1 / 2 ^ 50) * (val p.1 / val q.1) := by rw [abs_le]; constructor <;> linarith only [hQ'.1, hQ'.2, hz0]
  -- the residual
  have eR : |val p.1 - val Q * val q.1| ≤ 3 / 2 ^ 53 * val p.1 := by
    have e : val p.1 - val Q * val q.1 = -(val Q - val p.1 / val q.1) * val q.1 := by field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos y0]
    refine (mul_le_mul_of_nonneg_right hQ y0.le).trans ?_
    rw [mul_assoc, div_mul_cancel₀ _ y0.ne']; linarith only [x0]
  obtain ⟨fR, hR⟩ := dq_res_ok b fQ hq.fh hp.fh (by linarith only [Q1, hz2, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
    (by rw [abs_of_pos y0]; linarith only [y3, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)]) x0 le_rfl x3 eR
    (by linarith only [x4, (by norm_num : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 181)])
  have Xx : X ≤ 9 / 8 * val p.1 := by linarith only [x2, X0]
  have hQy : |val (-Q) * val q.2| ≤ 5 / 4 / 2 ^ 50 * val p.1 := by
    rw [val_neg fQ, neg_mul, abs_neg, abs_mul]
    have y5 : 1 / 2 ^ 50 * Y ≤ (1 + 1 / 2 ^ 40) / 2 ^ 50 * val q.1 := by linarith only [y2, Y0, y0]
    refine (mul_le_mul Q1 (hq.nm'.trans y5) (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 50) * (val p.1 / val q.1) * ((1 + 1 / 2 ^ 40) / 2 ^ 50 * val q.1) =
      (1 + 1 / 2 ^ 50) * ((1 + 1 / 2 ^ 40) / 2 ^ 50) * val p.1 by field_simp]
    exact mul_le_mul_of_nonneg_right (by norm_num) x0.le
  have x2' : |val p.2| ≤ 5 / 4 / 2 ^ 50 * val p.1 := by linarith only [hp.nm', Xx, x0]
  obtain ⟨fW, hW⟩ := pFm_spec b (neg_fin fQ) hq.fl hp.fl hQy x2' (by linarith only [x3, x0, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  rw [val_neg fQ] at hW hQy
  have tx : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * val p.1 := by
    linarith only [x4, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 181))]
  have r1 := abs_le.1 hR
  have r2 := abs_le.1 hW
  have r3 := abs_le.1 eR
  have r4 := abs_le.1 hQy
  have r5 := abs_le.1 x2'
  have sb : |val (pRes b Q q.1 p.1) + val (pFm b (-Q) q.2 p.2)| ≤ 24 / 2 ^ 53 * val p.1 := by
    rw [abs_le]
    constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, tx, x0]
  obtain ⟨fs, -, es⟩ := op_add fR fW (sb.trans (by linarith only [x3, x0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)]))
  have r6 := abs_le.1 es
  have hs : |val (pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2) - (val p.1 - val Q * val q.1 + (-val Q * val q.2 + val p.2))| ≤ 32 / 2 ^ 102 * val p.1 := by
    rw [abs_le]
    constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r6.1, r6.2, sb, tx, x0]
  set S := pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2 with hS
  -- the last product
  have si : |val S * val i - val S / val q.1| ≤ 17 / 16 / 2 ^ 53 * |val S / val q.1| := by
    rw [show val S * val i - val S / val q.1 = val S * (val i - 1 / val q.1) by ring, abs_mul]
    refine (mul_le_mul_of_nonneg_left ei (abs_nonneg _)).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos y0]; ring
  have Sb : |val S / val q.1| ≤ val p.1 / val q.1 := by
    rw [abs_div, abs_of_pos y0]
    refine div_le_div_of_nonneg_right ?_ y0.le
    have := abs_sub_abs_le_abs_sub (val S) (val (pRes b Q q.1 p.1) + val (pFm b (-Q) q.2 p.2))
    linarith only [this, es, sb, tx, x0]
  have si1 : |val S * val i| ≤ (1 + 1 / 2 ^ 50) * |val S / val q.1| := by
    have := abs_sub_abs_le_abs_sub (val S * val i) (val S / val q.1)
    linarith only [this, si, abs_nonneg (val S / val q.1)]
  obtain ⟨fL, -, eL⟩ := op_mul fs fi (by linarith only [si1, Sb, hz2, abs_nonneg (val S / val q.1), (by norm_num : (90 : ℝ) ≤ 2 ^ 1000)])
  have hL : |val (S * i) - val S / val q.1| ≤ 5 / 2 / 2 ^ 53 * |val S / val q.1| + 1 / 2 ^ 110 * (val p.1 / val q.1) := by
    have := abs_add_le (val (S * i) - val S * val i) (val S * val i - val S / val q.1)
    rw [sub_add_sub_cancel] at this
    linarith only [this, eL, si, si1, t1, hz0, abs_nonneg (val S / val q.1)]
  have small : ∀ {c : ℝ}, c ≤ 2 ^ 40 → c / 2 ^ 100 ≤ 1 / 2 ^ 60 := fun h => by
    rw [div_le_iff₀ (by positivity)]; norm_num at h ⊢; linarith only [h]
  obtain ⟨-, l2, l3⟩ := div_real X0 Y0 x0 y0 hp.nm' hq.nm' hp.err hq.err (by positivity) (by positivity) (small hk) (small hj) hQ hs hL
  refine ⟨fQ, fL, ?_, hXY, l2, by rw [show (k + j + 64) / 2 ^ 100 = k / 2 ^ 100 + j / 2 ^ 100 + 64 / 2 ^ 100 by ring]; exact l3⟩
  rw [le_div_iff₀ Y0, pow_add, show (1 : ℝ) / (2 ^ n * 2 ^ 5) * Y = 1 / 2 ^ n * (Y / 32) by field_simp; norm_num]
  refine le_trans ?_ hp.lo
  exact mul_le_of_le_one_right (by positivity) (by linarith only [hq.hi])

end Mathri.Special.F64
