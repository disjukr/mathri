/-
The exponent for `a < 1`: from the pair `(s, o)` of `T = x - 1 - ln x` the pair of `ln x` (`lnP`), and from it that of `X - a·ln x`
(`eSm`), where `X` is `x` for `x > 1` and 0 for `x ≤ 1`.
-/
module

public import Mathri.Special.GammaInc.ExpAll
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `ln x` from the pair of `x - 1 - ln x`. -/
def lnP (x s o : Binary64) : Binary64 × Binary64 :=
  let h := t2s x (SL.word 13830554455654793216)
  let k := t2s h.1 (-s)
  (k.1, k.2 + (h.2 - o))

/-- `X - a·ln x`. -/
def eSm (b : Bool) (a x X s o : Binary64) : Binary64 × Binary64 :=
  let l := lnP x s o
  let L := a * l.1
  let m := mulE b a l.1 L + a * l.2
  let d := t2s X (-L)
  let r := d.2 - m
  let e := d.1 + r
  (e, (d.1 - e) + r)

theorem lnP_near {x s o : Binary64} {T R : ℝ} (fx : Fin64 x) (fs : Fin64 s) (fo : Fin64 o) (h1 : |val s + val o - T| ≤ 1 / 2 ^ 62 * T) (h2 : |T - val s| ≤ 1 / 2 ^ 18 * T)
    (T0 : 0 ≤ T) (TR : T ≤ R) (LR : |val x - 1 - T| ≤ R) (R0 : 1 / 2 ^ 60 ≤ R) (R1 : R ≤ 2 ^ 500) :
    Fin64 (lnP x s o).1 ∧ Fin64 (lnP x s o).2 ∧ |val (lnP x s o).1 + val (lnP x s o).2 - (val x - 1 - T)| ≤ (1 / 2 ^ 62 + 3 / 2 ^ 71) * R ∧
      |val (lnP x s o).1| ≤ 101 / 100 * R ∧ |val (lnP x s o).2| ≤ 1 / 2 ^ 17 * R ∧
      ∃ h : Binary64, Fin64 h ∧ |val h - (val x - 1)| ≤ 1 / 2 ^ 52 * |val x - 1| + 1 / 2 ^ 1000 ∧ val (lnP x s o).1 = Model.roundAt fmt (val h - val s) := by
  obtain ⟨f1, v1⟩ : Fin64 (SL.word 13830554455654793216) ∧ val (SL.word 13830554455654793216) = -1 := by
    have := of_decodes (w := 13830554455654793216) (q := -1) (by decide +kernel); exact_mod_cast this
  have Rp : 0 < R := lt_of_lt_of_le (by positivity) R0
  have B : (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 900 := by norm_num
  have n9 : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * R := le_trans (by norm_num) (mul_le_mul_of_nonneg_left R0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have o1 : |val o| ≤ 1001 / 1000 / 2 ^ 18 * R := by
    have := abs_add_le (val s + val o - T) (T - val s)
    rw [show val s + val o - T + (T - val s) = val o by ring] at this
    linarith only [this, h1, h2, T0, TR]
  have s1 : |val s| ≤ 101 / 100 * R := by
    have h2' := h2; rw [abs_sub_comm] at h2'; have := abs_le_of_sub h2'; rw [abs_of_nonneg T0] at this; linarith only [this, T0, TR]
  have x1 : |val x - 1| ≤ 2 * R := by
    have := abs_add_le (val x - 1 - T) T; rw [sub_add_cancel, abs_of_nonneg T0] at this; linarith only [this, LR, TR]
  have x2 : |val x| ≤ 2 ^ 900 := by
    have := abs_add_le (val x - 1) 1; rw [sub_add_cancel, abs_one] at this
    have n : (2 : ℝ) ^ 500 * 2 + 1 ≤ 2 ^ 900 := by norm_num
    linarith only [this, x1, n, R1]
  obtain ⟨g1, g2, a1, a2⟩ := t2s_spec fx f1 x2 (by rw [v1]; norm_num)
  have a3 := rerr (val x + val (SL.word 13830554455654793216))
  rw [← a1, v1] at a3
  rw [v1] at a2
  simp only [lnP]
  generalize (t2s x (SL.word 13830554455654793216)).1 = h at *
  generalize (t2s x (SL.word 13830554455654793216)).2 = hl at *
  rw [show val x + -1 = val x - 1 by ring] at a2 a3
  have vn : val (-s) = -val s := val_neg fs
  have hb : |val h| ≤ 201 / 100 * R := by have := abs_le_of_sub a3; linarith only [this, x1, t, Rp]
  have hs : |val hl| ≤ 1 / 2 ^ 51 * R := by
    rw [show val hl = -(val h - (val x - 1)) by linarith only [a2], abs_neg]; linarith only [a3, x1, t, Rp]
  obtain ⟨g3, g4, b1, b2⟩ := t2s_spec g1 (neg_fin fs) (hb.trans (by linarith only [B, R1, Rp])) (by rw [vn, abs_neg]; linarith only [s1, B, R1, Rp])
  have b3 := rerr (val h + val (-s))
  rw [← b1, vn] at b3
  rw [vn] at b1 b2
  generalize (t2s h (-s)).1 = k at *
  generalize (t2s h (-s)).2 = kl at *
  have c1 : |val h + -val s - (val x - 1 - T)| ≤ 1 / 2 ^ 17 * R := by
    have := abs_add_le (val h - (val x - 1)) (T - val s)
    rw [show val h - (val x - 1) + (T - val s) = val h + -val s - (val x - 1 - T) by ring] at this
    linarith only [this, a3, x1, h2, TR, t, Rp]
  have c2 : |val h + -val s| ≤ (1 + 1 / 2 ^ 17) * R := by have := abs_le_of_sub c1; linarith only [this, LR]
  have c3 : |val kl| ≤ 1 / 2 ^ 52 * R := by
    rw [show val kl = -(val k - (val h + -val s)) by linarith only [b2], abs_neg]; linarith only [b3, c2, t, Rp]
  have c4 : |val k| ≤ 101 / 100 * R := by have := abs_le_of_sub b3; linarith only [this, c2, t, Rp]
  obtain ⟨g5, -, e5⟩ := op_sub g2 fo ((abs_sub _ _).trans (by linarith only [hs, o1, B, R1, Rp, n9]))
  generalize hl - o = m at *
  have c5 : |val hl - val o| ≤ 11 / 10 / 2 ^ 18 * R := (abs_sub _ _).trans (by linarith only [hs, o1, Rp])
  have c6 : |val m| ≤ 12 / 10 / 2 ^ 18 * R := by have := abs_le_of_sub e5; linarith only [this, c5, t, Rp]
  obtain ⟨g6, -, e6⟩ := op_add g4 g5 ((abs_add_le _ _).trans (by linarith only [c3, c6, B, R1, Rp, n9]))
  have c7 : |val kl + val m| ≤ 13 / 10 / 2 ^ 18 * R := (abs_add_le _ _).trans (by linarith only [c3, c6, Rp])
  refine ⟨g3, g6, ?_, c4, ?_, h, g1, ?_, by rw [b1, sub_eq_add_neg]⟩
  · have k1 := abs_add_le (val (kl + m) - (val kl + val m)) (val m - (val hl - val o))
    have k2 := abs_add_le (val (kl + m) - (val kl + val m) + (val m - (val hl - val o))) (-(val s + val o - T))
    rw [abs_neg, show val (kl + m) - (val kl + val m) + (val m - (val hl - val o)) + -(val s + val o - T) = val k + val (kl + m) - (val x - 1 - T) by
      linarith only [a2, b2]] at k2
    linarith only [k1, k2, e5, e6, c5, c7, h1, TR, t, Rp]
  · have := abs_le_of_sub e6; linarith only [this, c7, t, Rp]
  · linarith only [a3, abs_nonneg (val x - 1)]

/-- The product with the rounding error, the other factor 0 or not tiny. -/
theorem mulE_any (b : Bool) {a y : Binary64} (fa : Fin64 a) (fy : Fin64 y) (a1 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hy : val y = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (a * y) ∧ Fin64 (mulE b a y (a * y)) ∧ |val (a * y) - val a * val y| ≤ 1 / 2 ^ 53 * |val a * val y| + 1 / 2 ^ 1000 ∧
      |val (mulE b a y (a * y)) - (val a * val y - val (a * y))| ≤ 1 / 2 ^ 53 * |val a * val y - val (a * y)| + 1 / 2 ^ 1000 := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a1
  rcases hy with hy | hy
  · obtain ⟨⟨f1, v1⟩, f2, v2⟩ := mulE_zero b fa a0 a1 a2 fy hy
    refine ⟨f1, f2, ?_, ?_⟩
    · rw [v1, hy]; norm_num
    · rw [v2, v1, hy]; norm_num
  · exact mulE_big b fa fy (by rwa [abs_of_pos a0]) (by
      rw [abs_of_pos a0]; exact a2.trans (by rw [show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_cast]; exact pow_le_pow_right₀ one_le_two (by norm_num))) hy hy1

/-- `a·(k + l)` as a pair. -/
theorem aMul_near (b : Bool) {a k l : Binary64} {R W : ℝ} (fa : Fin64 a) (fk : Fin64 k) (fl : Fin64 l) (a1 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a) (a2 : val a ≤ 1)
    (hk : val k = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val k|) (k1 : |val k| ≤ 101 / 100 * R) (l1 : |val l| ≤ 1 / 2 ^ 17 * R) (R1 : R ≤ 2 ^ 499) (RW : val a * R ≤ W)
    (W0 : 1 / 2 ^ 560 ≤ W) (W1 : W ≤ 2 ^ 500) :
    Fin64 (a * k) ∧ Fin64 (mulE b a k (a * k) + a * l) ∧ |val (a * k)| ≤ 102 / 100 * W ∧ |val (mulE b a k (a * k) + a * l)| ≤ 102 / 100 / 2 ^ 17 * W ∧
      |val (a * k) + val (mulE b a k (a * k) + a * l) - val a * (val k + val l)| ≤ 5 / 2 / 2 ^ 70 * W := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a1
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have B : (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 1000 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * W := le_trans (by norm_num) (mul_le_mul_of_nonneg_left W0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400))
  obtain ⟨g1, g2, e1, e2⟩ := mulE_any b fa fk a1 (a2.trans (by norm_num)) hk (k1.trans (by
    rw [show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_cast]; have n : (101 : ℝ) / 100 * 2 ^ 499 ≤ 2 ^ 500 := by norm_num
    linarith only [n, R1]))
  have w1 : |val a * val k| ≤ 101 / 100 * W := by
    rw [abs_mul, abs_of_pos a0]; have := mul_le_mul_of_nonneg_left k1 a0.le; linarith only [this, RW]
  have w2 : |val a * val l| ≤ 1 / 2 ^ 17 * W := by
    rw [abs_mul, abs_of_pos a0]; have := mul_le_mul_of_nonneg_left l1 a0.le; linarith only [this, RW]
  obtain ⟨g3, -, e3⟩ := op_mul fa fl (w2.trans (by linarith only [W1, B, Wp]))
  rw [mul_add]
  generalize a * k = h at *
  generalize a * l = w at *
  generalize mulE b a k h = e at *
  generalize val a * val k = ak at *
  generalize val a * val l = al at *
  have c1 : |ak - val h| ≤ 102 / 100 / 2 ^ 53 * W := by rw [abs_sub_comm]; linarith only [e1, w1, t, Wp]
  have c2 : |val e| ≤ 1 / 2 ^ 52 * W := by have := abs_le_of_sub e2; linarith only [this, c1, t, Wp]
  have c3 : |val w| ≤ 1001 / 1000 / 2 ^ 17 * W := by have := abs_le_of_sub e3; linarith only [this, w2, t, Wp]
  have c4 : |val e + val w| ≤ 1002 / 1000 / 2 ^ 17 * W := (abs_add_le _ _).trans (by linarith only [c2, c3, Wp])
  obtain ⟨g4, -, e4⟩ := op_add g2 g3 (c4.trans (by linarith only [W1, B, Wp]))
  refine ⟨g1, g4, by have := abs_le_of_sub e1; linarith only [this, w1, t, Wp], by have := abs_le_of_sub e4; linarith only [this, c4, t, Wp], ?_⟩
  have k1 := abs_add_le (val (e + w) - (val e + val w)) (val e - (ak - val h))
  have k2 := abs_add_le (val (e + w) - (val e + val w) + (val e - (ak - val h))) (val w - al)
  rw [show val (e + w) - (val e + val w) + (val e - (ak - val h)) + (val w - al) = val h + val (e + w) - (ak + al) by ring] at k2
  linarith only [k1, k2, e4, c4, e2, c1, e3, w2, t, Wp]

/-- `X - (L + m)` as a normalized pair. -/
theorem subR_near {X L m : Binary64} {W δ : ℝ} (fX : Fin64 X) (fL : Fin64 L) (fm : Fin64 m) (X1 : |val X| ≤ 2 ^ 500) (L1 : |val L| ≤ 102 / 100 * W)
    (m1 : |val m| ≤ 102 / 100 / 2 ^ 17 * W) (H : |val X - (val L + val m) - W| ≤ δ * W) (hδ : δ ≤ 1 / 2 ^ 61) (W0 : 1 / 2 ^ 560 ≤ W) (W1 : W ≤ 2 ^ 500) :
    let d := t2s X (-L)
    let r := d.2 - m
    Fin64 (d.1 + r) ∧ Fin64 ((d.1 - (d.1 + r)) + r) ∧ |val (d.1 + r) + val ((d.1 - (d.1 + r)) + r) - W| ≤ (δ + 11 / 10 / 2 ^ 70) * W ∧
      |val (d.1 + r) - W| ≤ 101 / 100 * (1 / 2 ^ 53) * W ∧ |val ((d.1 - (d.1 + r)) + r)| ≤ 101 / 100 * (1 / 2 ^ 53) * W := by
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have B : (2 : ℝ) ^ 500 * 4 ≤ 2 ^ 900 := by norm_num
  have B' : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * W := le_trans (by norm_num) (mul_le_mul_of_nonneg_left W0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400))
  have δW := mul_le_mul_of_nonneg_right hδ Wp.le
  have vn : val (-L) = -val L := val_neg fL
  obtain ⟨g1, g2, a1, a2⟩ := t2s_spec fX (neg_fin fL) (X1.trans (by linarith only [B, pow_pos (two_pos : (0 : ℝ) < 2) 500])) (by rw [vn, abs_neg]; linarith only [L1, W1, B, Wp])
  have a3 := rerr (val X + val (-L))
  rw [← a1, vn] at a3
  rw [vn] at a2
  clear a1
  intro d r
  simp only [r, d]
  clear r d
  generalize (t2s X (-L)).1 = s at *
  generalize (t2s X (-L)).2 = e at *
  have c1 : |val X + -val L - W| ≤ 103 / 100 / 2 ^ 17 * W := by
    have := abs_add_le (val X - (val L + val m) - W) (val m)
    rw [show val X - (val L + val m) - W + val m = val X + -val L - W by ring] at this
    linarith only [this, H, δW, m1, Wp]
  have c2 : |val X + -val L| ≤ 1001 / 1000 * W := by have := abs_le_of_sub c1; rw [abs_of_pos Wp] at this; linarith only [this, Wp]
  have c3 : |val e| ≤ 1002 / 1000 / 2 ^ 53 * W := by
    rw [show val e = -(val s - (val X + -val L)) by linarith only [a2], abs_neg]; linarith only [a3, c2, t, Wp]
  have c4 : |val e - val m| ≤ 103 / 100 / 2 ^ 17 * W := (abs_sub _ _).trans (by linarith only [c3, m1, Wp])
  obtain ⟨g3, -, e3⟩ := op_sub g2 fm (c4.trans (by linarith only [W1, B, B', Wp]))
  generalize e - m = r at *
  have c5 : |val r| ≤ 104 / 100 / 2 ^ 17 * W := by have := abs_le_of_sub e3; linarith only [this, c4, t, Wp]
  have S : |val s + val r - W| ≤ (δ + 105 / 100 / 2 ^ 70) * W := by
    have := abs_add_le (val r - (val e - val m)) (val X - (val L + val m) - W)
    rw [show val r - (val e - val m) + (val X - (val L + val m) - W) = val s + val r - W by linarith only [a2]] at this
    linarith only [this, e3, c4, H, t, Wp]
  have c7 : |val s + val r| ≤ (1 + 1 / 2 ^ 59) * W := by have := abs_le_of_sub S; rw [abs_of_pos Wp] at this; linarith only [this, δW, Wp]
  have c8 : W / 2 ≤ |val s| := by
    have k := (abs_le.1 S).1; have k2 := (abs_le.1 c5).2; have k3 := le_abs_self (val s)
    linarith only [k, k2, k3, δW, Wp]
  obtain ⟨g5, v5, e5⟩ := op_add g1 g3 (c7.trans (by linarith only [W1, B, B', Wp]))
  have G := f2s_first_onGrid .nearest (onGrid_val g1) (onGrid_val g3) (c5.trans (by linarith only [c8, Wp]))
    (le_trans (by norm_num) ((by linarith only [W0] : 1 / 2 * (1 / 2 ^ 560) ≤ W / 2).trans c8))
  rw [← v5] at G
  generalize s + r = E at *
  have d1 : |val E - W| ≤ 101 / 100 * (1 / 2 ^ 53) * W := by
    have := abs_add_le (val E - (val s + val r)) (val s + val r - W)
    rw [sub_add_sub_cancel] at this
    linarith only [this, S, e5, c7, t, δW, Wp]
  have g6 := sub_fin g1 g5 (le_trans (b := 2 ^ 1000) (by
    have k : |val s| ≤ 2 * W := by
      have := abs_sub (val s + val r) (val r); rw [add_sub_cancel_right] at this; linarith only [this, c7, c5, Wp]
    have k2 : |val E| ≤ 2 * W := by have := abs_le_of_sub d1; rw [abs_of_pos Wp] at this; linarith only [this, Wp]
    have := abs_sub (val s) (val E); linarith only [this, k, k2, W1, B, B']) big900)
  have v6 := (sub_val g6).trans (roundAt_of_onGrid G)
  have c9 : |val (s - E) + val r| ≤ 1002 / 1000 * (1 / 2 ^ 53) * W := by
    rw [v6, show val s - val E + val r = -(val E - (val s + val r)) by ring, abs_neg]; linarith only [e5, c7, t, Wp]
  obtain ⟨g7, -, e7⟩ := op_add g6 g3 (c9.trans (by linarith only [W1, B, B', Wp]))
  refine ⟨g5, g7, ?_, d1, ?_⟩
  · have := abs_add_le (val (s - E + r) - (val (s - E) + val r)) (val s + val r - W)
    rw [show val (s - E + r) - (val (s - E) + val r) + (val s + val r - W) = val E + val (s - E + r) - W by rw [v6]; ring] at this
    linarith only [this, e7, c9, S, t, Wp]
  · have := abs_le_of_sub e7; linarith only [this, c9, t, Wp]

/-- The difference is 0 or not tiny. -/
private theorem sep0 {x s h k : Binary64} {T : ℝ} (fs : Fin64 s) (fh : Fin64 h) (x1 : 1 / 2 ^ 54 ≤ |val x - 1|) (T1 : 1 / 2 ^ 112 ≤ T)
    (h2 : |T - val s| ≤ 1 / 2 ^ 18 * T) (e : |val h - (val x - 1)| ≤ 1 / 2 ^ 52 * |val x - 1| + 1 / 2 ^ 1000) (hk : val k = Model.roundAt fmt (val h - val s)) :
    val k = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val k| := by
  have n0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  obtain ⟨a, ha⟩ := grid_of_ge (j := 56) (onGrid_val fh) (by
    have := abs_sub_abs_le_abs_sub (val x - 1) (val h); rw [abs_sub_comm] at e
    have n1 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 57 := by norm_num
    linarith only [this, e, x1, n0, n1])
  obtain ⟨c, hc⟩ := grid_of_ge (j := 113) (onGrid_val fs) (by
    have := (abs_le.1 h2).2; have := le_abs_self (val s); linarith only [this, (abs_le.1 h2).2, T1])
  have e1 : (val h - val s) * 2 ^ 165 = ((a * 2 ^ 57 - c : ℤ) : ℝ) := by push_cast; rw [← ha, ← hc]; ring
  rcases eq_or_ne (a * 2 ^ 57 - c) 0 with z | z
  · left
    rw [z, Int.cast_zero] at e1
    have : val h - val s = 0 := by rcases mul_eq_zero.1 e1 with h | h; exacts [h, absurd h (by positivity)]
    rw [hk, this]; exact roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
  · right
    have g : (1 : ℝ) ≤ |val h - val s| * 2 ^ 165 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 165), ← abs_mul, e1, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs z
    have g' : (1 : ℝ) / 2 ^ 165 ≤ |val h - val s| := by rw [div_le_iff₀ (by positivity)]; exact g
    have r := rerr (val h - val s)
    rw [← hk, abs_sub_comm] at r
    have := abs_sub_abs_le_abs_sub (val h - val s) (val k)
    have n1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 167 := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 167 := by norm_num
    exact n1.trans (by linarith only [this, r, g', n0, n2])

/-- **The exponent for `a < 1`.** -/
theorem eSm_near (b : Bool) {a x X s o : Binary64} {R W : ℝ} (fa : Fin64 a) (fx : Fin64 x) (fX : Fin64 X) (fs : Fin64 s) (fo : Fin64 o) (a1 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a)
    (a2 : val a ≤ 1) (h1 : |val s + val o - expT (val x)| ≤ 1 / 2 ^ 62 * expT (val x)) (h2 : |expT (val x) - val s| ≤ 1 / 2 ^ 18 * expT (val x)) (x0 : 0 < val x)
    (xn : val x ≠ 1) (hW : W = val X - val a * Real.log (val x)) (TR : expT (val x) ≤ R) (LR : |Real.log (val x)| ≤ R) (R0 : 1 / 2 ^ 60 ≤ R) (R1 : R ≤ 2 ^ 499)
    (RW : val a * R ≤ W) (X1 : |val X| ≤ 2 ^ 500) (W0 : 1 / 2 ^ 560 ≤ W) (W1 : W ≤ 2 ^ 500) : ENear (eSm b a x X s o).1 (eSm b a x X s o).2 W := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a1
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have T1 : 1 / 2 ^ 112 ≤ expT (val x) := by have := T_low onGrid_one (onGrid_val fx) le_rfl x0 xn; rwa [div_one] at this
  have x1 : 1 / 2 ^ 54 ≤ |val x - 1| := by
    rcases le_or_gt (1 / 2) (val x) with h | h
    · have := sep onGrid_one (onGrid_val fx) le_rfl h xn; rwa [mul_one] at this
    · rw [abs_sub_comm]; have := le_abs_self (1 - val x); have n : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 := by norm_num
      linarith only [this, n, h]
  have eL : val x - 1 - expT (val x) = Real.log (val x) := by unfold expT; ring
  obtain ⟨f1, f2, c1, c2, c3, h, fh, c4, c5⟩ := lnP_near fx fs fo h1 h2 (le_trans (by positivity) T1) TR (by rw [eL]; exact LR) R0
    (R1.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have kz := sep0 fs fh x1 T1 h2 c4 c5
  rw [eL] at c1
  clear c4 c5 T1 x1 eL h1 h2 TR xn
  simp only [eSm]
  generalize (lnP x s o).1 = k at *
  generalize (lnP x s o).2 = l at *
  obtain ⟨g1, g2, d1, d2, d3⟩ := aMul_near b fa f1 f2 a1 a2 kz c2 c3 R1 RW W0 W1
  have H : |val X - (val (a * k) + val (mulE b a k (a * k) + a * l)) - W| ≤ (1 / 2 ^ 62 + 3 / 2 ^ 71 + 5 / 2 / 2 ^ 70) * W := by
    have w : |val a * (val k + val l) - val a * Real.log (val x)| ≤ (1 / 2 ^ 62 + 3 / 2 ^ 71) * W := by
      rw [← mul_sub, abs_mul, abs_of_pos a0]
      have m := mul_le_mul_of_nonneg_left c1 a0.le
      have m2 := mul_le_mul_of_nonneg_left RW (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 62 + 3 / 2 ^ 71)
      linarith only [m, m2]
    have := abs_add_le (val (a * k) + val (mulE b a k (a * k) + a * l) - val a * (val k + val l)) (val a * (val k + val l) - val a * Real.log (val x))
    rw [show val X - (val (a * k) + val (mulE b a k (a * k) + a * l)) - W = -(val (a * k) + val (mulE b a k (a * k) + a * l) - val a * (val k + val l) +
      (val a * (val k + val l) - val a * Real.log (val x))) by rw [hW]; ring, abs_neg]
    linarith only [this, w, d3]
  obtain ⟨r1, r2, r3, r4, r5⟩ := subR_near fX g1 g2 X1 d1 d2 H (by norm_num) W0 W1
  exact ⟨r1, r2, r3.trans (mul_le_mul_of_nonneg_right (by norm_num) Wp.le), r4, r5⟩

end Mathri.Special.GammaInc
