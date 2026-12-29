/-
The product and the sum of the pairs of `Mathri.Special.F64.Wp`, normalised (`Wp.mul`, `Wp.ad2`) and not (`Wp.rmul`, `Wp.radd`).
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

/-- **The product, not normalised.** -/
theorem Wp.rmul (b : Bool) (hp : Wp k l n p X) (hq : Wp j i m q Y) (hk : k ≤ 2 ^ 47) (hj : j ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hi : i ≤ 2 ^ 10)
    (hn : n ≤ 470) (hm : m ≤ 470) (hnm : n + m ≤ 790) (hz : X = 0 ∨ Y = 0 → |X| ≤ 2 ^ 60 ∧ |Y| ≤ 2 ^ 60) :
    Wp (k + j + 2 ^ 15) (l + i + 2) (n + m) (rMul b p q) (X * Y) := by
  obtain ⟨sx, sx'⟩ := hp.head_size hk hl
  obtain ⟨sy, sy'⟩ := hq.head_size hj hi
  by_cases h0 : X = 0 ∨ Y = 0
  · obtain ⟨zx, zy⟩ := hz h0
    have c : (2 : ℝ) ^ 60 * 2 < 2 ^ (65 : ℤ) := by norm_num
    have Xn := abs_nonneg X
    have Yn := abs_nonneg Y
    have z1 : val p.1 = 0 ∧ val p.2 = 0 ∨ val q.1 = 0 ∧ val q.2 = 0 := by
      rcases h0 with h | h
      · subst h; exact .inl hp.zero
      · subst h; exact .inr hq.zero
    have w1 : val p.1 * val q.1 = 0 := by rcases z1 with z | z <;> rw [z.1] <;> ring
    have w2 : val p.1 * val q.2 = 0 := by
      rcases z1 with z | z
      · rw [z.1, zero_mul]
      · rw [z.2, mul_zero]
    have w3 : val p.2 * val q.1 = 0 := by
      rcases z1 with z | z
      · rw [z.2, zero_mul]
      · rw [z.1, mul_zero]
    have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
    have P : (0 : ℝ) ≤ 2 ^ 1000 := by positivity
    obtain ⟨f1, v1, -⟩ := op_mul hp.fh hq.fh (by rw [w1, abs_zero]; exact P)
    obtain ⟨f3, v3, -⟩ := op_mul hp.fl hq.fh (by rw [w3, abs_zero]; exact P)
    rw [w1, r0] at v1
    rw [w3, r0] at v3
    obtain ⟨f2, v2⟩ : Fin64 (mulE b p.1 q.1 (p.1 * q.1)) ∧ val (mulE b p.1 q.1 (p.1 * q.1)) = 0 := by
      cases b
      · obtain ⟨-, a, c', -⟩ := dkP_zero hp.fh hq.fh (by linarith only [sx, zx, c, Xn]) (by linarith only [sy, zy, c, Yn])
          (z1.imp And.left And.left)
        exact ⟨a, c'⟩
      · obtain ⟨a, -⟩ := op_fma hp.fh hq.fh (neg_fin f1) (by rw [w1, val_neg f1, v1]; norm_num)
        exact ⟨a, by change val (ExecFloat.Binary.fma _ _ _) = 0; rw [fma_val a, w1, val_neg f1, v1, neg_zero, add_zero, r0]⟩
    obtain ⟨f4, v4⟩ : Fin64 (pFm b p.1 q.2 (p.2 * q.1)) ∧ val (pFm b p.1 q.2 (p.2 * q.1)) = 0 := by
      cases b
      · obtain ⟨g1, u1, -⟩ := op_mul hp.fh hq.fl (by rw [w2, abs_zero]; exact P)
        rw [w2, r0] at u1
        obtain ⟨g2, u2, -⟩ := op_add g1 f3 (by rw [u1, v3, add_zero, abs_zero]; exact P)
        exact ⟨g2, by change val (_ + _) = 0; rw [u2, u1, v3, add_zero, r0]⟩
      · obtain ⟨a, -⟩ := op_fma hp.fh hq.fl f3 (by rw [w2, v3]; norm_num)
        exact ⟨a, by change val (ExecFloat.Binary.fma _ _ _) = 0; rw [fma_val a, w2, v3, add_zero, r0]⟩
    obtain ⟨f5, v5, -⟩ := op_add f2 f4 (by rw [v2, v4, add_zero, abs_zero]; exact P)
    rw [v2, v4, add_zero, r0] at v5
    rw [show X * Y = 0 by rcases h0 with h | h <;> rw [h] <;> ring]
    exact wp_zero f1 f5 v1 v5
  · obtain ⟨X0, Y0⟩ := not_or.1 h0
    obtain ⟨x, x2, hx2, hx, ex, ex2⟩ := hp.parts X0
    obtain ⟨y, y2, hy2, hy, ey, ey2⟩ := hq.parts Y0
    obtain ⟨z1, z2⟩ := wp_size_mul (hp.nz X0) (hq.nz Y0)
    have Z1 := (wp_two (show n + m ≤ 800 by omega)).1.trans z1
    have Z2 := z2.trans (wp_two (show n + m ≤ 800 by omega)).2
    have Z0 := abs_nonneg (X * Y)
    obtain ⟨-, x1, x3⟩ := hp.nz X0
    obtain ⟨-, y1, y3⟩ := hq.nz Y0
    have Xl := (wp_two hn).1.trans x1
    have Xh := x3.trans (wp_two hn).2
    have Yl := (wp_two hm).1.trans y1
    have Yh := y3.trans (wp_two hm).2
    have c1 : (1 : ℝ) / 2 ^ 480 ≤ 1 / 2 * (1 / 2 ^ 470) := by norm_num
    have c2 : (2 : ℝ) * 2 ^ 470 ≤ 2 ^ 500 := by norm_num
    have c3 : (4 : ℝ) * 2 ^ 800 ≤ 2 ^ 900 := by norm_num
    have hdx := wp_hd hx2 hx (wp_cap hl) (wp_capk hk)
    have hdy := wp_hd hy2 hy (wp_cap hi) (wp_capk hj)
    have x' := abs_le.1 hdx
    have y' := abs_le.1 hdy
    have ax : |1 + x| ≤ 1 + 1 / 2 ^ 42 := by rw [abs_le]; constructor <;> linarith only [x'.1, x'.2]
    have ay : |1 + y| ≤ 1 + 1 / 2 ^ 42 := by rw [abs_le]; constructor <;> linarith only [y'.1, y'.2]
    have exy : val p.1 * val q.1 = X * Y * ((1 + x) * (1 + y)) := by rw [ex, ey]; ring
    have axy := wp_bmul ax ay
    have axy' : |val p.1 * val q.1| ≤ 2 * |X * Y| := by
      rw [exy, abs_mul]
      have := mul_le_mul_of_nonneg_left axy Z0
      linarith only [this, Z0]
    obtain ⟨f1, f2, e1, e2⟩ := wp_mulE b hp.fh hq.fh (by linarith only [sx', Xl, c1, abs_nonneg X]) (by linarith only [sx, Xh, c2, abs_nonneg X])
      (by linarith only [sy', Yl, c1, abs_nonneg Y]) (by linarith only [sy, Yh, c2, abs_nonneg Y]) (by linarith only [axy', Z2, c3])
    obtain ⟨d1, hd1, w1⟩ := wp_rnd Z1 exy e1
    -- the cross terms
    have cx := wp_bmul hx2 ay
    have cy := wp_bmul ax hy2
    have lc := wp_cap hl
    have ic := wp_cap hi
    have l0 : 0 ≤ l / 2 ^ 53 := (abs_nonneg _).trans hx2
    have i0 : 0 ≤ i / 2 ^ 53 := (abs_nonneg _).trans hy2
    have e3 : val p.2 * val q.1 = X * Y * (x2 * (1 + y)) := by rw [ex2, ey]; ring
    obtain ⟨f3, -, e3'⟩ := op_mul hp.fl hq.fh (by
      rw [e3, abs_mul]
      have := mul_le_mul Z2 (cx.trans (show _ ≤ (1 : ℝ) by linarith only [lc, l0])) (abs_nonneg _) (by positivity)
      linarith only [this, (by norm_num : (2 : ℝ) ^ 800 ≤ 2 ^ 1000)])
    obtain ⟨d3, hd3, w3⟩ := wp_rnd Z1 e3 e3'
    have g3 : |x2 * (1 + y) + d3| ≤ (1 + 1 / 2 ^ 40) * (l / 2 ^ 53) + 1 / 2 ^ 200 := by
      have := abs_add_le (x2 * (1 + y)) d3
      linarith only [this, hd3, cx, l0]
    obtain ⟨f4, d4, hd4, w4⟩ := wp_pFm b hp.fh hq.fl f3 (Z := X * Y) (a := (1 + x) * y2) (c := x2 * (1 + y) + d3) Z1
      (by linarith only [Z2, c3, (by positivity : (0 : ℝ) < 2 ^ 800)]) (by rw [ex, ey2]; ring) w3
      (by linarith only [cy, ic, i0]) (by linarith only [g3, lc, l0])
    -- the sum
    set P := val (p.1 * q.1) with hP
    set E := val (mulE b p.1 q.1 (p.1 * q.1)) with hE
    obtain ⟨d2, hd2, w2⟩ : ∃ d2, |d2| ≤ 1 / 2 ^ 104 + 1 / 2 ^ 199 ∧ E = X * Y * ((1 + x) * (1 + y) - ((1 + x) * (1 + y) + d1) + d2) := by
      have t : |E - (val p.1 * val q.1 - P)| ≤ (1 / 2 ^ 104 + 1 / 2 ^ 199) * |X * Y| := by
        linarith only [e2, axy', Z1, (by norm_num : (1 : ℝ) / 2 ^ 999 = 1 / 2 ^ 199 * (1 / 2 ^ 800))]
      obtain ⟨d, h, w⟩ := wp_rel_zero (mul_ne_zero X0 Y0) t
      exact ⟨d, h, by rw [w1, exy] at w; linarith only [w]⟩
    have d1' : |d1| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 := by linarith only [hd1, axy]
    have tot : E + val (pFm b p.1 q.2 (p.2 * q.1)) = X * Y * (-d1 + d2 + ((1 + x) * y2 + (x2 * (1 + y) + d3) + d4)) := by rw [w2, w4]; ring
    set g := -d1 + d2 + ((1 + x) * y2 + (x2 * (1 + y) + d3) + d4) with hg
    have hd4' : |d4| ≤ 1 / 2 ^ 50 * (l / 2 ^ 53 + i / 2 ^ 53) + 1 / 2 ^ 197 := by linarith only [hd4, cy, g3, l0, i0]
    have gb : |g| ≤ (l + i + 1 + 1 / 2 ^ 20) / 2 ^ 53 := by
      have a1 := abs_le.1 d1'
      have a2 := abs_le.1 hd2
      have a3 := abs_le.1 cy
      have a4 := abs_le.1 g3
      have a5 := abs_le.1 hd4'
      rw [hg, abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, lc, ic, l0, i0]
    obtain ⟨f5, -, e5⟩ := op_add f2 f4 (by
      rw [tot, abs_mul]
      have := mul_le_mul Z2 (gb.trans (show _ ≤ (1 : ℝ) by linarith only [lc, ic])) (abs_nonneg _) (by positivity)
      linarith only [this, (by norm_num : (2 : ℝ) ^ 800 ≤ 2 ^ 1000)])
    obtain ⟨d5, hd5, w5⟩ := wp_rnd Z1 tot e5
    have hd5' : |d5| ≤ 1 / 2 ^ 94 := by linarith only [hd5, gb, lc, ic]
    refine ⟨f1, f5, .inr z1, z2, ?_, ?_⟩
    · change |val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1))| ≤ _
      rw [w5, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) Z0
      linarith only [hd5', gb]
    · change |P + val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1)) - X * Y| ≤ _
      have e : P + val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1)) - X * Y =
          X * Y * (((x + x2) + (y + y2) + (x + x2) * (y + y2)) + (d2 + d3 + d4) + (d5 - x2 * y2)) := by
        rw [w5, w1, hg]; ring
      rw [e, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ Z0
      have b1 := abs_le.1 (wp_bmul hx hy)
      have b2 := abs_le.1 (wp_bmul hx2 hy2)
      have b3 : k / 2 ^ 100 * (j / 2 ^ 100) ≤ 1 / 2 ^ 53 * (1 / 2 ^ 53) :=
        mul_le_mul (wp_capk hk) (wp_capk hj) ((abs_nonneg _).trans hy) (by positivity)
      have b4 : l / 2 ^ 53 * (i / 2 ^ 53) ≤ 1 / 2 ^ 43 * (1 / 2 ^ 43) := mul_le_mul lc ic i0 (by positivity)
      have hd3' : |d3| ≤ 1 / 2 ^ 94 := by linarith only [hd3, cx, lc, l0]
      have a0 := abs_le.1 hx
      have a1 := abs_le.1 hy
      have a2 := abs_le.1 hd2
      have a3 := abs_le.1 hd3'
      have a4 := abs_le.1 hd4'
      have a5 := abs_le.1 hd5'
      rw [abs_le]
      constructor <;> linarith only [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, b1.1, b1.2, b2.1, b2.2, b3, b4, lc, ic]

/-- **The product.** -/
theorem Wp.mul (b : Bool) (hp : Wp k l n p X) (hq : Wp j i m q Y) (hk : k ≤ 2 ^ 45) (hj : j ≤ 2 ^ 45) (hl : l ≤ 2 ^ 8) (hi : i ≤ 2 ^ 8)
    (hn : n ≤ 470) (hm : m ≤ 470) (hnm : n + m ≤ 790) (hz : X = 0 ∨ Y = 0 → |X| ≤ 2 ^ 60 ∧ |Y| ≤ 2 ^ 60) :
    Wp (k + j + 2 ^ 15) (9 / 8) (n + m) (pMul b p q) (X * Y) :=
  (hp.rmul b hq (hk.trans (by norm_num)) (hj.trans (by norm_num)) (hl.trans (by norm_num)) (hi.trans (by norm_num)) hn hm hnm hz).nrm
    (by norm_num at hk hj ⊢; linarith only [hk, hj]) (by norm_num at hl hi ⊢; linarith only [hl, hi]) (by omega)

/-- **The sum of two pairs of the same sign, not normalised.** -/
theorem Wp.radd (hp : Wp k l n p X) (hq : Wp k l n q Y) (hXY : 0 ≤ X * Y) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10)
    (l0 : 0 ≤ l) (hn : n ≤ 790) : Wp (k + 2 ^ 7) (l + 2) (n + 1) (rAdd p q) (X + Y) := by
  have sz : |X + Y| = |X| + |Y| := by
    rcases le_total 0 X with h | h
    · rcases h.eq_or_lt with rfl | h'
      · simp
      · rw [abs_of_pos h', abs_of_nonneg (nonneg_of_mul_nonneg_right hXY h'), abs_of_nonneg (add_nonneg h (nonneg_of_mul_nonneg_right hXY h'))]
    · rcases h.eq_or_lt with rfl | h'
      · simp
      · have y0 : Y ≤ 0 := nonpos_of_mul_nonneg_right hXY h'
        rw [abs_of_neg h', abs_of_nonpos y0, abs_of_nonpos (add_nonpos h y0)]; ring
  have B9 : (2 : ℝ) * 2 ^ 790 ≤ 2 ^ 900 := by norm_num
  have B10 : (8 : ℝ) * 2 ^ 790 ≤ 2 ^ 1000 := by norm_num
  have Xn := abs_nonneg X
  have Yn := abs_nonneg Y
  have Xh := hp.hi.trans (wp_two hn).2
  have Yh := hq.hi.trans (wp_two hn).2
  obtain ⟨sx, -⟩ := hp.head_size hk hl
  obtain ⟨sy, -⟩ := hq.head_size hk hl
  obtain ⟨f1, f2, v, e⟩ := t2s_spec hp.fh hq.fh (by linarith only [sx, Xh, B9, Xn]) (by linarith only [sy, Yh, B9, Yn])
  have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
  by_cases h0 : X = 0 ∧ Y = 0
  · obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨a1, a2⟩ := hp.zero
    obtain ⟨b1, b2⟩ := hq.zero
    have P : (0 : ℝ) ≤ 2 ^ 1000 := by positivity
    obtain ⟨f3, v3, -⟩ := op_add hp.fl hq.fl (by rw [a2, b2, add_zero, abs_zero]; exact P)
    rw [a2, b2, add_zero, r0] at v3
    rw [a1, b1, add_zero, r0] at v
    rw [v, a1, b1, zero_add, add_zero] at e
    obtain ⟨f4, v4, -⟩ := op_add f2 f3 (by rw [e, v3, add_zero, abs_zero]; exact P)
    rw [e, v3, add_zero, r0] at v4
    rw [add_zero]; exact wp_zero f1 f4 v v4
  have lo : 1 / 2 ^ n ≤ |X + Y| := by
    rw [sz]
    by_cases x0 : X = 0
    · linarith only [hq.lo.resolve_left fun h => h0 ⟨x0, h⟩, Xn]
    · linarith only [hp.lo.resolve_left x0, Yn]
  set Z := |X + Y| with hZ
  have Z1 := (wp_two (show n ≤ 800 by omega)).1.trans lo
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * Z := by linarith only [Z1, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 200 * (1 / 2 ^ 800))]
  have Zh : Z ≤ 2 * 2 ^ 790 := by linarith only [sz, Xh, Yh]
  have Z0 : 0 ≤ Z := abs_nonneg _
  -- the low parts
  have lc := wp_cap hl
  have aZ : l / 2 ^ 53 * Z = l / 2 ^ 53 * |X| + l / 2 ^ 53 * |Y| := by rw [sz]; ring
  have aZ' : l / 2 ^ 53 * Z ≤ 1 / 2 ^ 43 * Z := mul_le_mul_of_nonneg_right lc Z0
  have aZ0 : 0 ≤ l / 2 ^ 53 * Z := by positivity
  have h2 : |val p.2 + val q.2| ≤ l / 2 ^ 53 * Z := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hp.ln, hq.ln, aZ]
  have hs : |val p.1 + val q.1| ≤ (1 + 1 / 2 ^ 42) * Z := by
    refine (abs_add_le _ _).trans ?_
    linarith only [sx, sy, sz]
  have ht : |val (t2s p.1 q.1).2| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 * Z := by
    have r := rerr (val p.1 + val q.1)
    rw [← v, abs_sub_comm] at r
    rw [show val (t2s p.1 q.1).2 = val p.1 + val q.1 - val (t2s p.1 q.1).1 by linarith only [e]]
    linarith only [r, hs, t1000, Z0]
  obtain ⟨f3, -, e3⟩ := op_add hp.fl hq.fl (by linarith only [h2, aZ', Zh, B10, Z0])
  have h3 : |val (p.2 + q.2)| ≤ (1 + 1 / 2 ^ 50) * (l / 2 ^ 53 * Z) + 1 / 2 ^ 200 * Z := by
    have := abs_add_le (val (p.2 + q.2) - (val p.2 + val q.2)) (val p.2 + val q.2)
    rw [sub_add_cancel] at this
    linarith only [this, e3, h2, t1000, aZ0]
  have h4 : |val (t2s p.1 q.1).2 + val (p.2 + q.2)| ≤ (1 + 1 / 2 ^ 50) * (l / 2 ^ 53 * Z) + (1 + 1 / 2 ^ 39) / 2 ^ 53 * Z := by
    refine (abs_add_le _ _).trans ?_
    linarith only [ht, h3, Z0]
  obtain ⟨f4, -, e4⟩ := op_add f2 f3 (by linarith only [h4, aZ', Zh, B10, Z0])
  refine ⟨f1, f4, .inr ((wp_two (Nat.le_succ n)).1.trans lo), ?_, ?_, ?_⟩
  · rw [← hZ, sz, pow_succ]; linarith only [hp.hi, hq.hi]
  · change |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ _
    have := abs_add_le (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) (val (t2s p.1 q.1).2 + val (p.2 + q.2))
    rw [sub_add_cancel] at this
    rw [show (l + 2) / 2 ^ 53 * |X + Y| = l / 2 ^ 53 * Z + 2 / 2 ^ 53 * Z by rw [hZ]; ring]
    linarith only [this, e4, h4, t1000, aZ', aZ0, Z0]
  · change |val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (X + Y)| ≤ _
    rw [show val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (X + Y) =
      (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) + (val (p.2 + q.2) - (val p.2 + val q.2)) +
        ((val p.1 + val p.2 - X) + (val q.1 + val q.2 - Y)) by linarith only [e]]
    refine (abs_add_three _ _ _).trans ?_
    have := abs_add_le (val p.1 + val p.2 - X) (val q.1 + val q.2 - Y)
    rw [show (k + 2 ^ 7) / 2 ^ 100 * |X + Y| = k / 2 ^ 100 * |X| + k / 2 ^ 100 * |Y| + 2 ^ 7 / 2 ^ 100 * Z by rw [← hZ, sz]; ring]
    linarith only [this, hp.err, hq.err, e3, e4, h2, h4, t1000, aZ', aZ0, Z0]

/-- **The sum of two pairs of the same sign.** -/
theorem Wp.ad2 (hp : Wp k l n p X) (hq : Wp k l n q Y) (hXY : 0 ≤ X * Y) (hk : k ≤ 2 ^ 46) (hl : l ≤ 2 ^ 9) (l0 : 0 ≤ l)
    (hn : n ≤ 790) : Wp (k + 2 ^ 7) (9 / 8) (n + 1) (pAd2 p q) (X + Y) :=
  (hp.radd hq hXY (hk.trans (by norm_num)) (hl.trans (by norm_num)) l0 hn).nrm (by norm_num at hk ⊢; linarith only [hk])
    (by norm_num at hl ⊢; linarith only [hl]) (by omega)

end Mathri.Special.F64
