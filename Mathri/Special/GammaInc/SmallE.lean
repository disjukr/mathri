/-
`e^(-W)` and `1 - e^(-W)` as `Q` needs them for `a ≤ 1`, `x ≤ 1`: from the kernel's pair (`qMid`), and for `W` up to `2^-8`, where the
difference from 1 would cancel, from a polynomial (`em2`, `qLow`).
-/
module

public import Mathri.Special.GammaInc.SmallEm
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What `combo` needs of its first five arguments, for `V = e^(-W)`. -/
structure QIn (V : ℝ) (T f g hh ll : Binary64) (φ γ ε ε' : ℝ) : Prop where
  fT : Fin64 T
  ff : Fin64 f
  fg : Fin64 g
  fh : Fin64 hh
  fl : Fin64 ll
  T1 : |val T| ≤ 1001 / 1000
  h1 : |val hh| ≤ 2
  l1 : |val ll| ≤ 1 / 2 ^ 52
  hf : |val f| ≤ φ
  hg : |val g| ≤ γ
  s : |val hh + val ll - val f - (1 - V)| ≤ ε
  t : |V - val T - val g| ≤ ε'

/-- `e^δ` in the second part of the kernel's pair, for a small exponent. -/
private theorem qMid_real {t f T d δ : ℝ} (T0 : 0 < T) (t0 : 1 / 2 ≤ T) (t1 : T ≤ 2) (e : |t + f - T| ≤ 44 / 2 ^ 69 * T) (hf : |f| ≤ T / 2 ^ 12) (hd : |d| ≤ 112 / 100 / 2 ^ 53)
    (hδ : |δ| ≤ 112 / 100 / 2 ^ 53) : |t * d| ≤ 1 / 2 ^ 50 ∧ ∀ {m g : ℝ}, |m - t * d| ≤ 1 / 2 ^ 53 * |t * d| + 1 / 2 ^ 1000 → |g - (f + m)| ≤ 1 / 2 ^ 53 * |f + m| + 1 / 2 ^ 1000 →
      |t + g - T * Real.exp δ| ≤ (1002 / 1000 * |d - δ| + 1225 / 1000 / 2 ^ 63) * (T * Real.exp δ) ∧ |g| ≤ 1001 / 1000 / 2 ^ 12 * (T * Real.exp δ) ∧ True := by
  have hx : |Real.exp δ - 1 - δ| ≤ 1 / 2 ^ 105 := by
    refine (Real.abs_exp_sub_one_sub_id_le (hδ.trans (by norm_num))).trans ?_
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hδ 2).trans (by norm_num)
  have ex := abs_le.1 hx
  have dl' := abs_le.1 hδ
  have n : (112 : ℝ) / 100 / 2 ^ 53 + 1 / 2 ^ 105 ≤ 1 / 2 ^ 51 := by norm_num
  have V1 := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 51 ≤ Real.exp δ by linarith only [ex.1, dl'.1, n]) T0.le
  have V2 := mul_le_mul_of_nonneg_left (show Real.exp δ ≤ 1 + 1 / 2 ^ 51 by linarith only [ex.2, dl'.2, n]) T0.le
  set V := T * Real.exp δ with hV
  have a1 : |t - T| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 60) * T := by
    have := abs_sub (t + f - T) f; rw [show t + f - T - f = t - T by ring] at this; linarith only [this, e, hf, T0]
  have ht : |t| ≤ 10003 / 10000 * T := by have := abs_le_of_sub a1; rw [abs_of_pos T0] at this; linarith only [this, T0]
  have td : |t * d| ≤ 113 / 100 / 2 ^ 53 * T := by
    rw [abs_mul]; have := mul_le_mul ht hd (abs_nonneg _) (by positivity); linarith only [this, T0]
  refine ⟨td.trans ((mul_le_mul_of_nonneg_left t1 (by positivity)).trans (by norm_num)), fun {m g} hm hg => ?_⟩
  have big : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * T := le_trans (by norm_num) (mul_le_mul_of_nonneg_left t0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  have hm' : |m| ≤ 114 / 100 / 2 ^ 53 * T := by have := abs_le_of_sub hm; linarith only [this, td, big, T0]
  have fm : |f + m| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 52) * T := (abs_add_le _ _).trans (by linarith only [hf, hm', T0])
  refine ⟨?_, ?_, trivial⟩
  · have k1 := abs_add_le (g - (f + m)) (m - t * d)
    have k2 := abs_add_le (t + f - T) (t * (d - δ))
    have k3 := abs_add_le ((t - T) * δ) (-(T * (Real.exp δ - 1 - δ)))
    have k4 := abs_add_le (g - (f + m) + (m - t * d)) (t + f - T + t * (d - δ))
    have k5 := abs_add_le (g - (f + m) + (m - t * d) + (t + f - T + t * (d - δ))) ((t - T) * δ + -(T * (Real.exp δ - 1 - δ)))
    rw [show g - (f + m) + (m - t * d) + (t + f - T + t * (d - δ)) + ((t - T) * δ + -(T * (Real.exp δ - 1 - δ))) = t + g - V by rw [hV]; ring] at k5
    rw [abs_neg, abs_mul T, abs_of_pos T0, abs_mul (t - T)] at k3
    rw [abs_mul t] at k2
    have a2 := mul_le_mul a1 hδ (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left hx T0.le
    have a4 := mul_le_mul_of_nonneg_right ht (abs_nonneg (d - δ))
    have a5 := mul_le_mul_of_nonneg_left V1 (abs_nonneg (d - δ))
    have a6 := mul_nonneg (abs_nonneg (d - δ)) T0.le
    linarith only [k1, k2, k3, k4, k5, hg, hm, td, fm, e, a2, a3, a4, a5, a6, big, V1, T0]
  · have := abs_le_of_sub hg
    linarith only [this, fm, V1, big, T0]

/-- The scale `2^j` and the kernel's pair with the second part of the exponent. -/
theorem qMid (_b : Bool) {K : Ker64} (hK : ChKerGood K) {E El : Binary64} {W : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (W1 : W ≤ 11 / 10) :
    let k := K (-E)
    let q := scaleF (d64 4607182418800017408) k.2.2
    let f := (k.2.1 + k.1 * (-El)) * q
    let d := t2s (d64 4607182418800017408) (-(k.1 * q))
    QIn (Real.exp (-W)) (k.1 * q) f f d.1 d.2 (101 / 100 / 2 ^ 12) (101 / 100 / 2 ^ 12) ((13 / 10 + 21 / 10 * W) / 2 ^ 63) ((13 / 10 + 21 / 10 * W) / 2 ^ 63) := by
  obtain ⟨fo, vo⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this
  have l0 := Mathri.Real.log2_gt
  have h1 := H.hi
  have h2 := H.lo
  have h3 := H.sum
  have h1' := abs_le.1 h1
  have mW : 101 / 100 * (1 / 2 ^ 53) * W ≤ 112 / 100 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left W1 (by positivity : (0 : ℝ) ≤ 101 / 100 * (1 / 2 ^ 53)); exact this.trans (by norm_num)
  have n53 : (112 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 1000 := by norm_num
  have vE : val (-E) = -val E := val_neg H.fE
  have vl : val (-El) = -val El := val_neg H.fl
  obtain ⟨j, T, ft, ff, t0, t1, hE, e2, hf, fC, vC⟩ := expC_spec (n := 0) hK fo (by rw [vo]; norm_num) (by norm_num) (neg_fin H.fE)
    (by rw [vE]; linarith only [h1'.2, W1, mW, n53, l0]) (by rw [vE]; linarith only [h1'.1, W0, mW, n53, l0]) (by rw [vE]; push_cast; linarith only [h1'.2, W1, mW, n53, l0])
    (by rw [vE]; push_cast; linarith only [h1'.1, W0, mW, n53, l0])
  rw [zero_add] at vC
  rw [vE] at hE
  intro k q f d
  have k1 : Fin64 (-El) := neg_fin H.fl
  change Fin64 k.1 at ft
  change Fin64 k.2.1 at ff
  change Fin64 q at fC
  change val q = 2 ^ j at vC
  change |val k.1 + val k.2.1 - T| ≤ 44 / 2 ^ 69 * T at e2
  change |val k.2.1| ≤ T / 2 ^ 12 at hf
  simp only [f, d]
  clear f d
  generalize k.1 = t at *
  generalize k.2.1 = f at *
  generalize q = s at *
  clear k q H hK K
  have T0 : 0 < T := by linarith only [t0]
  have J0 : (0 : ℝ) < 2 ^ j := by positivity
  -- the pair times `e^(E - W)`, before the scale
  have tb := qMid_real (d := -val El) (δ := val E - W) T0 t0 t1 e2 hf (by rw [abs_neg]; exact h2.trans mW) (h1.trans mW)
  obtain ⟨g1, -, r1⟩ := op_mul ft k1 (by
    rw [vl]; exact tb.1.trans (by norm_num))
  rw [vl] at r1
  have fm : |val f + val (t * -El)| ≤ 1 := by
    have := abs_le_of_sub r1; have k := abs_add_le (val f) (val (t * -El))
    have n : (1 : ℝ) / 2 ^ 50 + (1 / 2 ^ 53 * (1 / 2 ^ 50) + 1 / 2 ^ 1000) ≤ 1 / 4 := by norm_num
    linarith only [this, k, tb.1, hf, t1, n]
  obtain ⟨g2, -, r2⟩ := op_add ff g1 (fm.trans (by norm_num))
  obtain ⟨m1, m2, m3⟩ := tb.2 r1 r2
  generalize f + t * -El = g at *
  have sm : |-val El - (val E - W)| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * W := by
    rw [show -val El - (val E - W) = -(val E + val El - W) by ring, abs_neg]; exact h3
  have V : Real.exp (-W) = T * Real.exp (val E - W) * 2 ^ j := by
    rw [mul_right_comm, hE, ← Real.exp_add]; ring_nf
  have V0 : 0 < Real.exp (-W) := Real.exp_pos _
  have V1 : Real.exp (-W) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [W0])
  have V2 : 3 / 10 ≤ Real.exp (-W) := by
    have h : Real.exp (-1) * Real.exp (-(1 / 10)) ≤ Real.exp (-W) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [W1])
    have h2 : 1 - 1 / 10 ≤ Real.exp (-(1 / 10)) := by have := Real.add_one_le_exp (-(1 / 10) : ℝ); linarith only [this]
    have h3 := mul_le_mul Real.exp_neg_one_gt_d9.le h2 (by norm_num) (Real.exp_pos _).le
    exact le_trans (by norm_num) (h3.trans h)
  rw [V] at V0 V1 V2 ⊢
  generalize T * Real.exp (val E - W) = U at *
  have U0 : 0 < U := by by_contra h; have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) J0.le; linarith only [this, V0]
  have tU : |val t - U| ≤ 101 / 100 / 2 ^ 12 * U := by
    have := abs_sub (val t + val g - U) (val g)
    rw [show val t + val g - U - val g = val t - U by ring] at this
    have n := mul_le_mul_of_nonneg_right sm U0.le
    have n2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 62 + 1 / 2 ^ 67)) U0.le
    linarith only [this, m1, m2, n, n2, U0]
  have tj : |val t * 2 ^ j - U * 2 ^ j| ≤ 101 / 100 / 2 ^ 12 * (U * 2 ^ j) := by
    rw [← sub_mul, abs_mul, abs_of_pos J0]; have := mul_le_mul_of_nonneg_right tU J0.le; linarith only [this]
  have tj' := abs_le.1 tj
  have n12 := mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 101 / 100 / 2 ^ 12)
  have m12 : (101 : ℝ) / 100 / 2 ^ 12 * 1 ≤ 1 / 1000 := by norm_num
  have Tl : 1 / 4 ≤ val t * 2 ^ j := by linarith only [tj'.1, V2, n12, m12]
  have Th : val t * 2 ^ j ≤ 1001 / 1000 := by linarith only [tj'.2, V1, n12, m12]
  obtain ⟨p1, pv, -⟩ := op_mul ft fC (by rw [vC, abs_of_pos (by linarith only [Tl])]; exact Th.trans (by norm_num))
  have pv : val (t * s) = val t * 2 ^ j := by
    rw [pv, vC]; exact roundAt_of_onGrid (scale_exact (onGrid_val ft) j (by rw [abs_of_pos (by linarith only [Tl])]; exact le_trans (by norm_num) Tl))
  have gj : |val g * 2 ^ j| ≤ 1005 / 1000 / 2 ^ 12 := by
    rw [abs_mul, abs_of_pos J0]
    have := mul_le_mul_of_nonneg_right m2 J0.le
    have k := mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 12)
    linarith only [this, k]
  obtain ⟨p2, pv2, pe⟩ := op_mul g2 fC (by rw [vC]; exact gj.trans (by norm_num))
  rw [vC] at pe pv2
  have pe : |val (g * s) - val g * 2 ^ j| ≤ 1 / 2 ^ 999 := by
    rcases le_or_gt (1 / 2 ^ 1022) |val g * 2 ^ j| with h | h
    · rw [pv2, roundAt_of_onGrid (scale_exact (onGrid_val g2) j h), sub_self, abs_zero]; positivity
    · have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1022) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 999 := by norm_num
      linarith only [pe, h, n]
  have vn : val (-(t * s)) = -val (t * s) := val_neg p1
  obtain ⟨z1, z2, zv, zs⟩ := t2s_spec fo (neg_fin p1) (by rw [vo]; norm_num) (by rw [vn, abs_neg, pv, abs_of_pos (by linarith only [Tl])]; exact Th.trans (by norm_num))
  have ze := rerr (val (d64 4607182418800017408) + val (-(t * s)))
  rw [← zv] at ze
  rw [vo, vn, pv] at ze zs
  have oT : |1 + -(val t * 2 ^ j)| ≤ 1 := abs_le.2 ⟨by linarith only [Th], by linarith only [Tl]⟩
  have nn : (1 : ℝ) / 2 ^ 53 * 1 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
  have nn2 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
  have ng : (1 : ℝ) / 2 ^ 999 ≤ 1 / 100 / 2 ^ 63 := by norm_num
  have main : |U * 2 ^ j - val t * 2 ^ j - val (g * s)| ≤ (13 / 10 + 21 / 10 * W) / 2 ^ 63 := by
    have k1 := abs_add_le (-((val t + val g - U) * 2 ^ j)) (-(val (g * s) - val g * 2 ^ j))
    rw [abs_neg, abs_neg, abs_mul, abs_of_pos J0, show -((val t + val g - U) * 2 ^ j) + -(val (g * s) - val g * 2 ^ j) = U * 2 ^ j - val t * 2 ^ j - val (g * s) by ring] at k1
    have k2 := mul_le_mul_of_nonneg_right m1 J0.le
    have k3 := mul_le_mul_of_nonneg_left V1 (by have := abs_nonneg (-val El - (val E - W)); positivity : (0 : ℝ) ≤ 1002 / 1000 * |-val El - (val E - W)| + 1225 / 1000 / 2 ^ 63)
    linarith only [k1, k2, k3, pe, gj, ng, sm, W0]
  refine ⟨p1, p2, p2, z1, z2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pv, abs_of_pos (by linarith only [Tl])]; exact Th
  · have := abs_le_of_sub ze; linarith only [this, oT, nn, nn2]
  · rw [show val (t2s (d64 4607182418800017408) (-(t * s))).2 = -(val (t2s (d64 4607182418800017408) (-(t * s))).1 - (1 + -(val t * 2 ^ j))) by linarith only [zs], abs_neg]
    linarith only [ze, oT, nn]
  · have := abs_le_of_sub pe
    have n : (1 : ℝ) / 100 / 2 ^ 63 + 1005 / 1000 / 2 ^ 12 ≤ 101 / 100 / 2 ^ 12 := by norm_num
    linarith only [this, gj, ng, n]
  · have := abs_le_of_sub pe
    have n : (1 : ℝ) / 100 / 2 ^ 63 + 1005 / 1000 / 2 ^ 12 ≤ 101 / 100 / 2 ^ 12 := by norm_num
    linarith only [this, gj, ng, n]
  · rw [zs, show 1 + -(val t * 2 ^ j) - val (g * s) - (1 - U * 2 ^ j) = U * 2 ^ j - val t * 2 ^ j - val (g * s) by ring]; exact main
  · rw [pv]; exact main

/-- The arguments for a small exponent: `1 - T` is replaced by `E`. -/
theorem qLow {E El : Binary64} {W : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (hE : val E ≤ 1 / 2 ^ 8) :
    let f := em2 E El
    QIn (Real.exp (-W)) (d64 4607182418800017408) f (f - E) E (SL.word 0) (103 / 100 / 2 ^ 9 * W + 1 / 2 ^ 980) (101 / 100 / 2 ^ 8) (17 / 16 / 2 ^ 57 * W + 1 / 2 ^ 980) (11 / 10 / 2 ^ 53 * W + 1 / 2 ^ 980) := by
  obtain ⟨fo, vo⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this
  obtain ⟨fz, vz⟩ : Fin64 (SL.word 0) ∧ val (SL.word 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
  obtain ⟨g1, g2, g3⟩ := em2_near H W0 hE
  have h1' := abs_le.1 H.hi
  have fE := H.fE
  clear H
  intro f
  change Fin64 f at g1
  change |val f| ≤ _ at g2
  change |val E - val f - _| ≤ _ at g3
  generalize f = u at *
  have t : (1 : ℝ) / 2 ^ 990 * 2 ≤ 1 / 2 ^ 980 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 990 := by positivity
  have t9 : (1 : ℝ) / 2 ^ 980 ≤ 1 / 2 ^ 20 := by norm_num
  have e0 : 0 ≤ val E := by linarith only [h1'.1, W0]
  have W1 : W ≤ 1001 / 1000 / 2 ^ 8 := by linarith only [h1'.1, hE, W0]
  have n1 : |val E| ≤ 1 / 2 ^ 8 := by rw [abs_of_nonneg e0]; exact hE
  -- `u - E = -(1 - V) + …`
  have V1 : 0 ≤ 1 - Real.exp (-W) := by linarith only [Real.exp_le_one_iff.2 (by linarith only [W0] : -W ≤ 0)]
  have V2 : 1 - Real.exp (-W) ≤ W := by have := Real.add_one_le_exp (-W); linarith only [this]
  have b := abs_le.1 g3
  have s : |val u - val E| ≤ (1 + 1 / 2 ^ 57) * W + 1 / 2 ^ 990 := abs_le.2 ⟨by linarith only [b.2, V2], by linarith only [b.1, V1, W0]⟩
  have n2 : (1 + 1 / 2 ^ 57) * (1001 / 1000 / 2 ^ 8 : ℝ) + 1 / 2 ^ 990 ≤ 1002 / 1000 / 2 ^ 8 := by norm_num
  have s' : |val u - val E| ≤ 1002 / 1000 / 2 ^ 8 := by linarith only [s, W1, n2]
  obtain ⟨p1, -, p2⟩ := op_sub g1 fE (s'.trans (by norm_num))
  refine ⟨fo, g1, p1, fE, fz, by rw [vo]; norm_num, n1.trans (by norm_num), by rw [vz]; norm_num, by linarith only [g2, W0, t, t0], ?_, ?_, ?_⟩
  · have := abs_le_of_sub p2
    have n : (1 : ℝ) / 2 ^ 53 * (1002 / 1000 / 2 ^ 8) + 1 / 2 ^ 1000 + 1002 / 1000 / 2 ^ 8 ≤ 101 / 100 / 2 ^ 8 := by norm_num
    linarith only [this, s', n]
  · rw [vz, add_zero]; linarith only [g3, W0, t, t0]
  · have := abs_add_le (val E - val u - (1 - Real.exp (-W))) (-(val (u - E) - (val u - val E)))
    rw [abs_neg, show val E - val u - (1 - Real.exp (-W)) + -(val (u - E) - (val u - val E)) = Real.exp (-W) - 1 - val (u - E) by ring] at this
    rw [vo]; linarith only [this, g3, p2, s, W0, t, t0, t1]

end Mathri.Special.GammaInc
