/-
`zeta(s, q)` without direct terms (`farF`), for `q ≥ 14` and `s ≤ 3q/8`, is within an ulp (`far`): `q^(1-s)` times the
bracket `1/(s-1) + (1/q)(1/2 + a(B2/2! + …))`, `a = s/q`, which `far_brk` has as a pair.

The bound, in units of `2^-55 ζ(s, q)`, of which `BackAbs` allows 29/16: 1.00 from the power, 0.6 from the bracket, whose
corrections are at most 0.011 of it, 0.15 from its product with the power and below 0.01 from the formula's remainder.
-/
module

public import Mathri.Special.Zeta.F64.Terms
public import Mathri.Special.Zeta.Bounds
import Mathri.Special.Zeta.F64.FarBrk
import Mathri.Special.Zeta.F64.Bnd
import Mathri.Special.F64.BackAbs
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.Ovf
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The product of the power and the bracket. -/
private theorem prod_core (b : Bool) {Y A w R : ℝ} {T W h l : Binary64} (t : Trm Y T W) (hY : Y ≤ 2 ^ 256) (fh : Fin64 h)
    (fl : Fin64 l) (w0 : 0 < w) (wA : w ≤ 317 / 1000 * A) (A0 : 1 / 2 ^ 11 ≤ A) (A1 : A ≤ 2 ^ 53)
    (eh : |val h - A| ≤ 3 / 2 ^ 53 * A) (bl : |val l| ≤ 34 / 1000 * w + 4 / 2 ^ 53 * A)
    (eC : |val h + val l - (A + w * R)| ≤ 47 / 100 / 2 ^ 53 * w + 1 / 2 ^ 100 * A) :
    let p := T * h
    let r := p + (ma b T l (pdTP (!b) T h p) + W * (h + l))
    Fin64 r ∧ |val r| ≤ 2 ^ (1000 : ℤ) ∧ ∃ z, val r = Model.roundAt fmt z ∧
      |z - (val T + val W) * (A + w * R)| ≤
        1 / 2 ^ 53 * (575 / 1000 * (val T * w) + 5 / 1000 * (val T * A)) + 1 / 2 ^ 990 := by
  intro p
  change Fin64 (p + (ma b T l (pdTP (!b) T h p) + W * (h + l))) ∧
    |val (p + (ma b T l (pdTP (!b) T h p) + W * (h + l)))| ≤ 2 ^ (1000 : ℤ) ∧
      ∃ z, val (p + (ma b T l (pdTP (!b) T h p) + W * (h + l))) = Model.roundAt fmt z ∧ _
  have t0 := t.T0
  have tY := t.le
  have fT := t.fT
  have fW := t.fW
  have aW := t.aW
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have TA := mul_nonneg t0 Ap.le
  have Tw := mul_nonneg t0 w0.le
  have TwA : val T * w ≤ 317 / 1000 * (val T * A) := by
    have := mul_le_mul_of_nonneg_left wA t0; linarith only [this]
  have T1 : val T ≤ 2 ^ 257 := by linarith only [tY, hY, (by norm_num : (2 : ℝ) ^ 256 * (1002 / 1000) ≤ 2 ^ 257)]
  have TAB : val T * A ≤ 2 ^ 310 := (mul_le_mul T1 A1 Ap.le (by positivity)).trans (by norm_num)
  have at0 := abs_of_nonneg t0
  have q1 : |val T * val h - val T * A| ≤ 3 / 2 ^ 53 * (val T * A) := by
    rw [← mul_sub]; have := pm at0.le eh; linarith only [this]
  have q2 : |val T * val l| ≤ 34 / 1000 * (val T * w) + 4 / 2 ^ 53 * (val T * A) := by
    have := pm at0.le bl; linarith only [this]
  have q3 := abs_le_of_sub q1
  rw [abs_of_nonneg TA] at q3
  obtain ⟨h1, h2⟩ := abs_le.1 eh
  have hp : 0 < val h := by linarith only [h1, Ap]
  have c : ∀ y : ℝ, |y| ≤ 2 ^ 320 → |y| ≤ 2 ^ 1000 := fun y hy => hy.trans (by norm_num)
  have n320 : (2 : ℝ) ^ 310 * 4 + 1 ≤ 2 ^ 320 := by norm_num
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_num
  obtain ⟨fp, fe, ee⟩ := prod (!b) fT fh (by rw [abs_of_pos hp]; norm_num; linarith only [h1, A0, Ap])
    (by rw [abs_of_pos hp]; norm_num at A1 h2 ⊢; linarith only [h2, A1])
    (t.cs.imp And.left fun g => ⟨by rw [at0]; exact g.1, by rw [at0]; exact T1.trans (by norm_num)⟩)
    (by rw [z1000]; exact c _ (by linarith only [q3, TAB, n320, TA]))
  have rp := rerr (val T * val h)
  rw [← mul_val fp] at rp
  change Fin64 p at fp
  change |val p - _| ≤ _ at rp
  change Fin64 (pdTP (!b) T h p) at fe
  change val p + val (pdTP (!b) T h p) = _ at ee
  have e0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
  have e2 : (1 : ℝ) / 2 ^ 998 = 1 / 2 ^ 1000 * 4 := by norm_num
  have e3 : (1 : ℝ) / 2 ^ 990 = 1 / 2 ^ 1000 * 1024 := by norm_num
  have be : |val (pdTP (!b) T h p)| ≤ 102 / 100 / 2 ^ 53 * (val T * A) + 1 / 2 ^ 1000 := by
    rw [show val (pdTP (!b) T h p) = -(val p - val T * val h) by linarith only [ee], abs_neg]
    linarith only [rp, q3, TA]
  clear_value p
  generalize pdTP (!b) T h p = e at *
  obtain ⟨fm, em⟩ := ma_rn b fT fl fe (M := 2 ^ 320) (by linarith only [q2, TwA, TAB, n320, TA])
    (by linarith only [be, e1, TAB, n320, TA]) (by norm_num)
  have a1 := abs_add_le (val T * val l) (val e)
  have bm := abs_le_of_sub em
  generalize F64.ma b T l e = m at *
  have a2 := abs_add_le (val h) (val l)
  have ah : |val h| ≤ (1 + 3 / 2 ^ 53) * A := by rw [abs_of_pos hp]; linarith only [h2]
  obtain ⟨fg, -, eg⟩ := op_add fh fl ((show _ ≤ (2 : ℝ) ^ 60 by
    norm_num at ah bl A1 ⊢; linarith only [ah, bl, A1, a2, wA]).trans (by norm_num))
  have bg0 : |val h + val l| ≤ (1 + 1 / 2 ^ 49) * A + 34 / 1000 * w := by linarith only [a2, ah, bl, Ap]
  have tinyA : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * A :=
    tiny0.trans (by linarith only [A0, (by norm_num : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 11))])
  have eg2 : |val (h + l) - (val h + val l)| ≤ 102 / 100 / 2 ^ 53 * A + 35 / 1000 / 2 ^ 53 * w := by
    linarith only [eg, bg0, Ap, w0, tinyA]
  have bg : |val (h + l)| ≤ (1 + 1 / 2 ^ 48) * A + 35 / 1000 * w := by
    have := abs_le_of_sub eg2; linarith only [this, bg0, Ap, w0]
  have w1 := pm aW bg
  have w2 := pm aW eg2
  have w3 : |val W * val (h + l)| ≤ 1602 / 1000000 * (val T * A) + 56 / 1000000 * (val T * w) := by
    linarith only [w1, TA, Tw]
  have w4 : |val W * (val (h + l) - (val h + val l))| ≤
      164 / 100000 / 2 ^ 53 * (val T * A) + 56 / 1000000 / 2 ^ 53 * (val T * w) := by
    linarith only [w2, TA, Tw]
  clear w1 w2
  obtain ⟨fw, -, ew⟩ := op_mul fW fg (c _ (by linarith only [w3, TwA, TAB, n320, TA]))
  have bw := abs_le_of_sub ew
  generalize val (h + l) = g at *
  have a3 := abs_add_le (val m) (val (W * (h + l)))
  obtain ⟨f5, -, r5⟩ := op_add fm fw (c _ (by linarith only [a3, bm, bw, w3, a1, q2, be, TwA, TAB, n320, TA, e1, e2]))
  have b5 := abs_le_of_sub r5
  generalize m + W * (h + l) = pl at *
  have bp := abs_le_of_sub rp
  have a6 := abs_add_le (val p) (val pl)
  have b6 : |val p + val pl| ≤ 2 * (val T * A) + 1 := by
    linarith only [a6, bp, q3, b5, a3, bm, bw, w3, a1, q2, be, TwA, TA, e1, e2]
  obtain ⟨f10, v10, r10⟩ := op_add fp f5 (c _ (by linarith only [b6, TAB, n320]))
  have b10 := abs_le_of_sub r10
  refine ⟨f10, ?_, _, v10, ?_⟩
  · rw [z1000]
    exact c _ (by linarith only [b10, b6, TAB, n320, e1, TA])
  have x1 : |val T + val W| ≤ 1002 / 1000 * val T := by
    have := abs_add_le (val T) (val W); linarith only [this, at0, aW, t0]
  have x2 := pm x1 eC
  have y2 := abs_add_le (val pl - (val m + val (W * (h + l)))) (val m - (val T * val l + val e))
  have y3 := abs_add_le (val (W * (h + l)) - val W * g) (val W * (g - (val h + val l)))
  have y5 := abs_add_le (val pl - (val m + val (W * (h + l))) + (val m - (val T * val l + val e)))
    (val (W * (h + l)) - val W * g + val W * (g - (val h + val l)))
  have y6 := abs_add_le (val pl - (val m + val (W * (h + l))) + (val m - (val T * val l + val e)) +
    (val (W * (h + l)) - val W * g + val W * (g - (val h + val l)))) ((val T + val W) * (val h + val l - (A + w * R)))
  rw [show val pl - (val m + val (W * (h + l))) + (val m - (val T * val l + val e)) +
    (val (W * (h + l)) - val W * g + val W * (g - (val h + val l))) + (val T + val W) * (val h + val l - (A + w * R)) =
    val p + val pl - (val T + val W) * (A + w * R) by linear_combination -ee] at y6
  have z2 : |val pl - (val m + val (W * (h + l)))| + |val m - (val T * val l + val e)| ≤
      1 / 2 ^ 53 * (1025 / 10000 * (val T * w) + 162 / 100000 * (val T * A)) + 1 / 2 ^ 1000 * 20 := by
    linarith only [r5, em, a3, bm, bw, w3, a1, q2, be, TA, Tw, e0, e2]
  have z3 : |val (W * (h + l)) - val W * g| + |val W * (g - (val h + val l))| ≤
      1 / 2 ^ 53 * (33 / 10000 * (val T * A) + 12 / 100000 * (val T * w)) + 1 / 2 ^ 1000 := by
    linarith only [ew, w3, w4, TA, Tw]
  rw [e3]
  linarith only [y2, y3, y5, y6, z2, z3, x2, e0, TA, Tw]

/-- The function in terms of the bracket at `Q = min(q, 2^75)`. -/
private theorem far_real {s q Q A w a : ℝ} (s0 : 1 < s) (s1 : s ≤ 2048) (q0 : 14 ≤ q) (hs : s ≤ 3751 / 10000 * q)
    (hQ : Q = q ∨ (Q = 2 ^ 75 ∧ 2 ^ 75 ≤ q)) (hw : w = 1 / Q) (hA : A = 1 / (s - 1) + w / 2) (ha : a = s / Q)
    (hR : |a * em a w bR 1| ≤ 34 / 1000) :
    |hz s q - q ^ (-(s - 1)) * (A + w * (a * em a w bR 1))| ≤ q ^ (-(s - 1)) * (1 / 2 ^ 62 * A) := by
  have qp : 0 < q := by linarith only [q0]
  have t0 : 0 < s - 1 := by linarith only [s0]
  have Yp := Real.rpow_pos_of_pos qp (-(s - 1))
  have e1 : q ^ (-s) = q ^ (-(s - 1)) * (1 / q) := by
    rw [show -s = -(s - 1) + -1 by ring, Real.rpow_add qp, Real.rpow_neg_one, one_div]
  have i1 : 1 / 2 ^ 11 ≤ 1 / (s - 1) := one_div_le_one_div_of_le t0 (by linarith only [s1])
  rcases hQ with rfl | ⟨hQ, hq⟩
  · have wp : 0 < w := by rw [hw]; exact one_div_pos.2 qp
    have w1 : w ≤ 1 / 14 := by rw [hw]; exact one_div_le_one_div_of_le (by norm_num) q0
    have ap : 0 < a := by rw [ha]; exact div_pos (by linarith only [s0]) qp
    have a1 : a ≤ 3752 / 10000 := by rw [ha, div_le_iff₀ qp]; linarith only [hs, qp]
    have h := hz_em13 s0 qp
    rw [pr_rise qp, ← hw, ← ha] at h
    have r := rem_farT ap wp a1 w1
    have e2 : Q ^ (-s) * (Q / (s - 1) + 1 / 2 + a * em a w bR 1) = Q ^ (-(s - 1)) * (A + w * (a * em a w bR 1)) := by
      rw [e1, hA, hw]; field_simp
    rw [e2] at h
    refine h.trans ?_
    rw [e1, ← hw]
    have r2 := mul_le_mul_of_nonneg_left r (mul_nonneg Yp.le wp.le)
    have r3 := mul_le_mul_of_nonneg_left (show w ≤ 2 * A by rw [hA]; linarith only [i1]) Yp.le
    linarith only [r2, r3]
  · have l := le_hz s0 qp
    have u := hz_le s0 qp
    have e3 : q ^ (1 - s) / (s - 1) = q ^ (-(s - 1)) * (1 / (s - 1)) := by
      rw [show 1 - s = -(s - 1) by ring]; ring
    rw [e3] at l u
    rw [e1] at u
    have w75 : w = 1 / 2 ^ 75 := by rw [hw, hQ]
    have iq : 1 / q ≤ 1 / 2 ^ 75 := one_div_le_one_div_of_le (by positivity) hq
    have m1 := mul_le_mul_of_nonneg_left iq Yp.le
    obtain ⟨R1, R2⟩ := abs_le.1 hR
    have m2 := mul_le_mul_of_nonneg_left R1 Yp.le
    have m3 := mul_le_mul_of_nonneg_left R2 Yp.le
    have m4 := mul_le_mul_of_nonneg_left i1 Yp.le
    rw [hA, w75] at *
    generalize a * em a (1 / 2 ^ 75) bR 1 = R at *
    generalize 1 / (s - 1) = T at *
    rw [abs_le]
    constructor <;> linarith only [l, u, m1, m2, m3, m4, Yp]

private theorem cap {q : Binary64} (fq : Fin64 q) : Fin64 (capF q) ∧
    (val (capF q) = val q ∨ (val (capF q) = 2 ^ 75 ∧ 2 ^ 75 ≤ val q)) ∧ val (capF q) ≤ 2 ^ 75 := by
  have k := of_decodes (w := wQ) (q := 2 ^ 75) (by decide +kernel)
  have k2 : val (d64 wQ) = 2 ^ 75 := by rw [show val (d64 wQ) = ((2 ^ 75 : ℚ) : ℝ) from k.2]; norm_num
  unfold capF
  by_cases h : q < d64 wQ
  · rw [ite_eq_left h]
    have := (lt_iff fq k.1).1 h
    exact ⟨fq, .inl rfl, by rw [k2] at this; exact this.le⟩
  · rw [ite_eq_right h]
    have := mt (lt_iff fq k.1).2 h
    rw [k2] at this
    exact ⟨k.1, .inr ⟨k2, not_lt.1 this⟩, k2.le⟩

/-- **`farF`**. -/
theorem far (b : Bool) {s q : Binary64} (fs : Fin64 s) (fq : Fin64 q) (s0 : 1 + 1 / 2 ^ 52 ≤ val s) (s1 : val s ≤ 2048)
    (q0 : 14 ≤ val q) (hs : val s ≤ 3751 / 10000 * val q) : Close64 (farF b s q) (hz (val s) (val q)) 0 := by
  have e52 : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  have s1' : 1 < val s := by linarith only [s0, e52]
  have qp : 0 < val q := by linarith only [q0]
  obtain ⟨fQ, hQ, Q1⟩ := cap fq
  obtain ⟨ft, et⟩ := sub_one fs s0 s1
  have Q0 : 14 ≤ val (capF q) := by
    rcases hQ with h | ⟨h, -⟩
    · rw [h]; exact q0
    · rw [h]; norm_num
  have hs' : val s ≤ 3751 / 10000 * val (capF q) := by
    rcases hQ with h | ⟨h, -⟩
    · rw [h]; exact hs
    · rw [h]; exact s1.trans (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / (val s - 1) + 1 / val (capF q) / 2 := ⟨_, rfl⟩
  obtain ⟨fh, fl, w0, wA, A0, A1, hR, eh, bl, eC⟩ := far_brk b fs s0 s1 fQ Q0 Q1 hs' (w := 1 / val (capF q)) rfl hA rfl
  have fr := far_real s1' s1 q0 hs hQ rfl hA rfl hR
  -- the power
  have a := of_decodes (w := wLo) (q := -1136) (by decide +kernel)
  have c := of_decodes (w := wBack) (q := 1 / 2 ^ 256) (by decide +kernel)
  have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have S : Scl 0x10000#64 (d64 wLo) 256 :=
    ⟨a.1, .inr ⟨rfl, rfl, by rw [show val (d64 wLo) = ((-1136 : ℚ) : ℝ) from a.2]; norm_num⟩⟩
  have t0 : 0 < val s - 1 := by linarith only [s1']
  have vy : val (-(s - d64 wOne)) = -(val s - 1) := by rw [val_neg ft, et]
  have ay : |val (-(s - d64 wOne))| = val s - 1 := by rw [vy, abs_neg, abs_of_pos t0]
  have lg := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ val q by linarith only [q0])
  have qlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [zpow_zero] at this; linarith only [this, q0]
  obtain ⟨T, -⟩ := pk_spec b S fq qlo z.1 qp
    (.inl ⟨by rw [show val (d64 0) = ((0 : ℚ) : ℝ) from z.2]; norm_num, rfl⟩) (neg_fin ft)
    (by rw [ay]; exact le_trans (by norm_num) (show 1 / 2 ^ 52 ≤ val s - 1 by linarith only [s0]))
    (by rw [ay]; linarith only [s1]) (fun h => by exfalso; linarith only [h, q0])
    (by rw [vy]; push_cast; have := mul_nonneg t0.le lg; linarith only [this])
  rw [vy] at T
  have Y1 := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ val q by linarith only [q0]) (by linarith only [t0] : -(val s - 1) ≤ 0)
  have kp : (0 : ℝ) < 2 ^ (256 : ℤ) := two_zpow_pos _
  have hY : (2 : ℝ) ^ (256 : ℤ) * val q ^ (-(val s - 1)) ≤ 2 ^ 256 := by
    have := mul_le_mul_of_nonneg_left Y1 kp.le; norm_num at this ⊢; linarith only [this]
  -- a power that is dropped has `s ≥ 2`
  have dr : (2 : ℝ) ^ (256 : ℤ) * val q ^ (-(val s - 1)) ≤ 2 ^ (-879 : ℤ) → A ≤ 2 := fun h => by
    have t1 : 1 ≤ val s - 1 := by
      by_contra g
      have q2 : val q ≤ 2 ^ (1024 : ℤ) := by
        have m := (le_abs_self _).trans (abs_val_le_max fq)
        have n := max_lt_two_1024
        have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_num
        rw [e]; exact m.trans n.le
      have m := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ val q by linarith only [q0]) (by linarith only [g] : (-1 : ℝ) ≤ -(val s - 1))
      rw [Real.rpow_neg_one] at m
      have i := inv_anti₀ qp q2
      have m2 := mul_le_mul_of_nonneg_left (i.trans m) kp.le
      have n : (2 : ℝ) ^ (-879 : ℤ) < 2 ^ (256 : ℤ) * (2 ^ (1024 : ℤ))⁻¹ := by norm_num
      exact absurd (n.trans_le (m2.trans h)) (lt_irrefl _)
    rw [hA]
    have a1 : 1 / (val s - 1) ≤ 1 := by rw [div_le_iff₀ t0]; linarith only [t1]
    have a2 : 1 / val (capF q) ≤ 1 / 14 := one_div_le_one_div_of_le (by norm_num) Q0
    linarith only [a1, a2]
  have fr' : |(2 : ℝ) ^ (256 : ℤ) * hz (val s) (val q) - 2 ^ (256 : ℤ) * val q ^ (-(val s - 1)) *
      (A + 1 / val (capF q) * (val s / val (capF q) * em (val s / val (capF q)) (1 / val (capF q)) bR 1))| ≤
      2 ^ (256 : ℤ) * val q ^ (-(val s - 1)) * (1 / 2 ^ 62 * A) := by
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos kp, mul_assoc]
    exact mul_le_mul_of_nonneg_left fr kp.le
  rw [farF_eq]
  dsimp only
  generalize pkF b 0x10000#64 (d64 wLo) (-(s - d64 wOne)) (d64 0) q = P at *
  generalize farB b s (capF q) = H at *
  obtain ⟨f, g, x, vx, hx⟩ := prod_core b T hY fh fl w0 wA A0 A1 eh bl eC
  have σp := mul_pos kp (hz_pos s1' qp)
  have back := Mathri.Special.F64.back_abs (σ := 2 ^ (256 : ℤ) * hz (val s) (val q)) (k := -256) f g c.1
    (by rw [show val (d64 wBack) = ((1 / 2 ^ 256 : ℚ) : ℝ) from c.2]; norm_num) vx (by norm_num) σp
  rw [mul_comm ((2 : ℝ) ^ (256 : ℤ)), mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at back
  refine back ?_
  rw [mul_comm (hz (val s) (val q))]
  clear back vx f g eh bl eC fh fl fr vy ay a c z S
  generalize 1 / val (capF q) = w at *
  generalize val s / val (capF q) * em (val s / val (capF q)) w bR 1 = R at *
  generalize (2 : ℝ) ^ (256 : ℤ) * hz (val s) (val q) = σ at *
  generalize (2 : ℝ) ^ (256 : ℤ) * val q ^ (-(val s - 1)) = Y at *
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have Yp := T.Y0
  have T0 := T.T0
  have hC : |A + w * R| ≤ A + 34 / 1000 * w := by
    have h1 := pm (abs_of_pos w0).le hR
    have h2 := abs_add_le A (w * R)
    rw [abs_of_pos Ap] at h2; linarith only [h1, h2]
  have hC1 : A - 34 / 1000 * w ≤ A + w * R := by
    have h1 := (abs_le.1 (pm (abs_of_pos w0).le hR)).1
    linarith only [h1]
  have tY := T.le
  have YA := mul_pos Yp Ap
  have TA : val P.1 * A ≤ 1002 / 1000 * (Y * A) := by
    have := mul_le_mul_of_nonneg_right tY Ap.le; linarith only [this]
  have Tw : val P.1 * w ≤ 317 / 1000 * (val P.1 * A) := by
    have := mul_le_mul_of_nonneg_left wA T0; linarith only [this]
  have Yw : Y * w ≤ 317 / 1000 * (Y * A) := by
    have := mul_le_mul_of_nonneg_left wA Yp.le; linarith only [this]
  have TA0 := mul_nonneg T0 Ap.le
  have σA : Y * A * (989 / 1000) ≤ σ := by
    have h1 := (abs_le.1 fr').1
    have h2 := mul_le_mul_of_nonneg_left hC1 Yp.le
    linarith only [h1, h2, Yw, YA]
  have κ : |Y * (A + w * R) - (val P.1 + val P.2.1) * (A + w * R)| ≤
      (1 / 2 ^ 55 - 1 / 2 ^ 62) * (val P.1 * (A + 34 / 1000 * w)) + (2 : ℝ) ^ (-870 : ℤ) := by
    rw [← sub_mul, abs_mul]
    have C0 : 0 ≤ A + 34 / 1000 * w := by linarith only [Ap, w0]
    rcases T.cs with ⟨c, d⟩ | ⟨-, d⟩
    · have ww := T.aW
      rw [c, mul_zero] at ww
      rw [c, abs_eq_zero.1 (le_antisymm ww (abs_nonneg _)), add_zero, sub_zero, abs_of_pos Yp, zero_mul, mul_zero, zero_add]
      have A2 := dr d
      have m := mul_le_mul d (hC.trans (show _ ≤ (4 : ℝ) by linarith only [A2, wA, Ap])) (abs_nonneg _) (two_zpow_pos _).le
      refine m.trans (by norm_num)
    · have m := mul_le_mul d hC (abs_nonneg _) ((abs_nonneg _).trans d)
      have := two_zpow_pos (-870 : ℤ)
      linarith only [m, this]
  have y1 := abs_sub (x - (val P.1 + val P.2.1) * (A + w * R)) (Y * (A + w * R) - (val P.1 + val P.2.1) * (A + w * R))
  have y2 := abs_sub (x - (val P.1 + val P.2.1) * (A + w * R) - (Y * (A + w * R) - (val P.1 + val P.2.1) * (A + w * R)))
    (σ - Y * (A + w * R))
  rw [show x - (val P.1 + val P.2.1) * (A + w * R) - (Y * (A + w * R) - (val P.1 + val P.2.1) * (A + w * R)) -
    (σ - Y * (A + w * R)) = x - σ by ring] at y2
  have n1 : (1 : ℝ) / 2 ^ 990 + 2 ^ (-870 : ℤ) ≤ 2 ^ (-1081 - -256 : ℤ) := by norm_num
  linarith only [y1, y2, n1, hx, κ, fr', σA, TA, Tw, TA0, YA]

end Mathri.Special.Zeta.F64
