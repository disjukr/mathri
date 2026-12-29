/-
The factor of the power in the program without direct terms (`Mathri.Special.Zeta.F64.Far`), a pair for
`1/(s-1) + v/2 + v·a(B₂/2! + …)` (`far_brk`).
-/
module

public import Mathri.Special.Zeta.F64.Terms
public import Mathri.Special.Zeta.Bounds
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

/-- The bracket of `farF`. -/
def farB (b : Bool) (s Q : Binary64) : Binary64 × Binary64 :=
  let v := d64 wOne / Q
  let s1 := s - d64 wOne
  let iv := d64 wOne / s1
  let hv := d64 wHalf * v
  let h := iv + hv
  (h, (hv - (h - iv)) + (v * ma b (d64 wNHalf) (pdTP (!b) v Q (d64 wOne)) (corrF b (s * v) v) -
    pdTP (!b) iv s1 (d64 wOne) * iv))

theorem farF_eq (b : Bool) (s q : Binary64) : farF b s q =
    let P := pkF b 0x10000#64 (d64 wLo) (-(s - d64 wOne)) (d64 0) q
    let H := farB b s (capF q)
    let p := P.1 * H.1
    (p + (ma b P.1 H.2 (pdTP (!b) P.1 H.1 p) + P.2.1 * (H.1 + H.2))) * d64 wBack := rfl

theorem tiny0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 := by
  rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- A reciprocal and its residual. -/
private theorem recip (nf : Bool) {x : Binary64} (fx : Fin64 x) (x0 : 1 / 2 ^ 52 ≤ val x) (x1 : val x ≤ 2 ^ 76) :
    Fin64 (d64 wOne / x) ∧ |val (d64 wOne / x) - 1 / val x| ≤ 101 / 100 / 2 ^ 53 * (1 / val x) ∧
      Fin64 (pdTP nf (d64 wOne / x) x (d64 wOne)) ∧ |val (pdTP nf (d64 wOne / x) x (d64 wOne))| ≤ 102 / 100 / 2 ^ 53 ∧
      |val (pdTP nf (d64 wOne / x) x (d64 wOne)) - (val (d64 wOne / x) * val x - 1)| ≤ 102 / 100 / 2 ^ 106 := by
  obtain ⟨f1, e1⟩ := v1
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have i0 : 0 < 1 / val x := one_div_pos.2 xp
  have i1 : 1 / 2 ^ 76 ≤ 1 / val x := one_div_le_one_div_of_le xp x1
  have i2 : 1 / val x ≤ 2 ^ 52 := by rw [div_le_iff₀ xp]; linarith only [x0]
  obtain ⟨f, e⟩ := op_div f1 fx xp.ne' (by rw [e1, abs_of_pos i0]; exact le_trans (by norm_num) i1)
    (by rw [e1, abs_of_pos i0]; exact i2.trans (by norm_num))
  rw [e1, abs_of_pos i0] at e
  refine ⟨f, e, ?_⟩
  generalize d64 wOne / x = v at *
  obtain ⟨g1, g2⟩ := abs_le.1 e
  have vp : 0 < val v := by linarith only [g1, i0]
  have d : |val v * val x - 1| ≤ 101 / 100 / 2 ^ 53 := by
    rw [show val v * val x - 1 = (val v - 1 / val x) * val x by field_simp, abs_mul, abs_of_pos xp]
    refine (mul_le_mul_of_nonneg_right e xp.le).trans (le_of_eq ?_)
    field_simp
  have d' := (abs_le.1 d).1
  obtain ⟨fr, er⟩ := resid nf f fx f1 (by rw [abs_of_pos vp]; linarith only [g1, i1, i0]) (by rw [abs_of_pos vp]; linarith only [g2, i2, i0])
    (by rw [abs_of_pos xp]; exact le_trans (by norm_num) x0) (by rw [abs_of_pos xp]; exact x1.trans (by norm_num))
    (by rw [e1, abs_of_pos (mul_pos vp xp)]; linarith only [d, d'])
  rw [e1] at er
  have er' : |val (pdTP nf v x (d64 wOne)) - (val v * val x - 1)| ≤ 102 / 100 / 2 ^ 106 := by linarith only [er, d, tiny0]
  have := abs_le_of_sub er'
  exact ⟨fr, by linarith only [this, d], er'⟩

/-- A reciprocal corrected by its residual. -/
private theorem recip_id {i x r : ℝ} (x0 : 0 < x) (h : |i - 1 / x| ≤ 101 / 100 / 2 ^ 53 * (1 / x))
    (hr : |r - (i * x - 1)| ≤ 102 / 100 / 2 ^ 106) : |i - r * i - 1 / x| ≤ 21 / 10 / 2 ^ 106 * (1 / x) ∧
      |1 / x - (i - r * (1 / x))| ≤ 103 / 100 / 2 ^ 106 * (1 / x) := by
  have i0 : 0 < 1 / x := one_div_pos.2 x0
  have d : |i * x - 1| ≤ 101 / 100 / 2 ^ 53 := by
    rw [show i * x - 1 = (i - 1 / x) * x by field_simp, abs_mul, abs_of_pos x0]
    refine (mul_le_mul_of_nonneg_right h x0.le).trans (le_of_eq ?_)
    field_simp
  have ib : |i| ≤ (1 + 1 / 2 ^ 50) * (1 / x) := by
    have := abs_le_of_sub h; rw [abs_of_pos i0] at this; linarith only [this, i0]
  constructor
  · rw [show i - r * i - 1 / x = -((r - (i * x - 1)) * i) - (i * x - 1) * (i - 1 / x) by field_simp; ring]
    have a1 := pm hr ib
    have a2 := pm d h
    have a3 := abs_sub (-((r - (i * x - 1)) * i)) ((i * x - 1) * (i - 1 / x))
    rw [abs_neg] at a3
    linarith only [a1, a2, a3, i0]
  · rw [show 1 / x - (i - r * (1 / x)) = (r - (i * x - 1)) * (1 / x) by field_simp; ring]
    have a1 := pm hr (abs_of_pos i0).le
    linarith only [a1, i0]

theorem vNH : Fin64 (d64 wNHalf) ∧ val (d64 wNHalf) = -(1 / 2) := by
  have := of_decodes (w := wNHalf) (q := -(1 / 2)) (by decide +kernel)
  exact ⟨this.1, by rw [show val (d64 wNHalf) = ((-(1 / 2) : ℚ) : ℝ) from this.2]; norm_num⟩

theorem sub_one {s : Binary64} (fs : Fin64 s) (s0 : 1 + 1 / 2 ^ 52 ≤ val s) (s1 : val s ≤ 2048) :
    Fin64 (s - d64 wOne) ∧ val (s - d64 wOne) = val s - 1 := by
  have e : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  obtain ⟨f, v, -⟩ := op_sub fs v1.1 (by
    rw [v1.2, abs_of_pos (by linarith only [s0, e])]; exact le_trans (by linarith only [s1]) (show (2048 : ℝ) ≤ 2 ^ 1000 by norm_num))
  rw [v1.2, roundAt_of_onGrid (sub_one_grid (onGrid_val fs) (by linarith only [s0, e]) (by linarith only [s1])).1] at v
  exact ⟨f, v⟩

/-- **The bracket.** With `w = 1/Q` and `A = 1/(s-1) + w/2`. -/
theorem far_brk (b : Bool) {s Q : Binary64} (fs : Fin64 s) (s0 : 1 + 1 / 2 ^ 52 ≤ val s) (s1 : val s ≤ 2048)
    (fQ : Fin64 Q) (Q0 : 14 ≤ val Q) (Q1 : val Q ≤ 2 ^ 75) (hs : val s ≤ 3751 / 10000 * val Q) {A w a : ℝ}
    (hw : w = 1 / val Q) (hA : A = 1 / (val s - 1) + w / 2) (ha : a = val s / val Q) :
    Fin64 (farB b s Q).1 ∧ Fin64 (farB b s Q).2 ∧ 0 < w ∧ w ≤ 317 / 1000 * A ∧ 1 / 2 ^ 11 ≤ A ∧ A ≤ 2 ^ 53 ∧
      |a * em a w bR 1| ≤ 34 / 1000 ∧
      |val (farB b s Q).1 - A| ≤ 3 / 2 ^ 53 * A ∧ |val (farB b s Q).2| ≤ 34 / 1000 * w + 4 / 2 ^ 53 * A ∧
      |val (farB b s Q).1 + val (farB b s Q).2 - (A + w * (a * em a w bR 1))| ≤ 47 / 100 / 2 ^ 53 * w + 1 / 2 ^ 100 * A := by
  have e52 : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  have Qp : 0 < val Q := by linarith only [Q0]
  obtain ⟨t, ht⟩ : ∃ t, t = val s - 1 := ⟨_, rfl⟩
  obtain ⟨f1, e1⟩ := sub_one fs s0 s1
  rw [← ht] at hA e1
  have t0 : 1 / 2 ^ 52 ≤ t := by linarith only [ht, s0]
  have tp : 0 < t := by linarith only [t0, e52]
  have i0 : 0 < 1 / t := one_div_pos.2 tp
  have i1 : 1 / 2 ^ 11 ≤ 1 / t := one_div_le_one_div_of_le tp (by linarith only [ht, s1])
  have i2 : 1 / t ≤ 2 ^ 52 := by rw [div_le_iff₀ tp]; linarith only [t0]
  have w0 : 0 < w := by rw [hw]; exact one_div_pos.2 Qp
  have w1 : w ≤ 1 / 14 := by rw [hw]; exact one_div_le_one_div_of_le (by norm_num) Q0
  have w2 : 1 / 2 ^ 75 ≤ w := by rw [hw]; exact one_div_le_one_div_of_le Qp Q1
  have wt : w ≤ 3751 / 10000 * (1 / t) := by
    rw [hw, ← mul_div_assoc, mul_one, div_le_div_iff₀ Qp tp]; linarith only [hs, ht]
  -- the corrections
  obtain ⟨hv, ha', ea⟩ := av fs (by linarith only [s0, e52]) s1 fQ (x := val Q) (by linarith only [Q0]) (by linarith only [Q1])
    (by rw [sub_self, abs_zero]; positivity)
  rw [← ha] at ha' ea
  rw [← hw] at hv
  have ap := ha'.pos
  have a1 : a ≤ 3751 / 10000 := by rw [ha, div_le_iff₀ Qp]; exact hs
  have a2 : 1 / 2 ^ 75 ≤ a := by
    refine w2.trans ?_
    rw [hw, ha, div_le_div_iff₀ Qp Qp]; exact mul_le_mul_of_nonneg_right (by linarith only [s0, e52]) Qp.le
  have n90 : (1 : ℝ) / 2 ^ 90 ≤ 1 / 2 ^ 75 := by norm_num
  have c1 := corr_app b ha' hv (by linarith only [a1]) (by linarith only [w1]) (n90.trans w2) (n90.trans a2)
  have c2 := corr_sharp b ha' hv (by linarith only [a1]) (by linarith only [w1]) (n90.trans w2) (n90.trans a2) ea (by norm_num)
  have c3 := corr_restT ap w0 (by linarith only [a1]) w1
  have cR := c1.abs
  have fc := c1.fin
  rw [mul_sub] at c2
  generalize a * em a w bM 1 = Kc at *
  generalize a * em a w bR 1 = R at *
  have c4 : |val (corrF b (s * (d64 wOne / Q)) (d64 wOne / Q)) - R| ≤ 281 / 1000 / 2 ^ 53 := by
    linarith only [c2, c3, a1, ap]
  have cR' : |R| ≤ 3327 / 100000 := by linarith only [cR, c3, a1]
  clear c1 c2 c3 cR hv ha' ea a2
  -- the reciprocals
  obtain ⟨fv, ev, fr, r1, r2⟩ := recip (!b) fQ (le_trans (by norm_num) Q0) (by linarith only [Q1])
  obtain ⟨-, id1⟩ := recip_id Qp ev r2
  obtain ⟨fi, ei, fr', r1', r2'⟩ := recip (!b) f1 (by rw [e1]; exact t0) (by rw [e1]; linarith only [ht, s1])
  rw [e1] at ei r2'
  obtain ⟨id2, -⟩ := recip_id tp ei r2'
  rw [← hw] at ev id1
  unfold farB
  dsimp only
  generalize corrF b (s * (d64 wOne / Q)) (d64 wOne / Q) = c at *
  generalize pdTP (!b) (d64 wOne / Q) Q (d64 wOne) = d at *
  generalize pdTP (!b) (d64 wOne / (s - d64 wOne)) (s - d64 wOne) (d64 wOne) = d' at *
  generalize d64 wOne / Q = v at *
  generalize d64 wOne / (s - d64 wOne) = iv at *
  clear r2 r2'
  obtain ⟨g1, g2⟩ := abs_le.1 ev
  obtain ⟨g1', g2'⟩ := abs_le.1 ei
  have vp : 0 < val v := by linarith only [g1, w0]
  have ip : 0 < val iv := by linarith only [g1', i0]
  -- `hv = v/2`
  have gv : OnGrid (val (d64 wHalf) * val v) := by
    rw [vH.2, show 1 / 2 * val v = val v / 2 by ring]
    refine onGrid_half (onGrid_val fv) ?_
    rw [abs_of_pos vp]
    exact le_trans (by norm_num) (show 1 / 2 ^ 76 ≤ val v by linarith only [g1, w2])
  have fhv : Fin64 (d64 wHalf * v) := mul_fin vH.1 fv (by
    rw [vH.2, abs_of_pos (by positivity)]; exact le_trans (show _ ≤ (1 : ℝ) by linarith only [g2, w1]) (by norm_num))
  have vhv : val (d64 wHalf * v) = val v / 2 := by rw [mul_exact fhv gv, vH.2]; ring
  generalize d64 wHalf * v = hv at *
  -- the sum
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / t) := tiny0.trans (by linarith only [i1, (by norm_num : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 11))])
  have tiny' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * w := tiny0.trans (by linarith only [w2, (by norm_num : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 75))])
  have small : ∀ x : ℝ, |x| ≤ 2 ^ 60 → |x| ≤ 2 ^ 1000 := fun x h => h.trans (by norm_num)
  have h52 : ((2 : ℝ) ^ 52 * 2 ≤ 2 ^ 60) ∧ ((2 : ℝ) ^ 60 ≤ 2 ^ (1000 : ℤ)) := by constructor <;> norm_num
  have p0 : 0 < val iv + val v / 2 := by linarith only [vp, ip]
  obtain ⟨fh, vh, eh⟩ := op_add fi fhv (small _ (by rw [vhv, abs_of_pos p0]; linarith only [g2', g2, i2, w1, h52.1]))
  rw [vhv, abs_of_pos p0] at eh
  obtain ⟨fl0, vl0⟩ := f2s fi fhv fh vh (by rw [vhv]; linarith only [vp]) (.inl (by rw [vhv]; linarith only [g1', g2, wt, i0]))
    (by linarith only [g2', i2, h52.1, h52.2]) (by rw [vhv]; linarith only [g2, w1, h52.2, h52.1])
  rw [vhv] at vl0
  have A0 : 1 / t ≤ A := by rw [hA]; linarith only [w0]
  have A' : A ≤ 12 / 10 * (1 / t) := by rw [hA]; linarith only [wt, w0]
  have eA : |val iv + val v / 2 - A| ≤ 101 / 100 / 2 ^ 53 * A := by
    rw [hA, abs_le]; constructor <;> linarith only [g1, g2, g1', g2']
  have eA' := abs_le_of_sub eA
  rw [abs_of_pos p0, abs_of_pos (a := A) (by linarith only [A0, i0])] at eA'
  have eh2 : |val (iv + hv) - A| ≤ 3 / 2 ^ 53 * A := by
    have := abs_sub_le (val (iv + hv)) (val iv + val v / 2) A
    linarith only [this, eh, eA, eA', tiny, A0, i0]
  have l0 : |val (hv - (iv + hv - iv))| ≤ 102 / 100 / 2 ^ 53 * A := by
    rw [vl0, abs_sub_comm]; linarith only [eh, eA', tiny, A0, i0]
  generalize iv + hv = h at *
  generalize hv - (h - iv) = l at *
  -- the product with `v`
  have hr2 : |val (d64 wNHalf) * val d| ≤ 51 / 100 / 2 ^ 53 := by
    rw [vNH.2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [r1]
  have bc := abs_le_of_sub c4
  obtain ⟨fm, em⟩ := ma_rn b vNH.1 fr fc (M := 1) (by linarith only [hr2]) (by linarith only [bc, cR']) (by norm_num)
  have m1 := abs_add_le (val (d64 wNHalf) * val d) (val c)
  have m2 : |val (F64.ma b (d64 wNHalf) d c) - (-(1 / 2) * val d + R)| ≤ 315 / 1000 / 2 ^ 53 := by
    have e := abs_add_le (val (F64.ma b (d64 wNHalf) d c) - (val (d64 wNHalf) * val d + val c)) (val c - R)
    rw [show val (F64.ma b (d64 wNHalf) d c) - (val (d64 wNHalf) * val d + val c) + (val c - R) =
      val (F64.ma b (d64 wNHalf) d c) - (-(1 / 2) * val d + R) by rw [vNH.2]; ring] at e
    have n : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [e, em, c4, m1, hr2, bc, cR', n]
  have bm : |val (F64.ma b (d64 wNHalf) d c)| ≤ 3328 / 100000 := by
    have a := abs_le_of_sub m2
    have e := abs_add_le (-(1 / 2) * val d) R
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at e
    linarith only [a, e, r1, cR']
  generalize F64.ma b (d64 wNHalf) d c = m at *
  have bv : |val v| ≤ (1 + 1 / 2 ^ 50) * w := by rw [abs_of_pos vp]; linarith only [g2, w0]
  have q1 := pm bv bm
  obtain ⟨fq, -, eq⟩ := op_mul fv fm (small _ (by linarith only [q1, w1, h52.1]))
  have bq := abs_le_of_sub eq
  -- `v m = w(R - d/2)`
  have q2 : |val v * val m - w * (-(1 / 2) * val d + R)| ≤ 350 / 1000 / 2 ^ 53 * w := by
    rw [show val v * val m - w * (-(1 / 2) * val d + R) = (val v - w) * val m + w * (val m - (-(1 / 2) * val d + R)) by ring]
    have a1 := pm ev bm
    have a2 := pm (abs_of_pos w0).le m2
    have a3 := abs_add_le ((val v - w) * val m) (w * (val m - (-(1 / 2) * val d + R)))
    linarith only [a1, a2, a3, w0]
  -- `d' iv`
  have bi : |val iv| ≤ (1 + 1 / 2 ^ 50) * (1 / t) := by rw [abs_of_pos ip]; linarith only [g2', i0]
  have q3 := pm r1' bi
  obtain ⟨fz, -, ez⟩ := op_mul fr' fi (small _ (by linarith only [q3, i2, h52.1, i0]))
  have bz := abs_le_of_sub ez
  have s1 := abs_sub (val (v * m)) (val (d' * iv))
  obtain ⟨fs1, -, es1⟩ := op_sub fq fz (small _ (by linarith only [s1, bz, bq, q1, q3, w1, i2, h52.1, i0, tiny, tiny', w0]))
  have bs1 := abs_le_of_sub es1
  have s2 := abs_add_le (val l) (val (v * m - d' * iv))
  have b2 : |val l + val (v * m - d' * iv)| ≤ 333 / 10000 * w + 31 / 10 / 2 ^ 53 * A := by
    linarith only [s2, l0, bs1, s1, bz, bq, q1, q3, tiny, tiny', w0, i0, A0]
  have A2 : A ≤ 2 ^ 53 := by linarith only [A', i2, i0]
  obtain ⟨fl1, -, el1⟩ := op_add fl0 fs1 (small _ (by linarith only [b2, w1, A2, h52.1]))
  have bl := abs_le_of_sub el1
  refine ⟨fh, fl1, w0, ?_, i1.trans A0, A2, by linarith only [cR'], eh2, ?_, ?_⟩
  · rw [hA]; linarith only [wt, i0, w0]
  · linarith only [bl, b2, tiny, w0, A0, i0]
  · have a1 := abs_add_le (val (l + (v * m - d' * iv)) - (val l + val (v * m - d' * iv)))
      (val (v * m - d' * iv) - (val (v * m) - val (d' * iv)))
    have a2 := abs_sub (val (v * m) - val v * val m) (val (d' * iv) - val d' * val iv)
    have a3 := abs_add_le (val iv - val d' * val iv - 1 / t) (val v * val m - w * (-(1 / 2) * val d + R))
    have a4 := abs_add_le (val (l + (v * m - d' * iv)) - (val l + val (v * m - d' * iv)) +
      (val (v * m - d' * iv) - (val (v * m) - val (d' * iv))))
      (val (v * m) - val v * val m - (val (d' * iv) - val d' * val iv))
    have a5 := abs_sub (val iv - val d' * val iv - 1 / t + (val v * val m - w * (-(1 / 2) * val d + R)))
      (1 / 2 * (w - (val v - val d * w)))
    have a6 := abs_add_le (val (l + (v * m - d' * iv)) - (val l + val (v * m - d' * iv)) +
      (val (v * m - d' * iv) - (val (v * m) - val (d' * iv))) + (val (v * m) - val v * val m - (val (d' * iv) - val d' * val iv)))
      (val iv - val d' * val iv - 1 / t + (val v * val m - w * (-(1 / 2) * val d + R)) - 1 / 2 * (w - (val v - val d * w)))
    rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a5
    rw [show val h + val (l + (v * m - d' * iv)) - (A + w * R) =
      val (l + (v * m - d' * iv)) - (val l + val (v * m - d' * iv)) +
      (val (v * m - d' * iv) - (val (v * m) - val (d' * iv))) + (val (v * m) - val v * val m - (val (d' * iv) - val d' * val iv)) +
      (val iv - val d' * val iv - 1 / t + (val v * val m - w * (-(1 / 2) * val d + R)) - 1 / 2 * (w - (val v - val d * w))) by
        rw [vl0, hA]; ring]
    linarith only [a1, a2, a3, a4, a5, a6, el1, es1, eq, ez, q2, id1, id2, b2, s1, bz, bq, q1, q3, tiny, tiny', w0, i0, A0]

end Mathri.Special.Zeta.F64
