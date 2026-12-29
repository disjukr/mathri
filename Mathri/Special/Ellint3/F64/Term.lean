/-
A term `R(e)/d` of the halvings in pairs (`Mathri.Special.Ellint3.F64.Halv`), `R(e) = ∫₀¹ du/(1 + e u²)`, from a pair of `1/d`:

- `tTay` (`tTay_ok`): `1 - e/3 + e² Q(e)`, the first two terms in pairs, for `|e| ≤ 0.1722`;
- `tSer` (`tSer_ok`): `1 + e P(e)`, `e` a double, for `|e| ≤ 1/100`.
-/
module

public import Mathri.Special.Ellint3.F64.Halv
public import Mathri.Special.Ellint3.F64.KT
public import Mathri.Special.Ellint3.F64.Poly
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real

set_option exponentiation.threshold 2000

/-- `-1/3`. -/
def pTh : Pair := (d64 0xbfd5555555555555, d64 0xbc75555555555555)

/-- `e = K/d²` in pairs. -/
def tE (b : Bool) (K id : Pair) : Pair := pMul b (rMul b K id) id

/-- `R(e)/d` by the series, its first two terms in pairs. -/
def tTay (b : Bool) (id ep : Pair) : Pair :=
  let v := rMul b ep pTh
  rMul b id (pAd2 pOne (v.1, pFm b (ep.1 * ep.1) (qpF b ep.1) v.2))

/-- `R(e)/d` by the series with a small `e`. -/
def tSer (b : Bool) (K id : Pair) : Pair :=
  let e := K.1 * (id.1 * id.1)
  pF2 id.1 (pFm b (id.1 * e) (psF b e) id.2)

theorem pTh_wp : Wp 1 (9 / 8) 60 pTh (-1 / 3) := by
  have h1 := of_decodes (w := 0xbfd5555555555555) (q := -6004799503160661 / 2 ^ 54) (by decide +kernel)
  have h2 := of_decodes (w := 0xbc75555555555555) (q := -6004799503160661 / 2 ^ 108) (by decide +kernel)
  have a : |(-1 / 3 : ℝ)| = 1 / 3 := by rw [abs_of_neg (by norm_num)]; norm_num
  refine ⟨h1.1, h2.1, .inr (by rw [a]; norm_num), by rw [a]; norm_num, ?_, ?_⟩
  · change |val (d64 0xbc75555555555555)| ≤ _
    rw [h2.2, a]; push_cast; rw [abs_of_neg (by norm_num)]; norm_num
  · change |val (d64 0xbfd5555555555555) + val (d64 0xbc75555555555555) - -1 / 3| ≤ _
    rw [h1.2, h2.2, a]; push_cast; rw [abs_of_pos (by norm_num)]; norm_num

/-- `x·y + z`, with the two roundings as they are. -/
theorem fm_tight (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ 2 ^ 500) (h2 : |val z| ≤ 2 ^ 500) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤
      (1 + 1 / 2 ^ 50) / 2 ^ 53 * (|val x * val y| + |val x * val y + val z|) + 3 / 2 ^ 1000 := by
  have hs := (abs_add_le (val x * val y) (val z)).trans (add_le_add h1 h2)
  have B : (2 : ℝ) ^ 500 * 8 ≤ 2 ^ 1000 := by norm_num
  have P : (0 : ℝ) < 2 ^ 500 := by positivity
  have p1 := abs_nonneg (val x * val y)
  have p2 := abs_nonneg (val x * val y + val z)
  cases b
  · change Fin64 (x * y + z) ∧ |val (x * y + z) - _| ≤ _
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (h1.trans (by linarith only [B, P]))
    have a1 := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
    rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at a1
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (a1.trans (by linarith only [e1, hs, h1, B, P, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1), (by norm_num : (1 : ℝ) ≤ 2 ^ 500)]))
    refine ⟨f2, ?_⟩
    have := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at this
    linarith only [this, e1, e2, a1, p1, p2, (by norm_num : (0 : ℝ) < 1 / 2 ^ 1000)]
  · change Fin64 (ExecFloat.Binary.fma x y z) ∧ |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    obtain ⟨f, e1⟩ := op_fma fx fy fz (hs.trans (by linarith only [B, P]))
    exact ⟨f, by linarith only [e1, p1, p2, (by norm_num : (0 : ℝ) < 1 / 2 ^ 1000)]⟩

/-- `1 + v` in pairs. -/
private theorem one_add {v w : Binary64} (fv : Fin64 v) (fw : Fin64 w) {δ Y : ℝ} (h1 : |val v| ≤ 1 / 8) (h2 : |val w| ≤ 1 / 100)
    (h : |1 + (val v + val w) - Y| ≤ δ) (hδ : δ ≤ 1 / 2 ^ 50) (Y0 : 9 / 10 ≤ Y) (Y1 : Y ≤ 11 / 10) :
    Wp ((δ * 2 ^ 100 + 2 ^ 47 * |val w| + 2 ^ 10) * (1 / Y)) (9 / 8) 1 (pAd2 pOne (v, w)) Y := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  obtain ⟨fz, vz⟩ := zero_ok
  have b : (1 : ℝ) ≤ 2 ^ 900 := by norm_num
  obtain ⟨f1, f2, v1, e⟩ := t2s_spec fo fv (by rw [vo, abs_one]; exact b) (h1.trans (by linarith only [b]))
  rw [vo] at v1 e
  obtain ⟨f3, v3, -⟩ := op_add fz fw (by rw [vz, zero_add]; exact h2.trans (by norm_num))
  rw [vz, zero_add, roundAt_of_onGrid (onGrid_val fw)] at v3
  have hv := abs_le.1 h1
  have hw := abs_le.1 h2
  have r := rerr (1 + val v)
  rw [← v1, abs_sub_comm] at r
  have a1 : |1 + val v| ≤ 9 / 8 := by rw [abs_le]; constructor <;> linarith only [hv.1, hv.2]
  have t2 : |val (t2s (d64 0x3ff0000000000000) v).2| ≤ 9 / 8 / 2 ^ 53 + 1 / 2 ^ 1000 := by
    rw [show val (t2s (d64 0x3ff0000000000000) v).2 = 1 + val v - val (t2s (d64 0x3ff0000000000000) v).1 by linarith only [e]]
    linarith only [r, a1]
  have s := abs_add_le (val (t2s (d64 0x3ff0000000000000) v).2) (val (d64 0 + w))
  rw [v3] at s
  obtain ⟨f4, -, e4⟩ := op_add f2 f3 (by rw [v3]; exact s.trans (by linarith only [t2, h2, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000), (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4)]))
  rw [v3] at e4
  have n0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have lo : |val ((t2s (d64 0x3ff0000000000000) v).2 + (d64 0 + w))| ≤ 1 / 50 := by
    have := abs_add_le (val ((t2s (d64 0x3ff0000000000000) v).2 + (d64 0 + w)) - (val (t2s (d64 0x3ff0000000000000) v).2 + val w)) (val (t2s (d64 0x3ff0000000000000) v).2 + val w)
    rw [sub_add_cancel] at this
    linarith only [this, e4, s, t2, h2, n0]
  have hh : 17 / 20 ≤ val (t2s (d64 0x3ff0000000000000) v).1 := by
    have := abs_le.1 t2
    linarith only [this.1, this.2, e, hv.1, n0]
  have hh2 : val (t2s (d64 0x3ff0000000000000) v).1 ≤ 5 / 4 := by
    have := abs_le.1 t2
    linarith only [this.1, this.2, e, hv.2, n0]
  have ah : |val (t2s (d64 0x3ff0000000000000) v).1| = val (t2s (d64 0x3ff0000000000000) v).1 := abs_of_pos (by linarith only [hh])
  obtain ⟨g1, g2, g3, g4⟩ := wp_f2s f1 f4 (by rw [ah]; linarith only [hh2, b]) (by rw [ah]; linarith only [lo, hh])
  have aY : |Y| = Y := abs_of_pos (by linarith only [Y0])
  set w' := val ((t2s (d64 0x3ff0000000000000) v).2 + (d64 0 + w)) with hw'
  have er : |val (t2s (d64 0x3ff0000000000000) v).1 + w' - Y| ≤ δ + 1 / 2 ^ 53 * |val w| + 2 / 2 ^ 106 := by
    have := abs_add_le (w' - (val (t2s (d64 0x3ff0000000000000) v).2 + val w)) (1 + (val v + val w) - Y)
    rw [show w' - (val (t2s (d64 0x3ff0000000000000) v).2 + val w) + (1 + (val v + val w) - Y) =
      val (t2s (d64 0x3ff0000000000000) v).1 + w' - Y by linarith only [e]] at this
    linarith only [this, e4, s, t2, h, n0]
  rw [show pAd2 pOne (v, w) = pF2 (t2s (d64 0x3ff0000000000000) v).1 ((t2s (d64 0x3ff0000000000000) v).2 + (d64 0 + w)) from rfl]
  refine ⟨g1, g2, .inr (by rw [aY]; linarith only [Y0]), by rw [aY]; linarith only [Y1], ?_, ?_⟩
  · rw [aY]
    have := abs_add_le (val (t2s (d64 0x3ff0000000000000) v).1 + w' - Y) Y
    rw [sub_add_cancel, aY] at this
    linarith only [g4, this, er, hδ, h2, n0, Y0]
  · rw [g3, aY]
    refine er.trans (le_of_le_of_eq ?_ (show (δ * 2 ^ 100 + 2 ^ 47 * |val w| + 2 ^ 10) / 2 ^ 100 = _ by field_simp))
    rw [add_div, add_div, mul_div_cancel_right₀ _ (by positivity)]
    linarith only

/-- `R(e)` near 1. -/
theorem rcI_two {e : ℝ} (he : |e| ≤ 1722 / 10000) : |rcI e - 1 + e / 3| ≤ 1 / 4 * e ^ 2 := by
  have t := rcI_taylor (lt_of_le_of_lt he (by norm_num)) 2
  have w : rcT 2 e = 1 - e / 3 := by unfold rcT; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [w, show rcI e - (1 - e / 3) = rcI e - 1 + e / 3 by ring, sq_abs] at t
  refine t.trans ?_
  rw [div_div, div_le_iff₀ (mul_pos (by linarith only [he]) (by norm_num))]
  have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 / 4 * ((1 - |e|) * (2 * (2 : ℕ) + 1)) by push_cast; linarith only [he]) (sq_nonneg e)
  linarith only [this]

theorem rcI_size {e : ℝ} (he : |e| ≤ 1722 / 10000) : 935 / 1000 ≤ rcI e ∧ rcI e ≤ 1066 / 1000 := by
  have a := abs_le.1 (rcI_two he)
  have b := abs_le.1 he
  have c : e ^ 2 ≤ 2966 / 100000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg e) he 2).trans (by norm_num)
  constructor <;> linarith only [a.1, a.2, b.1, b.2, c]

/-- The value of `1 + v` in `tTay`. -/
private theorem tay_in (b : Bool) {ep : Pair} {ke e : ℝ} (h : KT ke (9 / 8) 158 ep e) (k0 : 0 ≤ ke) (hk : ke ≤ 2 ^ 45) (he : |e| ≤ 1722 / 10000) :
    Wp (36 / 100 * (ke * |e|) + 7 / 2 * 2 ^ 47 * (|e| * |e|) + 2 ^ 31) (9 / 8) 1 (pAd2 pOne ((rMul b ep pTh).1, pFm b (ep.1 * ep.1) (qpF b ep.1) (rMul b ep pTh).2)) (rcI e) := by
  have hv := h.rmul b pTh_wp (by norm_num) (hk.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (t' := 94) rfl (by norm_num) (by norm_num)
    (by rw [abs_mul, show |(-1 / 3 : ℝ)| = 1 / 3 by rw [abs_of_neg (by norm_num)]; norm_num]; linarith only [he, (by norm_num : (1 : ℝ) ≤ 2 ^ 94)])
  obtain ⟨-, -, n3⟩ := h.near k0 (by norm_num)
  obtain ⟨v1, v2, v3⟩ := hv.near (by positivity) (by norm_num)
  obtain ⟨g1, g2⟩ := hv.fin
  have f1 := h.fin.1
  set v := rMul b ep pTh with hvd
  set E := |e| with hE
  have E0 : 0 ≤ E := abs_nonneg e
  have E2 : e ^ 2 = E * E := by rw [hE, abs_mul_abs_self, sq]
  have EE : E * E ≤ 2966 / 100000 := (mul_le_mul he he E0 (by norm_num)).trans (by norm_num)
  have EE0 : 0 ≤ E * E := by positivity
  rw [abs_mul, show |(-1 / 3 : ℝ)| = 1 / 3 by rw [abs_of_neg (by norm_num)]; norm_num] at v1 v2 v3
  have c1 : (ke + 1 + 2 ^ 15) / 2 ^ 100 ≤ 1 / 2 ^ 54 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have c2 : 9 / 8 / 2 ^ 53 + ke / 2 ^ 100 ≤ (1376 / 1000) / 2 ^ 53 := by norm_num at hk ⊢; linarith only [hk]
  have m1 : (ke + 1 + 2 ^ 15) / 2 ^ 100 * (E * (1 / 3)) ≤ 1 / 3 * (ke * E / 2 ^ 100) + 1 / 2 ^ 80 := by linarith only [he, E0]
  have m2 := mul_le_mul_of_nonneg_right c2 E0
  -- the high part of `e`
  have d1 : |val ep.1 - e| ≤ (1376 / 1000) / 2 ^ 53 * E + 3 / 2 ^ 158 := n3.trans (by linarith only [m2])
  obtain ⟨q1, q2, q3⟩ := qp_near b f1 (he.trans (by norm_num)) (d1.trans (by linarith only [he, (by norm_num : (3 : ℝ) / 2 ^ 158 ≤ 1 / 2 ^ 60)]))
  have a1 : |val ep.1| ≤ E + 1 / 2 ^ 53 := by
    have := abs_add_le (val ep.1 - e) e
    rw [sub_add_cancel] at this
    linarith only [this, d1, he, (by norm_num : (3 : ℝ) / 2 ^ 158 ≤ 1 / 2 ^ 60)]
  have a2 : |val ep.1 * val ep.1 - e ^ 2| ≤ 2753 / 1000 / 2 ^ 53 * (E * E) + 1 / 2 ^ 105 := by
    rw [show val ep.1 * val ep.1 - e ^ 2 = (val ep.1 - e) * (val ep.1 - e) + 2 * ((val ep.1 - e) * e) by ring]
    have b1 := wp_bmul d1 d1
    have b2 := wp_bmul d1 (le_refl |e|)
    rw [← hE] at b2
    have b3 := abs_add_le ((val ep.1 - e) * (val ep.1 - e)) (2 * ((val ep.1 - e) * e))
    rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at b3
    have b4 : ((1376 / 1000) / 2 ^ 53 * E + 3 / 2 ^ 158) * ((1376 / 1000) / 2 ^ 53 * E + 3 / 2 ^ 158) ≤ 1 / 2 ^ 107 := by
      have x : (1376 / 1000) / 2 ^ 53 * E + 3 / 2 ^ 158 ≤ 1 / 4 / 2 ^ 53 := by linarith only [he, (by norm_num : (3 : ℝ) / 2 ^ 158 ≤ 1 / 2 ^ 60)]
      exact (mul_le_mul x x (by positivity) (by norm_num)).trans (by norm_num)
    have b5 : (3 : ℝ) / 2 ^ 158 * E ≤ 1 / 2 ^ 156 := by linarith only [he, (by norm_num : (0 : ℝ) < 1 / 2 ^ 158)]
    linarith only [b1, b2, b3, b4, b5, EE0]
  have a3 : |val ep.1 * val ep.1| ≤ 3 / 100 := by
    have := abs_add_le (val ep.1 * val ep.1 - e ^ 2) (e ^ 2)
    rw [sub_add_cancel, E2, abs_of_nonneg EE0, ← E2] at this
    linarith only [this, a2, EE, E2]
  obtain ⟨p1, -, p2⟩ := op_mul f1 f1 (a3.trans (by norm_num))
  have a4 : |val (ep.1 * ep.1) - e ^ 2| ≤ 3755 / 1000 / 2 ^ 53 * (E * E) + 1 / 2 ^ 104 := by
    have t1 := abs_add_le (val (ep.1 * ep.1) - val ep.1 * val ep.1) (val ep.1 * val ep.1 - e ^ 2)
    rw [sub_add_sub_cancel] at t1
    have t2 := abs_add_le (val ep.1 * val ep.1 - e ^ 2) (e ^ 2)
    rw [sub_add_cancel, E2, abs_of_nonneg EE0, ← E2] at t2
    linarith only [t1, t2, p2, a2, EE, EE0, E2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 107)]
  set s := val (ep.1 * ep.1) with hs
  have a5 : |s| ≤ (1 + 1 / 2 ^ 50) * (E * E) + 1 / 2 ^ 104 := by
    have := abs_add_le (s - e ^ 2) (e ^ 2)
    rw [sub_add_cancel, E2, abs_of_nonneg EE0, ← E2] at this
    linarith only [this, a4, EE0, E2]
  have a6 := wp_bmul a5 q2
  have v2' : |val v.2| ≤ 1 / 2 ^ 53 := v2.trans (by linarith only [he, (by norm_num : (2 : ℝ) / 2 ^ 94 ≤ 1 / 2 ^ 60)])
  obtain ⟨r1, r2⟩ := fm_tight b p1 q1 g2 (a6.trans (by linarith only [EE, (by norm_num : (1 : ℝ) ≤ 2 ^ 500)])) (v2'.trans (by norm_num))
  set g := val (pFm b (ep.1 * ep.1) (qpF b ep.1) v.2) with hg
  have a7 := abs_add_le (s * val (qpF b ep.1)) (val v.2)
  have r3 : |g - (s * val (qpF b ep.1) + val v.2)| ≤ 501 / 1000 / 2 ^ 53 * (E * E) + 2 / 2 ^ 106 := by
    linarith only [r2, a6, a7, v2', EE, EE0, (by norm_num : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 107)]
  have r4 := wp_bmul a4 q2
  have r5 : |g| ≤ (1 / 4 + 1 / 2 ^ 40) * (E * E) + 1 / 2 ^ 52 := by
    have := abs_add_le (g - (s * val (qpF b ep.1) + val v.2)) (s * val (qpF b ep.1) + val v.2)
    rw [sub_add_cancel] at this
    linarith only [this, r3, a7, a6, v2', EE, EE0]
  rw [E2, abs_of_nonneg EE0] at q3
  obtain ⟨Y0, Y1⟩ := rcI_size he
  have G1 : ke * E / 2 ^ 100 ≤ 1 / 2 ^ 55 := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul hk (he.trans (by norm_num)) E0 (by positivity) : ke * E ≤ 2 ^ 45 * 1).trans (by norm_num)
  have tot : |1 + (val v.1 + g) - rcI e| ≤ 1 / 3 * (ke * E / 2 ^ 100) + 295 / 100 / 2 ^ 53 * (E * E) + 1 / 2 ^ 70 := by
    have x1 := abs_le.1 v1
    have x2 := abs_le.1 r3
    have x3 := abs_le.1 r4
    have x4 := abs_le.1 q3
    rw [show 1 + (val v.1 + g) - rcI e = (val v.1 + val v.2 - e * (-1 / 3)) + (g - (s * val (qpF b ep.1) + val v.2)) + (s - e ^ 2) * val (qpF b ep.1) +
      (e ^ 2 * val (qpF b ep.1) - (rcI e - 1 + e / 3)) by ring, abs_le]
    rw [E2] at x3 ⊢
    have e94 : (5 : ℝ) / 2 ^ 94 ≤ 1 / 2 ^ 90 := by norm_num
    constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2, m1, he, EE0, EE, e94]
  have hv1 : |val v.1| ≤ 1 / 8 := by
    have := abs_add_le (val v.1 - e * (-1 / 3)) (e * (-1 / 3))
    rw [sub_add_cancel, abs_mul, show |(-1 / 3 : ℝ)| = 1 / 3 by rw [abs_of_neg (by norm_num)]; norm_num] at this
    have c3 : ((9 / 8 + 9 / 8 + 2) / 2 ^ 53 + (ke + 1 + 2 ^ 15) / 2 ^ 100) * (E * (1 / 3)) ≤ 1 / 100 :=
      (mul_le_mul (show _ ≤ (1 : ℝ) / 10 by linarith only [c1]) (show E * (1 / 3) ≤ 1 / 10 by linarith only [he]) (by positivity) (by norm_num)).trans (by norm_num)
    linarith only [this, v3, c3, he, (by norm_num : (3 : ℝ) / 2 ^ 94 ≤ 1 / 100)]
  have w := one_add g1 r1 hv1 (r5.trans (by linarith only [EE])) tot (by linarith only [EE, G1]) (by linarith only [Y0]) (by linarith only [Y1])
  refine w.mono ?_ le_rfl le_rfl
  rw [mul_one_div, div_le_iff₀ (by linarith only [Y0])]
  have z1 := mul_le_mul_of_nonneg_left Y0 (show 0 ≤ ke * E by positivity)
  have z2 := mul_le_mul_of_nonneg_left Y0 EE0
  linarith only [r5, EE, Y0, z1, z2, EE0, E0, (show 0 ≤ ke * E by positivity)]

private theorem tay_k {ke e : ℝ} (hk : ke ≤ 2 ^ 45) (he : |e| ≤ 1722 / 10000) :
    36 / 100 * (ke * |e|) + 7 / 2 * 2 ^ 47 * (|e| * |e|) + 2 ^ 31 ≤ 2 ^ 47 := by
  have a := mul_le_mul hk he (abs_nonneg e) (by positivity)
  have b := mul_le_mul he he (abs_nonneg e) (by positivity)
  norm_num at a b ⊢; linarith only [a, b]

/-- **The term by the series, its first two terms in pairs.** -/
theorem tTay_ok (b : Bool) {id ep : Pair} {ki ke e I : ℝ} {n : ℕ} (hn : n ≤ 400) (hi : Wp ki (9 / 8) n id I) (I0 : 0 < I) (hki : ki ≤ 2 ^ 45) (h : KT ke (9 / 8) 158 ep e) (k0 : 0 ≤ ke)
    (hk : ke ≤ 2 ^ 45) (he : |e| ≤ 1722 / 10000) : Wp (ki + 36 / 100 * (ke * |e|) + 7 / 2 * 2 ^ 47 * (|e| * |e|) + 2 ^ 32) 5 (n + 1) (tTay b id ep) (I * rcI e) :=
  (hi.rmul b (tay_in b h k0 hk he) (hki.trans (by norm_num)) (tay_k hk he) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    fun z => (z.elim I0.ne' (by have := (rcI_size he).1; intro h; linarith only [this, h])).elim).mono (by linarith only) (by norm_num) le_rfl

/-- **`e` in pairs.** -/
theorem tE_ok (b : Bool) {id K : Pair} {ki kK κ I : ℝ} (hi : Wp ki (9 / 8) 60 id I) (I0 : 0 < I) (hki : ki ≤ 2 ^ 44)
    (hK : KT kK (9 / 8) 289 K κ) (h0 : 0 ≤ ki) (hk : kK + ki ≤ 2 ^ 45 - 2 ^ 15) (h2 : |κ * I * I| ≤ 1) :
    KT (kK + 2 * ki + 2 ^ 17) (9 / 8) 158 (tE b K id) (κ * I * I) := by
  have I1 := hi.lo.resolve_left I0.ne'
  rw [abs_of_pos I0] at I1
  have s : |κ * I| ≤ 2 ^ 60 := by
    rw [abs_mul, abs_of_pos I0] at h2
    have := mul_le_mul_of_nonneg_left I1 (abs_nonneg (κ * I))
    rw [mul_one_div, div_le_iff₀ (by positivity)] at this
    linarith only [this, h2]
  have a := hK.rmul b hi I0.ne' (by linarith only [hk, h0]) (hki.trans (by norm_num)) (by norm_num) (by norm_num) (t' := 225) rfl (by norm_num) (by norm_num)
    (s.trans (by norm_num))
  have c := a.rmul b hi I0.ne' (by norm_num at hk hki ⊢; linarith only [hk, hki]) (hki.trans (by norm_num)) (by norm_num) (by norm_num) (t' := 161) rfl (by norm_num) (by norm_num)
    (h2.trans (by norm_num))
  rw [tE, pMul_eq]
  exact (c.nrm (t := 158) (by norm_num at hk hki ⊢; linarith only [hk, hki]) (by norm_num) (by norm_num) (h2.trans (by norm_num))).mono (by linarith only) le_rfl

/-- `e = 0`, for the smallest `d`. -/
theorem tE_z (b : Bool) {id K : Pair} {ki e I : ℝ} {n : ℕ} (hn : n ≤ 400) (hi : Wp ki (9 / 8) n id I) (I0 : 0 < I) (hki : ki ≤ 2 ^ 45)
    (h1 : Z64 K.1) (h2 : Z64 K.2) (he : |e| ≤ 1 / 2 ^ 158) : KT 0 (9 / 8) 158 (tE b K id) e := by
  obtain ⟨a, c⟩ := rMul_z b h1 h2 hi I0.ne' (hki.trans (by norm_num)) (by norm_num) (hn.trans (by norm_num))
  obtain ⟨a, c⟩ := rMul_z b a c hi I0.ne' (hki.trans (by norm_num)) (by norm_num) (hn.trans (by norm_num))
  rw [tE, pMul_eq]
  obtain ⟨a, c⟩ := pNrm_z a c
  exact KT.of_z a c he

/-- `e` as a double. -/
private theorem ser_e {id K : Pair} {ki kK κ I : ℝ} (hi : Wp ki (9 / 8) 60 id I) (I0 : 0 < I) (hki : ki ≤ 2 ^ 45)
    (hK : KT kK (9 / 8) 289 K κ) (k0 : 0 ≤ kK) (hk : kK ≤ 2 ^ 45) (h2 : |κ * I * I| ≤ 1 / 100) :
    |val id.1 - I| ≤ 1376 / 1000 / 2 ^ 53 * I ∧ Fin64 (K.1 * (id.1 * id.1)) ∧
      |val (K.1 * (id.1 * id.1)) - κ * I * I| ≤ 615 / 100 / 2 ^ 53 * |κ * I * I| + 1 / 2 ^ 160 := by
  obtain ⟨-, -, n⟩ := hK.near k0 (by norm_num)
  have I1 := hi.lo.resolve_left I0.ne'
  have I2 := hi.hi
  have a := hi.head_err
  have c2 : ∀ x : ℝ, x ≤ 2 ^ 45 → 9 / 8 / 2 ^ 53 + x / 2 ^ 100 ≤ (1376 / 1000) / 2 ^ 53 := fun x hx => by norm_num at hx ⊢; linarith only [hx]
  rw [abs_of_pos I0] at I1 I2 a
  replace a := a.trans (mul_le_mul_of_nonneg_right (c2 _ hki) I0.le)
  replace n := n.trans (add_le_add_left (mul_le_mul_of_nonneg_right (c2 _ hk) (abs_nonneg κ)) _)
  refine ⟨a, ?_⟩
  have J0 : 0 ≤ I * I := by positivity
  have J1 : 1 / 2 ^ 120 ≤ I * I := (by norm_num : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 60)).trans (mul_le_mul I1 I1 (by positivity) I0.le)
  have J2 : I * I ≤ 2 ^ 120 := (mul_le_mul I2 I2 I0.le (by positivity)).trans (by norm_num)
  have E : |κ * I * I| = |κ| * (I * I) := by rw [mul_assoc, abs_mul, abs_of_nonneg J0]
  rw [E] at h2 ⊢
  have q1 : |val id.1 * val id.1 - I * I| ≤ 2753 / 1000 / 2 ^ 53 * (I * I) := by
    rw [show val id.1 * val id.1 - I * I = (val id.1 - I) * (val id.1 - I) + 2 * ((val id.1 - I) * I) by ring]
    have b1 := wp_bmul a a
    have b2 := wp_bmul a (abs_of_pos I0).le
    have b3 := abs_add_le ((val id.1 - I) * (val id.1 - I)) (2 * ((val id.1 - I) * I))
    rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at b3
    linarith only [b1, b2, b3, J0]
  have q2 := abs_add_le (val id.1 * val id.1 - I * I) (I * I)
  rw [sub_add_cancel, abs_of_nonneg J0] at q2
  obtain ⟨f1, -, q3⟩ := op_mul hi.fh hi.fh (q2.trans (by linarith only [q1, J2, J0, (by norm_num : (2 : ℝ) ^ 120 * 2 ≤ 2 ^ 1000)]))
  set q := val (id.1 * id.1) with hq
  have q4 : |q - I * I| ≤ 3755 / 1000 / 2 ^ 53 * (I * I) := by
    have := abs_add_le (q - val id.1 * val id.1) (val id.1 * val id.1 - I * I)
    rw [sub_add_sub_cancel] at this
    linarith only [this, q1, q2, q3, J1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 120))]
  have q5 : |q| ≤ (1 + 1 / 2 ^ 51) * (I * I) := by
    have := abs_add_le (q - I * I) (I * I)
    rw [sub_add_cancel, abs_of_nonneg J0] at this
    linarith only [this, q4, J0]
  have K0 : 0 ≤ |κ| * (I * I) := by positivity
  have m1 := wp_bmul n q5
  have m2 := wp_bmul (le_refl |κ|) q4
  have m3 : |val K.1 * q - κ * I * I| ≤ 5133 / 1000 / 2 ^ 53 * (|κ| * (I * I)) + 1 / 2 ^ 165 := by
    rw [show val K.1 * q - κ * I * I = (val K.1 - κ) * q + κ * (q - I * I) by ring]
    have := abs_add_le ((val K.1 - κ) * q) (κ * (q - I * I))
    linarith only [this, m1, m2, K0, J2, (by norm_num : (3 : ℝ) / 2 ^ 289 * ((1 + 1 / 2 ^ 51) * 2 ^ 120) ≤ 1 / 2 ^ 165)]
  have m4 := abs_add_le (val K.1 * q - κ * I * I) (κ * I * I)
  rw [sub_add_cancel, E] at m4
  obtain ⟨f2, -, m5⟩ := op_mul hK.fin.1 f1 (m4.trans (by linarith only [m3, h2, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000)]))
  refine ⟨f2, ?_⟩
  have := abs_add_le (val (K.1 * (id.1 * id.1)) - val K.1 * q) (val K.1 * q - κ * I * I)
  rw [sub_add_sub_cancel] at this
  linarith only [this, m3, m4, m5, K0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 166)]

/-- **The term by the series with a small `e`.** -/
theorem tSer_ok (b : Bool) {id K : Pair} {ki kK κ I : ℝ} (hi : Wp ki (9 / 8) 60 id I) (I0 : 0 < I) (h0 : 0 ≤ ki) (hki : ki ≤ 2 ^ 45)
    (hK : KT kK (9 / 8) 289 K κ) (k0 : 0 ≤ kK) (hk : kK ≤ 2 ^ 45) (h2 : |κ * I * I| ≤ 1 / 100) :
    Wp (102 / 100 * ki + 53 / 10 * 2 ^ 47 * |κ * I * I| + 2 ^ 10) (9 / 8) 61 (tSer b K id) (I * rcI (κ * I * I)) := by
  obtain ⟨a1, f2, a2⟩ := ser_e hi I0 hki hK k0 hk h2
  obtain ⟨R0, R1⟩ : 99 / 100 ≤ rcI (κ * I * I) ∧ rcI (κ * I * I) ≤ 101 / 100 := by
    have x := abs_le.1 (rcI_two (h2.trans (by norm_num)))
    have y := abs_le.1 h2
    have z : (κ * I * I) ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (by norm_num)
    constructor <;> linarith only [x.1, x.2, y.1, y.2, z]
  have I1 := hi.lo.resolve_left I0.ne'
  have I2 := hi.hi
  have r1 := hi.err
  have r2 := hi.ln
  rw [abs_of_pos I0] at I1 I2 r1 r2
  set e := κ * I * I with he
  set z := K.1 * (id.1 * id.1) with hz
  obtain ⟨p1, p2, p3⟩ := ps_near b f2 h2 (a2.trans (by linarith only [h2, (by norm_num : (1 : ℝ) / 2 ^ 160 ≤ 1 / 2 ^ 70)]))
  set P := val (psF b z) with hP
  have E0 := abs_nonneg e
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * I := by linarith only [I1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 60))]
  have W0 : 0 ≤ I * |e| := by positivity
  have W1 : I * |e| ≤ 1 / 100 * I := by linarith only [mul_le_mul_of_nonneg_left h2 I0.le]
  have z1 : |val z| ≤ (1 + 1 / 2 ^ 50) * |e| + 1 / 2 ^ 160 := by
    have := abs_add_le (val z - e) e
    rw [sub_add_cancel] at this
    linarith only [this, a2, E0]
  have i1 : |val id.1| ≤ (1 + 1 / 2 ^ 52) * I := by
    have := abs_add_le (val id.1 - I) I
    rw [sub_add_cancel, abs_of_pos I0] at this
    linarith only [this, a1, I0]
  have m1 : |val id.1 * val z| ≤ (1 + 1 / 2 ^ 49) * (I * |e|) + 1 / 2 ^ 159 * I := by
    have := wp_bmul i1 z1
    linarith only [this, W0, I0]
  obtain ⟨g1, -, m2⟩ := op_mul hi.fh f2 (m1.trans (by linarith only [W1, I2, I0, (by norm_num : (2 : ℝ) ^ 60 * 2 ≤ 2 ^ 1000)]))
  set g := val (id.1 * z) with hg
  have m3 : |g| ≤ (1 + 1 / 2 ^ 48) * (I * |e|) + 1 / 2 ^ 158 * I := by
    have := abs_add_le (g - val id.1 * val z) (val id.1 * val z)
    rw [sub_add_cancel] at this
    linarith only [this, m1, m2, T, W0, I0]
  have m4 := wp_bmul m3 p2
  obtain ⟨g2, m5⟩ := fm_tight b g1 p1 hi.fl (m4.trans (by linarith only [W1, I2, I0, (by norm_num : (2 : ℝ) ^ 60 * 2 ≤ 2 ^ 500)]))
    (r2.trans (by linarith only [I2, (by norm_num : (2 : ℝ) ^ 60 * 2 ≤ 2 ^ 500)]))
  set c := val (pFm b (id.1 * z) (psF b z) id.2) with hc
  have m6 := abs_add_le (g * P) (val id.2)
  have m7 : |c - (g * P + val id.2)| ≤ 701 / 1000 / 2 ^ 53 * (I * |e|) + 5 / 4 / 2 ^ 106 * I := by
    linarith only [m4, m5, m6, r2, T, W0, I0]
  have m8 : |c| ≤ 36 / 100 * (I * |e|) + 1 / 100 * I := by
    have := abs_add_le (c - (g * P + val id.2)) (g * P + val id.2)
    rw [sub_add_cancel] at this
    linarith only [this, m4, m6, m7, r2, W0, I0]
  have i2 : 99 / 100 * I ≤ |val id.1| := by
    have := abs_sub_abs_le_abs_sub I (val id.1)
    rw [abs_sub_comm I, abs_of_pos I0] at this
    linarith only [this, a1, I0]
  obtain ⟨F1, F2, F3, F4⟩ := wp_f2s hi.fh g2 (i1.trans (by linarith only [I2, I0, (by norm_num : (2 : ℝ) ^ 60 * 2 ≤ 2 ^ 900)])) (m8.trans (by linarith only [i2, W1, I0]))
  have tot : |val id.1 + c - I * rcI e| ≤ ki / 2 ^ 100 * I + 52 / 10 / 2 ^ 53 * (I * |e|) + 3 / 2 / 2 ^ 106 * I := by
    have x1 := wp_bmul m2 p2
    have x2 := wp_bmul (wp_bmul a1 z1) p2
    have x3 := wp_bmul (wp_bmul (abs_of_pos I0).le a2) p2
    have x4 := wp_bmul (abs_of_pos I0).le p3
    rw [show val id.1 + c - I * rcI e = (c - (g * P + val id.2)) + (val id.1 + val id.2 - I) + (g - val id.1 * val z) * P + (val id.1 - I) * val z * P +
      I * (val z - e) * P + I * (e * P - (rcI e - 1)) by ring]
    have y1 := abs_add_le ((c - (g * P + val id.2)) + (val id.1 + val id.2 - I) + (g - val id.1 * val z) * P + (val id.1 - I) * val z * P +
      I * (val z - e) * P) (I * (e * P - (rcI e - 1)))
    have y2 := abs_add_le ((c - (g * P + val id.2)) + (val id.1 + val id.2 - I) + (g - val id.1 * val z) * P + (val id.1 - I) * val z * P) (I * (val z - e) * P)
    have y3 := abs_add_le ((c - (g * P + val id.2)) + (val id.1 + val id.2 - I) + (g - val id.1 * val z) * P) ((val id.1 - I) * val z * P)
    have y4 := abs_add_le ((c - (g * P + val id.2)) + (val id.1 + val id.2 - I)) ((g - val id.1 * val z) * P)
    have y5 := abs_add_le (c - (g * P + val id.2)) (val id.1 + val id.2 - I)
    linarith only [x1, x2, x3, x4, y1, y2, y3, y4, y5, m1, m7, r1, T, W0, I0]
  have X0 : 99 / 100 * I ≤ I * rcI e := by linarith only [mul_le_mul_of_nonneg_left R0 I0.le]
  have X1 : I * rcI e ≤ 101 / 100 * I := by linarith only [mul_le_mul_of_nonneg_left R1 I0.le]
  have aX : |I * rcI e| = I * rcI e := abs_of_pos (by linarith only [X0, I0])
  have ks : ki / 2 ^ 100 * I ≤ 1 / 2 ^ 55 * I := mul_le_mul_of_nonneg_right (by norm_num at hki ⊢; linarith only [hki]) I0.le
  rw [show tSer b K id = pF2 id.1 (pFm b (id.1 * z) (psF b z) id.2) from rfl]
  refine ⟨F1, F2, .inr (by rw [aX]; linarith only [X0, I1, I0]), by rw [aX]; linarith only [X1, I2, I0], ?_, ?_⟩
  · rw [aX]
    have := abs_add_le (val id.1 + c - I * rcI e) (I * rcI e)
    rw [sub_add_cancel, aX] at this
    linarith only [F4, this, tot, X0, X1, I0, W1, ks, T]
  · rw [F3, aX]
    refine tot.trans ?_
    have y := mul_le_mul_of_nonneg_left X0 (show 0 ≤ (102 / 100 * ki + 53 / 10 * 2 ^ 47 * |e| + 2 ^ 10) / 2 ^ 100 by positivity)
    have h1 : 0 ≤ ki * I := by positivity
    linarith only [y, h1, W0, I0]

end Mathri.Special.Ellint3.F64
