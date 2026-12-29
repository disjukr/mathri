/-
The kernel of the binary64 `asind` and `acosd` (`Mathri.Special.ArcDeg.F64.akD`) as a binary64 program, with FMA
and without. With `S(z) = arcsin(z)/(π·z)` (`Mathri.Atanpi.arcS`):

* `geD_ok`: `K + g(w)` is within `180·0.505·2^-56` of `180·S(z)` on `w ≈ z² ≤ 1/4`;
* `akD_ok`: the kernel is the rounding of `180·v` with `v` within `|M|·0.69·2^-56` of `C + M·S(z)`, and terms far
  below an ulp.
-/
module

public import Mathri.Atanpi.F64.ArcKer
public import Mathri.Atanpi.F64.ArcSpec
public import Mathri.Special.ArcDeg.F64.AsinFn
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.P0.NoFma.ArcKer
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Split
import Mathri.Atan.F64.CR.RowKerF

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.F64 Mathri.Atan Mathri.Atanpi Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

open Mathri.Atan.F64.P0.SqData in
/-- The range of `c0 + v·T(v)`. -/
private theorem g_range {v R : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) (hR : R = hb AsinPoly.csR v)
    (hRb : |R| ≤ 21266563 / 2 ^ 22) :
    |val (d64 AsinPoly.wD0) + v * hb AsinPoly.csT v| ≤ 1355 / 1000 := by
  have hT : |hb AsinPoly.csT v| ≤ 108180 / 10000 := by
    have h := hb_abs_le AsinPoly.csT (b := 1 / 4) h0 (by norm_num; exact h1)
    have : hbAbs AsinPoly.csT (1 / 4) ≤ 108180 / 10000 := by decide +kernel
    exact h.trans (((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num))
  have e : hb AsinPoly.csT v = 2687888034010621 / 2 ^ 48 + v * R := by
    rw [hR]; simp only [AsinPoly.csT, hb]; push_cast; ring
  have k1 := pm (show |v| ≤ 1 / 4 by rw [abs_of_nonneg h0]; exact h1) hT
  have k2 : 0 ≤ v * hb AsinPoly.csT v := by
    refine mul_nonneg h0 ?_
    have := pm (show |v| ≤ 1 / 4 by rw [abs_of_nonneg h0]; exact h1) hRb
    rw [e]
    linarith only [(abs_le.1 this).1]
  rw [AsinPoly.d0_spec.2]
  rw [abs_of_nonneg k2] at k1
  rw [abs_le]
  push_cast
  constructor <;> linarith only [k1, k2]

/-- **The evaluation** of `g`. -/
private theorem geD_err (b : Bool) {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    Fin64 (geD b w) ∧ |val (geD b w)| ≤ 136 / 100 ∧
      |val (geD b w) - (val (d64 AsinPoly.wD0) + val w * hb AsinPoly.csT (val w))| ≤ 6357 / 1000 / 2 ^ 53 := by
  obtain ⟨fR, eR, bR⟩ := AsinPoly.pR_err b fw h0 h1
  have hr := g_range h0 h1 rfl bR
  have hw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  obtain ⟨f0, v0⟩ := AsinPoly.d0_spec
  obtain ⟨f1, v1⟩ := AsinPoly.d1_spec
  have e : hb AsinPoly.csT (val w) = val (d64 AsinPoly.wD1) + val w * hb AsinPoly.csR (val w) := by
    rw [v1]; rfl
  rw [e] at hr ⊢
  have b0 : |val (d64 AsinPoly.wD0)| ≤ 1351 / 1000 := by rw [v0]; norm_num [abs_of_neg]
  have b1 : |val (d64 AsinPoly.wD1)| ≤ 956 / 100 := by rw [v1]; norm_num [abs_of_pos]
  have p1 : 0 ≤ val (d64 AsinPoly.wD1) := by rw [v1]; norm_num
  -- `l0 = c0 + c1·w`
  have hP := pm hw b1
  have hP0 := mul_nonneg h0 p1
  have hl : |val w * val (d64 AsinPoly.wD1) + val (d64 AsinPoly.wD0)| ≤ 136 / 100 := by
    rw [abs_of_nonneg hP0] at hP
    have := abs_le.1 b0
    rw [v0] at this ⊢
    push_cast at this ⊢
    rw [abs_le]; constructor <;> linarith only [hP, hP0]
  obtain ⟨fl, el⟩ := ad_maH b fw f1 f0 hw b1 b0 (by norm_num) (hl.trans (by norm_num))
  -- `w²`
  obtain ⟨f2, e2, -⟩ := rn_mul fw fw hw hw (by norm_num)
  replace e2 := weaken_η e2
  have hww := pm hw hw
  have b2 : |val (w * w)| ≤ 63 / 1000 := by have := abs_le_of_sub e2; linarith only [this, e2, hww]
  have bR' : |val (AsinPoly.pR b w)| ≤ 508 / 100 := by have := abs_le_of_sub eR; linarith only [this, bR]
  have bl : |val (ma b w (d64 AsinPoly.wD1) (d64 AsinPoly.wD0))| ≤ 137 / 100 := by
    have := abs_le_of_sub el; linarith only [this, hl, hP]
  have hq := pm b2 bR'
  obtain ⟨fg, eg⟩ := ad_maH b f2 fR fl b2 bR' bl (by norm_num) (by
    have := abs_add_le (val (w * w) * val (AsinPoly.pR b w)) (val (ma b w (d64 AsinPoly.wD1) (d64 AsinPoly.wD0)))
    linarith only [this, hq, bl])
  change Fin64 (geD b w) at fg
  change |val (geD b w) - _| ≤ _ at eg
  have hq' : |val (w * w) * val (AsinPoly.pR b w) - val w * val w * hb AsinPoly.csR (val w)| ≤ 1644 / 1000 / 2 ^ 53 := by
    have k1 := err_mul e2 eR hww bR'
    linarith only [k1, hww]
  have key : |val (geD b w) - (val (d64 AsinPoly.wD0) + val w * (val (d64 AsinPoly.wD1) +
      val w * hb AsinPoly.csR (val w)))| ≤ 6357 / 1000 / 2 ^ 53 := by
    rw [show val (geD b w) - (val (d64 AsinPoly.wD0) + val w * (val (d64 AsinPoly.wD1) +
      val w * hb AsinPoly.csR (val w))) = (val (geD b w) - (val (w * w) * val (AsinPoly.pR b w) +
        val (ma b w (d64 AsinPoly.wD1) (d64 AsinPoly.wD0)))) + (val (w * w) * val (AsinPoly.pR b w) -
        val w * val w * hb AsinPoly.csR (val w)) + (val (ma b w (d64 AsinPoly.wD1) (d64 AsinPoly.wD0)) -
        (val w * val (d64 AsinPoly.wD1) + val (d64 AsinPoly.wD0))) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [eg, el, hq, hq', hP]
  refine ⟨fg, ?_, key⟩
  have := abs_le_of_sub key
  linarith only [this, hr]

/-- `K`, with the integer of 27 bits. -/
theorem kD : Fin64 (d64 AsinPoly.wK) ∧ val (d64 AsinPoly.wK) = ((122990539 : ℤ) : ℝ) * 2 ^ (-21 : ℤ) := by
  obtain ⟨f, v⟩ := AsinPoly.k_spec
  exact ⟨f, by rw [v]; norm_num⟩

open Mathri.Atan.F64.P0.SqData in
/-- **The polynomial**: `K + g(w)` against `180·S(z)`. -/
theorem geD_ok (b : Bool) {w : Binary64} {z ω : ℝ} (hw : ArcNear w z ω) :
    Fin64 (geD b w) ∧ |val (geD b w)| ≤ 136 / 100 ∧
      |val (d64 AsinPoly.wK) + val (geD b w) - 180 * arcS z| ≤ 180 * (505 / 1000 / 2 ^ 56 + ω * (1 / 2 ^ 58)) := by
  have hzz : z * z ≤ 1 / 2 * (1 / 2) := mul_le_mul hw.z1 hw.z1 hw.z0.le (by norm_num)
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  obtain ⟨fg, bg, eg⟩ := geD_err b hw.fw hw.w0 hw.w1
  refine ⟨fg, bg, ?_⟩
  have hn := AsinPoly.near hw.w0 hw.w1
  have hPZ := sqP_le hzz0 (by linarith only [hzz])
  have hap := sq_approx (z := z) (by rw [abs_of_pos hw.z0]; exact hw.z1)
  rw [abs_of_pos hw.z0, sq] at hap
  have hK := AsinPoly.kc
  rw [← AsinPoly.k_spec.2, ← AsinPoly.d0_spec.2] at hK
  have hq := piQ_near
  generalize val (geD b w) = g at *
  generalize val (d64 AsinPoly.wD0) = c at *
  generalize val (d64 AsinPoly.wK) = K at *
  generalize hb AsinPoly.csT (val w) = T at *
  have div180 : ∀ {x y : ℝ}, |x| ≤ y → |x / 180| ≤ y / 180 := fun h => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180)]; exact div_le_div_of_nonneg_right h (by norm_num)
  have e1 : |g / 180 - (c / 180 + val w * (T / 180))| ≤ 6357 / 1000 / 2 ^ 53 / 180 := by
    have := div180 eg; rwa [show (g - (c + val w * T)) / 180 = g / 180 - (c / 180 + val w * (T / 180)) by ring] at this
  have e2 : |T / 180 - piQ * hb sqP (val w)| ≤ 15222841 / 2 ^ 75 / 180 := by
    have := div180 hn
    rwa [show (T - 180 * piQ * hb sqP (val w)) / 180 = T / 180 - piQ * hb sqP (val w) by ring] at this
  have e3 : |K / 180 + c / 180 - 1 / Real.pi| ≤ 12756437 / 2 ^ 80 / 180 + 1 / 2 ^ 120 := by
    have := div180 hK
    rw [show (K + c - 180 * piQ) / 180 = K / 180 + c / 180 - piQ by ring] at this
    have k := abs_sub_le (K / 180 + c / 180) (piQ : ℝ) (1 / Real.pi)
    linarith only [this, k, hq]
  have m := arc_poly hw.z0 hw.z1 hw.w0 hw.w1 hw.ω0 hw.hw e1 e2
    (sq_lip4 hw.w0 hw.w1 hzz0 (by linarith only [hzz])) (hPZ.trans (by norm_num)) e3 hap
  rw [show K + g - 180 * arcS z = 180 * (K / 180 + g / 180 - arcS z) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 180)]
  refine mul_le_mul_of_nonneg_left (m.trans ?_) (by norm_num)
  linarith only []

/-! ## The sums -/

/-- **Fast2Sum** of `0`, `90` or `180` and `|p| ≤ 60`. -/
private theorem f2sD {h p : Binary64} (fh : Fin64 h) (fp : Fin64 p) (hp : |val p| ≤ 60)
    (hc : val h = 0 ∨ val h = 90 ∨ val h = 180) :
    Fin64 (h + p) ∧ Fin64 ((h - (h + p)) + p) ∧ val (h + p) + val ((h - (h + p)) + p) = val h + val p ∧
      |val ((h - (h + p)) + p)| ≤ val h * (1 / 2 ^ 52) := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have h0 : 0 ≤ val h := by rcases hc with h | h | h <;> linarith only [h]
  have hh : val h ≤ 180 := by rcases hc with h | h | h <;> linarith only [h]
  have hb : |val h + val p| ≤ 240 := by rw [abs_le]; constructor <;> linarith only [h0, hh, p1, p2]
  obtain ⟨fs, vs⟩ := add_ok fh fp (hb.trans (by norm_num))
  have hr := rn_err (val h + val p)
  rw [← vs] at hr
  rcases hc with hz | hv
  · have e : val (h + p) = val p := by rw [vs, hz, zero_add, roundAt_of_onGrid (onGrid_val fp)]
    obtain ⟨fd, vd⟩ := sub_ex fh fs (by rw [hz, e, zero_sub]; exact onGrid_neg (onGrid_val fp))
      (by rw [hz, e, zero_sub, abs_neg]; exact hp.trans (by norm_num))
    rw [hz, e, zero_sub] at vd
    obtain ⟨fe, ve⟩ := add_ex fd fp (by rw [vd, neg_add_cancel]; exact onGrid_zero) (by rw [vd]; norm_num)
    rw [vd, neg_add_cancel] at ve
    exact ⟨fs, fe, by rw [ve, e, hz]; ring, by rw [ve, hz]; norm_num⟩
  have h9 : 90 ≤ val h := by rcases hv with h | h <;> linarith only [h]
  have hs1 : val (h + p) ≤ 2 * val h := by
    rw [vs]; exact rn_le (onGrid_two_mul (onGrid_val fh)) (by linarith only [p2, h9])
  have hs0 : val h ≤ 2 * val (h + p) ∨ val p ≤ -(val h / 2) := by
    by_cases hx : val p ≤ -(val h / 2)
    · exact Or.inr hx
    · left
      have k := (abs_le.1 hr).1
      by_contra hn
      have : val h / 2 ≤ val h + val p := by linarith only [not_le.1 hx]
      have g : OnGrid (val h / 2) := by
        rcases hv with h | h <;> rw [h]
        · have := onGrid_of_int 45 0 (by norm_num) (by norm_num)
          norm_num at this ⊢; exact this
        · have := onGrid_of_int 45 1 (by norm_num) (by norm_num)
          norm_num at this ⊢; exact this
      have := rn_ge g this
      rw [← vs] at this
      linarith only [this, not_le.1 hn]
  have hg : OnGrid (val h - val (h + p)) := by
    rcases hs0 with hx | hx
    · rw [← sterbenz (onGrid_val fh) (onGrid_val fs) hx hs1]; exact onGrid_roundAt _
    · have k := sterbenz (onGrid_val fh) (onGrid_neg (onGrid_val fp)) (by linarith only [hx])
        (by linarith only [p1, h9])
      rw [sub_neg_eq_add] at k
      rw [vs, k, show val h - (val h + val p) = -val p by ring]
      exact onGrid_neg (onGrid_val fp)
  obtain ⟨fd, vd⟩ := sub_ex fh fs hg (by
    rw [abs_le]
    have := (abs_le.1 hr)
    have hh' := (abs_le.1 hb)
    constructor <;> linarith only [this.1, this.2, hh'.1, hh'.2, hs1, h0, hh, hb, p1, p2])
  have e : val (h - (h + p)) + val p = val h + val p - val (h + p) := by rw [vd]; ring
  obtain ⟨fe, ve⟩ := add_ex fd fp (by rw [e, vs]; exact add_err_onGrid (onGrid_val fh) (onGrid_val fp))
    (by rw [e, abs_sub_comm]; linarith only [hr, hb])
  rw [e] at ve
  refine ⟨fs, fe, by rw [ve]; ring, ?_⟩
  rw [ve, abs_sub_comm]
  have : |val h + val p| ≤ val h * (5 / 3) := by rw [abs_le]; constructor <;> linarith only [h9, p1, p2]
  linarith only [hr, this, h9]

/-- **The kernel**, on real numbers. -/
private theorem kernD_real {K C m ml M S g s e t2 t4 r d mh p : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ 5865 / 100) (hC0 : 0 ≤ C)
    (hm : |m + ml - M| ≤ |M| * (1 / 2 ^ 73) + 1 / 2 ^ 190)
    (hml : |ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) (hma : |m| ≤ |M| * (10001 / 10000) + 1 / 2 ^ 188)
    (hg : |g| ≤ 136 / 100) (hd : |K + g - 180 * S| ≤ 180 * d) (hd1 : d ≤ 1 / 2 ^ 40) (hd0 : 0 ≤ d)
    (hδb : |m - mh| ≤ 1 / 2 ^ 25 * |m|) (hp : p = mh * K) (hs : s + e = 180 * C + p)
    (he : |e| ≤ C * (1 / 2 ^ 44)) (e2 : |t2 - (m - mh + ml)| ≤ u * |m - mh + ml| + η)
    (e4 : |t4 - (t2 * K + e)| ≤ (2001 / 1000 * |t2 * K| + |e|) / 2 ^ 53 + 4 / 2 ^ 200)
    (er : |r - (m * g + t4)| ≤ (2001 / 1000 * |m * g| + |t4|) / 2 ^ 53 + 4 / 2 ^ 200) :
    |s + r - 180 * (C + M * S)| ≤
      180 * (|M| * (1001 / 1000 * d + 1816 / 10000 / 2 ^ 56) + C / 2 ^ 97 + 1 / 2 ^ 180) := by
  replace e2 := weaken_η e2
  have hM0 := abs_nonneg M
  have hKa : |K| ≤ 5865 / 100 := by rw [abs_of_nonneg hK0]; exact hK
  have a1 : |m - mh + ml| ≤ |M| * (1 / 2 ^ 24) + 1 / 2 ^ 187 := by
    have := abs_add_le (m - mh) ml; linarith only [this, hδb, hml, hma, hM0]
  have a2 : |t2| ≤ |M| * (1 / 2 ^ 23) + 1 / 2 ^ 186 := by
    have := abs_le_of_sub e2; linarith only [this, a1, hM0]
  have a3 := pm a2 hKa
  have a4 : |t4| ≤ C * (1 / 2 ^ 43) + |M| * (1 / 2 ^ 16) + 1 / 2 ^ 178 := by
    have h1 := abs_le_of_sub e4
    have h2 := abs_add_le (t2 * K) e
    linarith only [h1, h2, a3, he, hM0, hC0]
  have a5 := pm hma hg
  have x2 := pm e2 hKa
  have x3 := pm hma hd
  have x4 : |180 * S| ≤ 61 := by
    have k1 := abs_le_of_sub (abs_sub_comm (K + g) (180 * S) ▸ hd)
    have k2 := abs_add_le K g
    linarith only [k1, k2, hKa, hg, hd1]
  have x5 := pm hm x4
  have x6 := pm hml hg
  have x7 := pm hml hd
  have e' : s + r - 180 * (C + M * S) = ((r - (m * g + t4)) + (t4 - (t2 * K + e)) + (t2 - (m - mh + ml)) * K +
      m * (K + g - 180 * S)) + ((m + ml - M) * (180 * S) + ml * (K + g - 180 * S) - ml * g) := by
    linear_combination hs + hp
  rw [e']
  have t1 := abs_add4 (r - (m * g + t4)) (t4 - (t2 * K + e)) ((t2 - (m - mh + ml)) * K) (m * (K + g - 180 * S))
  have t2' := abs_sub ((m + ml - M) * (180 * S) + ml * (K + g - 180 * S)) (ml * g)
  have t3 := abs_add_le ((m + ml - M) * (180 * S)) (ml * (K + g - 180 * S))
  have t5 := abs_add_le ((r - (m * g + t4)) + (t4 - (t2 * K + e)) + (t2 - (m - mh + ml)) * K +
      m * (K + g - 180 * S)) ((m + ml - M) * (180 * S) + ml * (K + g - 180 * S) - ml * g)
  have hX : 0 ≤ |M| * d := mul_nonneg hM0 hd0
  have k1 : (|M| * (10001 / 10000) + 1 / 2 ^ 188) * (180 * d) =
    180 * (10001 / 10000) * (|M| * d) + 180 / 2 ^ 188 * d := by ring
  have k2 : (|M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) * (180 * d) =
    180 * (1001 / 1000 / 2 ^ 53) * (|M| * d) + 180 / 2 ^ 190 * d := by ring
  have k3 : 180 * (|M| * (1001 / 1000 * d + 1816 / 10000 / 2 ^ 56) + C / 2 ^ 97 + 1 / 2 ^ 180) =
    180 * (1001 / 1000) * (|M| * d) + 180 * (1816 / 10000 / 2 ^ 56) * |M| + 180 / 2 ^ 97 * C + 180 / 2 ^ 180 := by ring
  rw [k3]
  linarith only [t1, t2', t3, t5, x2, x3, x5, x6, x7, k1, k2, hX, e4, er, a1, a3, a4, a5, he, hM0, hC0, hd1]

/-- The promise of a kernel in degrees: the rounding of `180·v`, `v` next to `C + M·S(z)`. -/
def ArcKerD (ker : ArcKer) : Prop :=
  ∀ (w m ml C : Binary64) (z ω M : ℝ), ArcNear w z ω → Fin64 m → Fin64 ml → Fin64 C → |M| ≤ 1 →
    |val m + val ml - M| ≤ |M| * (1 / 2 ^ 73) + 1 / 2 ^ 190 →
    |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 → 1 / 2 ^ 60 ≤ |val m| →
    (val C = 0 ∨ val C = 1 / 2 ∨ val C = 1) →
    Fin64 (ker w m ml C) ∧ ∃ v : ℝ, val (ker w m ml C) = Model.roundAt fmt (180 * v) ∧
      |v - (val C + M * arcS z)| ≤ |M| * (69 / 100 / 2 ^ 56 + ω * (1001 / 1000 / 2 ^ 58)) + 1 / 2 ^ 96

theorem d180 : Fin64 (d64 wD180) ∧ val (d64 wD180) = 180 := by
  obtain ⟨f, v⟩ := of_decodes (w := wD180) (q := 180) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wD180) = _ from v]; norm_num⟩

/-- `180·C`, exact. -/
private theorem h_exact {C : Binary64} (fC : Fin64 C) (hC : val C = 0 ∨ val C = 1 / 2 ∨ val C = 1) :
    Fin64 (C * d64 wD180) ∧ val (C * d64 wD180) = 180 * val C := by
  obtain ⟨f, v⟩ := d180
  have hg : OnGrid (val C * 180) := by
    rcases hC with h | h | h <;> rw [h]
    · rw [zero_mul]; exact onGrid_zero
    · have := onGrid_of_int 45 1 (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    · have := onGrid_of_int 45 2 (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
  have hb : |val C * 180| ≤ 180 := by rcases hC with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨fh, vh⟩ := mul_ok fC f (by rw [v]; exact hb.trans (by norm_num))
  exact ⟨fh, by rw [vh, v, roundAt_of_onGrid hg]; ring⟩

/-- **The kernel**. -/
theorem akD_ok (b : Bool) : ArcKerD (akD b) := by
  intro w m ml C z ω M hw fm fml fC hM1 hm hml hm0 hC
  obtain ⟨fg, bg, hE⟩ := geD_ok b hw
  obtain ⟨fK, vK⟩ := kD
  have bK : 0 ≤ val (d64 AsinPoly.wK) ∧ val (d64 AsinPoly.wK) ≤ 5865 / 100 := by rw [vK]; constructor <;> norm_num
  have bK' : |val (d64 AsinPoly.wK)| ≤ 5865 / 100 := by rw [abs_of_nonneg bK.1]; exact bK.2
  have hma := arc_m (hm.trans (by linarith only [abs_nonneg M] : _ ≤ |M| / 2 ^ 73 + 1 / 2 ^ 190)) hml
  have hC0 : 0 ≤ val C ∧ val C ≤ 1 := by rcases hC with h | h | h <;> rw [h] <;> norm_num
  have b1 : |val m| ≤ 10002 / 10000 := by linarith only [hma, hM1]
  obtain ⟨fh, ⟨H, e, hH, hHb⟩, gd, hdl, hb, hl⟩ := hi26_spec fm hm0
  obtain ⟨f0, v0⟩ := h_exact fC hC
  unfold akD
  dsimp only
  generalize hi26 m = mh at *
  generalize C * d64 wD180 = h at *
  have bh : |val mh| ≤ 10002 / 10000 := hb.trans b1
  -- `p`, exact
  obtain ⟨fp, -, -⟩ := rn_mul fh fK bh bK' (by norm_num)
  have hex : OnGrid (val mh * val (d64 AsinPoly.wK)) := by
    rw [mul_comm]
    refine NoFma.onGrid_mul_split vK hH (by norm_num) hHb ?_ ?_
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ 0)).trans ?_
      rw [vK]; norm_num [abs_of_pos]
    · refine le_trans ?_ hl
      refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -61)).trans ?_
      norm_num
  have vp : val (mh * d64 AsinPoly.wK) = val mh * val (d64 AsinPoly.wK) := mul_exact fp hex
  have hp2 : |val (mh * d64 AsinPoly.wK)| ≤ 60 := by rw [vp]; exact (pm bh bK').trans (by norm_num)
  obtain ⟨fs, fe, vse, be⟩ := f2sD f0 fp hp2
    (by rw [v0]; rcases hC with h | h | h <;> rw [h] <;> norm_num)
  rw [v0] at vse be
  have bs : |val (h + mh * d64 AsinPoly.wK)| ≤ 300 := by
    have k1 := abs_add_le (180 * val C) (val (mh * d64 AsinPoly.wK))
    have k2 := abs_sub (180 * val C + val (mh * d64 AsinPoly.wK))
      (val ((h - (h + mh * d64 AsinPoly.wK)) + mh * d64 AsinPoly.wK))
    rw [← vse, add_sub_cancel_right, vse] at k2
    rw [abs_of_nonneg (a := 180 * val C) (by linarith only [hC0.1])] at k1
    linarith only [k1, k2, hC0.2, hp2, be]
  generalize (h - (h + mh * d64 AsinPoly.wK)) + mh * d64 AsinPoly.wK = e1 at *
  generalize h + mh * d64 AsinPoly.wK = s at *
  -- the low sums
  obtain ⟨fd, vd⟩ := sub_ex fm fh gd (hdl.trans (by linarith only [b1]))
  have bd : |val (m - mh)| ≤ 1 := by rw [vd]; exact hdl.trans (by linarith only [b1])
  have bml : |val ml| ≤ 1 := by linarith only [hml, hM1]
  have be1 : |val e1| ≤ 1 := by linarith only [be, hC0.2]
  obtain ⟨f2, e2, b2⟩ := rn_add fd fml bd bml (by norm_num)
  obtain ⟨f4, e4, b4⟩ := ad_ma b f2 fK fe b2 bK' be1 (by norm_num)
  obtain ⟨f6, e6, b6⟩ := ad_ma b fm fg f4 b1 bg b4 (by norm_num)
  have fy := (rn_add fs f6 bs b6 (by norm_num)).1
  rw [vd] at e2
  have hd1 : 0 ≤ ω * (1 / 2 ^ 58) := mul_nonneg hw.ω0 (by norm_num)
  have hd2 : ω * (1 / 2 ^ 58) ≤ 1 / 2 ^ 58 := by linarith only [hw.ω1]
  have key := kernD_real bK.1 bK.2 hC0.1 hm hml hma bg hE (by linarith only [hd2]) (by linarith only [hd1])
    hdl vp vse (by linarith only [be, hC0.1]) e2 e4 e6
  refine ⟨fy, (val s + val (ma b m (geD b w) (ma b ((m - mh) + ml) (d64 AsinPoly.wK) e1))) / 180, ?_, ?_⟩
  · rw [add_val fy]; congr 1; ring
  generalize val (ma b m (geD b w) (ma b ((m - mh) + ml) (d64 AsinPoly.wK) e1)) = r at *
  rw [show (val s + r) / 180 - (val C + M * arcS z) = (val s + r - 180 * (val C + M * arcS z)) / 180 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180), div_le_iff₀ (by norm_num)]
  refine key.trans ?_
  have hMn := abs_nonneg M
  have k : |M| * (1001 / 1000 * (505 / 1000 / 2 ^ 56 + ω * (1 / 2 ^ 58)) + 1816 / 10000 / 2 ^ 56) =
    |M| * (ω * (1001 / 1000 / 2 ^ 58)) + (1001 / 1000 * 505 / 1000 + 1816 / 10000) / 2 ^ 56 * |M| := by ring
  rw [k]
  linarith only [hMn, hC0.2]

end Mathri.Special.ArcDeg.F64
