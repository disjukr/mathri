/-
The kernel of `sinmx` without FMA before its last rounding (`Mathri.Special.Sinmx.F64.nfK`): `X·Z·D(Z)`,
`Z = X²`, within the bound of `nofma_real`, for `2^-330 ≤ |x| ≤ 2`.
-/
module

public import Mathri.Special.Sinmx.F64.Ker
import Mathri.Special.Sinmx.F64.BoundNoFma
import Mathri.Special.Sinmx.F64.Head
import Mathri.Special.Sinmx.F64.Range
import Mathri.F64.EFT
import Mathri.F64.Tight

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

private theorem mul_ex {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hg : OnGrid (val x * val y))
    (h : |val x * val y| ≤ 2 ^ 64) : Fin64 (x * y) ∧ val (x * y) = val x * val y := by
  obtain ⟨f, v⟩ := mul_ok fx fy h; exact ⟨f, v.trans (roundAt_of_onGrid hg)⟩

private theorem cst : (Fin64 (d64 wC1h) ∧ val (d64 wC1h) = ((17895697 : ℤ) : ℝ) * 2 ^ (-31 : ℤ)) ∧
    (Fin64 (d64 wC1l) ∧ |val (d64 wC1l)| ≤ 1 / 2 ^ 24) ∧
    (Fin64 (d64 wM) ∧ val (d64 wM) = 824633720832) ∧
    (Fin64 (d64 wMc) ∧ val (d64 wMc) = 824633720832 - 1365 / 8192) := by
  obtain ⟨f1, v1⟩ := of_decodes qC1h_ok
  obtain ⟨f2, v2⟩ := of_decodes qC1l_ok
  obtain ⟨f3, v3⟩ := of_decodes qM_ok
  obtain ⟨f4, v4⟩ := of_decodes qMc_ok
  refine ⟨⟨f1, ?_⟩, ⟨f2, ?_⟩, ⟨f3, ?_⟩, f4, ?_⟩
  · rw [show val (d64 wC1h) = _ from v1]; unfold qC1h; norm_num
  · rw [show val (d64 wC1l) = _ from v2]; unfold qC1l; norm_num [abs_le]
  · rw [show val (d64 wM) = _ from v3]; unfold qM; norm_num
  · rw [show val (d64 wMc) = _ from v4]; unfold qMc; norm_num

/-- `s = nS zh`, for `zh = M²·2^(2e)`: `C1h·zh` is exact, `s` a multiple of `2^-13` near `C1h·zh - 1/6`. -/
private theorem nS_spec {zh : Binary64} {K g : ℤ} (fzh : Fin64 zh) (vzh : val zh = K * 2 ^ g)
    (hK : |K| < 2 ^ 28) (hg : -1000 ≤ g) (h0 : 0 ≤ val zh) (h4 : val zh ≤ 4) :
    Fin64 (d64 wC1h * zh) ∧ val (d64 wC1h * zh) = val (d64 wC1h) * val zh ∧ Fin64 (nS zh) ∧
      (∃ m : ℤ, val (nS zh) = m * 2 ^ (-13 : ℤ) ∧ |m| < 2 ^ 11) ∧
      |val (d64 wC0h) - val (nS zh) + val (d64 wC1h) * val zh| ≤ 1 / 2 ^ 12 := by
  obtain ⟨⟨f1, v1⟩, -, ⟨f3, v3⟩, ⟨f4, v4⟩⟩ := cst
  have p0 : 0 ≤ val (d64 wC1h) * val zh := by rw [v1]; positivity
  have p1 : val (d64 wC1h) * val zh ≤ 34 / 1000 := by
    rw [v1]; norm_num; linarith only [h4]
  obtain ⟨ft, vt⟩ := mul_ex f1 fzh (by
    rw [v1, vzh]
    refine ⟨17895697 * K, -31 + g, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_add₀ (by norm_num)]; ring
    · rw [abs_mul, show |(17895697 : ℤ)| = 17895697 from rfl]; omega) (by
    rw [abs_of_nonneg p0]; exact p1.trans (by norm_num))
  refine ⟨ft, vt, ?_⟩
  unfold nS
  obtain ⟨tt, htt⟩ : ∃ t : Binary64, d64 wC1h * zh = t := ⟨_, rfl⟩
  rw [htt] at ft vt ⊢
  rw [← vt] at p0 p1 ⊢
  -- the shift
  have w1 : |val tt + val (d64 wMc)| ≤ 2 ^ (40 : ℤ) := by
    rw [v4, abs_le]; norm_num; constructor <;> linarith only [p0, p1]
  obtain ⟨fw, vw⟩ := add_ok ft f4 (w1.trans (by norm_num))
  have ew := rn_half 40 (by norm_num) w1
  rw [← vw, v4] at ew
  norm_num at ew
  obtain ⟨w, hw⟩ : ∃ t : Binary64, tt + d64 wMc = t := ⟨_, rfl⟩
  rw [hw] at fw vw ew ⊢
  have ew' := abs_le.1 ew
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fw) 39 (by
    refine le_trans ?_ (le_abs_self _); norm_num; linarith only [ew'.1, p0])
  norm_num at hn
  have hs : val w - val (d64 wM) = ((n - 6755399441055744 : ℤ) : ℝ) * 2 ^ (-13 : ℤ) := by
    rw [hn, v3]; push_cast; norm_num; ring
  have hsb : |val w - val (d64 wM)| ≤ 167 / 1000 := by
    rw [v3, abs_le]; constructor <;> linarith only [ew'.1, ew'.2, p0, p1]
  have hm : |n - 6755399441055744| < 2 ^ 11 := by
    rw [hs, abs_mul, abs_of_pos (two_zpow_pos _)] at hsb
    have : |((n - 6755399441055744 : ℤ) : ℝ)| < 2 ^ 11 := by
      norm_num at hsb ⊢; linarith only [hsb]
    exact_mod_cast this
  obtain ⟨fs, vs⟩ := sub_ex fw f3 (by
    rw [hs]; exact onGrid_of_int _ _ (hm.trans (by norm_num)) (by norm_num)) (hsb.trans (by norm_num))
  refine ⟨fs, ⟨_, vs.trans hs, hm⟩, ?_⟩
  obtain ⟨-, c0⟩ := of_decodes qC0h_ok
  rw [vs, v3, show val (d64 wC0h) = _ from c0, abs_le]
  unfold qC0h
  push_cast
  constructor <;> linarith only [ew'.1, ew'.2]

/-- The coefficient. -/
private theorem nL_spec {z zh zl : Binary64} {Z : ℝ} {K g : ℤ} (fz : Fin64 z) (hz0 : 0 ≤ val z)
    (hz4 : val z ≤ 4) (fzh : Fin64 zh) (fzl : Fin64 zl) (Z0 : 0 ≤ Z) (Z4 : Z ≤ 4)
    (η2 : η ≤ 1 / 2 ^ 70 * Z) (hz : |val z - Z| ≤ 1 / 2 ^ 53 * |Z| + η) (vzh : val zh = K * 2 ^ g)
    (hK : |K| < 2 ^ 28) (hg : -1000 ≤ g) (h0 : 0 ≤ val zh) (hzh : val zh ≤ Z)
    (hzl' : |Z - val zh| ≤ 1 / 2 ^ 12 * Z) (hzl : |val zl - (Z - val zh)| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 10 * Z)) :
    Fin64 (nL z zh zl) ∧
      |val (nS zh) + val (nL z zh zl) - polyD Z| ≤ 1 / 2 ^ 53 * (Z * Z * (193 / 100000) + 1 / 1000) ∧
      |val (nL z zh zl)| ≤ Z * Z * (202 / 1000000) + 1 / 3000 := by
  obtain ⟨ftt, vtt, fs, ⟨m, vs, hm⟩, hse⟩ := nS_spec fzh vzh hK hg h0 (hzh.trans Z4)
  obtain ⟨⟨f1h, v1h⟩, ⟨f1l, b1l⟩, -, -⟩ := cst
  obtain ⟨fh, a1, a2⟩ := c0h_spec
  obtain ⟨fl, a3⟩ := c0l_spec
  obtain ⟨f1, b1, b2⟩ := c1_spec
  have η1 : η ≤ 1 / 2 ^ 150 := η_le.trans (by norm_num)
  have b1' : |val (d64 wC1)| ≤ 1 / 100 := by rw [abs_of_nonneg b1]; exact b2.trans (by norm_num)
  have bz : |val z| ≤ 4 := by rw [abs_of_nonneg hz0]; exact hz4
  have bzh : |val zh| ≤ Z := by rw [abs_of_nonneg h0]; exact hzh
  have bzl : |val zl| ≤ 1 := by
    have := abs_le_of_sub hzl; norm_num at this hzl' ⊢; linarith only [this, hzl', Z4]
  obtain ⟨-, c0⟩ := of_decodes qC0h_ok
  obtain ⟨-, c0'⟩ := of_decodes qC0l_ok
  obtain ⟨-, c1⟩ := of_decodes qC1_ok
  obtain ⟨-, c1'⟩ := of_decodes qC1h_ok
  obtain ⟨-, c1''⟩ := of_decodes qC1l_ok
  -- `C0h - s`, exact
  have ps := two_zpow_pos (-13)
  have bs : |val (nS zh)| ≤ 1 / 4 := by
    have : |(m : ℝ)| ≤ 2 ^ 11 := by exact_mod_cast hm.le
    rw [vs, abs_mul, abs_of_pos ps]; norm_num at this ⊢; linarith only [this]
  have ha : |val (d64 wC0h)| ≤ 17 / 100 := by rw [abs_le]; constructor <;> linarith only [a1, a2]
  have b3 : |val (d64 wC0h) - val (nS zh)| ≤ 1 / 20 := by
    rw [← vtt] at hse
    have e : 0 ≤ val (d64 wC1h * zh) ∧ val (d64 wC1h * zh) ≤ 34 / 1000 := by
      rw [vtt, v1h]; norm_num; constructor
      · positivity
      · linarith only [hzh, Z4]
    have := abs_le.1 hse
    norm_num at this
    rw [abs_le]; constructor <;> linarith only [e.1, e.2, this.1, this.2]
  obtain ⟨fd, vd⟩ := sub_ex fh fs (by
    have e : val (d64 wC0h) - val (nS zh) = ((-6004799503160661 - m * 2 ^ 42 : ℤ) : ℝ) * 2 ^ (-55 : ℤ) := by
      rw [vs, show val (d64 wC0h) = _ from c0]; unfold qC0h; push_cast; norm_num; ring
    rw [e] at b3 ⊢
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [abs_mul, abs_of_pos (two_zpow_pos _)] at b3
    have : |((-6004799503160661 - m * 2 ^ 42 : ℤ) : ℝ)| < 2 ^ 53 := by
      norm_num at b3 ⊢; linarith only [b3]
    exact_mod_cast this) (b3.trans (by norm_num))
  unfold nL
  -- `e`
  have k1 : |val (d64 wC0h - nS zh) + val (d64 wC1h * zh)| ≤ 1 := by
    rw [vd, vtt]; exact hse.trans (by norm_num)
  obtain ⟨fe, ve⟩ := add_ok fd ftt (k1.trans (by norm_num))
  have ee := err (val (d64 wC0h - nS zh) + val (d64 wC1h * zh))
  rw [← ve, vd, vtt] at ee
  have be : |val (d64 wC0h - nS zh + d64 wC1h * zh)| ≤ 3 := by rw [ve]; exact (rn_bd k1).trans (by norm_num)
  -- `m`
  have bw := pm bz bz
  obtain ⟨fw, vw⟩ := mul_ok fz fz (bw.trans (by norm_num))
  have ew := err (val z * val z)
  rw [← vw] at ew
  have bw' : |val (z * z)| ≤ 33 := by rw [vw]; exact (rn_bd bw).trans (by norm_num)
  obtain ⟨fq, eq⟩ := pQ_err false fz hz0 hz4
  have bq := (abs_le_of_sub eq).trans (show _ ≤ (1 : ℝ) by
    have hQ := polyQ_le hz0 (hz4.trans (by norm_num))
    norm_num; linarith only [hQ])
  have k2 := pm bw' bq
  obtain ⟨fm, vm⟩ := mul_ok fw fq (k2.trans (by norm_num))
  have em := err (val (z * z) * val (pQ false z))
  rw [← vm] at em
  have bm : |val (z * z * pQ false z)| ≤ 67 := by rw [vm]; exact (rn_bd k2).trans (by norm_num)
  -- the small terms
  have k3 := pm b1' bzl
  obtain ⟨g1, w1⟩ := mul_ok f1 fzl (k3.trans (by norm_num))
  have e1 := err (val (d64 wC1) * val zl)
  rw [← w1] at e1
  have d1 : |val (d64 wC1 * zl)| ≤ 2 := by rw [w1]; exact (rn_bd k3).trans (by norm_num)
  have k4 := pm b1l (bzh.trans Z4)
  obtain ⟨g2, w2⟩ := mul_ok f1l fzh (k4.trans (by norm_num))
  have e2 := err (val (d64 wC1l) * val zh)
  rw [← w2] at e2
  have d2 : |val (d64 wC1l * zh)| ≤ 2 := by rw [w2]; exact (rn_bd k4).trans (by norm_num)
  have k5 := (abs_add_le _ _).trans (add_le_add d2 a3)
  obtain ⟨g3, w3⟩ := add_ok g2 fl (k5.trans (by norm_num))
  have e3 := err (val (d64 wC1l * zh) + val (d64 wC0l))
  rw [← w3] at e3
  have d3 : |val (d64 wC1l * zh + d64 wC0l)| ≤ 6 := by rw [w3]; exact (rn_bd k5).trans (by norm_num)
  have k6 := (abs_add_le _ _).trans (add_le_add d1 d3)
  obtain ⟨g4, w4⟩ := add_ok g1 g3 (k6.trans (by norm_num))
  have e4 := err (val (d64 wC1 * zl) + val (d64 wC1l * zh + d64 wC0l))
  rw [← w4] at e4
  have d4 : |val (d64 wC1 * zl + (d64 wC1l * zh + d64 wC0l))| ≤ 17 := by
    rw [w4]; exact (rn_bd k6).trans (by norm_num)
  have k7 := (abs_add_le _ _).trans (add_le_add bm d4)
  obtain ⟨g5, w5⟩ := add_ok fm g4 (k7.trans (by norm_num))
  have e5 := err (val (z * z * pQ false z) + val (d64 wC1 * zl + (d64 wC1l * zh + d64 wC0l)))
  rw [← w5] at e5
  have d5 : |val (z * z * pQ false z + (d64 wC1 * zl + (d64 wC1l * zh + d64 wC0l)))| ≤ 170 := by
    rw [w5]; exact (rn_bd k7).trans (by norm_num)
  have k8 := (abs_add_le _ _).trans (add_le_add be d5)
  obtain ⟨g6, w6⟩ := add_ok fe g5 (k8.trans (by norm_num))
  have e6 := err (val (d64 wC0h - nS zh + d64 wC1h * zh) +
    val (z * z * pQ false z + (d64 wC1 * zl + (d64 wC1l * zh + d64 wC0l))))
  rw [← w6] at e6
  have hc : val (d64 wC1h) + val (d64 wC1l) = val (d64 wC1) := by
    rw [show val (d64 wC1h) = _ from c1', show val (d64 wC1l) = _ from c1'', show val (d64 wC1) = _ from c1]
    exact c1_split
  obtain ⟨r1, r2⟩ := co_nofma Z0 Z4 hz0 η1 η2 a3 b1' b1l hc hz bzh hzl' hzl rfl hse ee ew eq em e1 e2 e3 e4 e5
    e6
  refine ⟨g6, ?_, r2⟩
  rw [show val (d64 wC0h) = _ from c0, show val (d64 wC0l) = _ from c0', show val (d64 wC1) = _ from c1,
    ← polyD_eq] at r1
  exact r1

/-- **The sum**, from the parts. -/
private theorem nC_spec {ch s sl d1 d2 : Binary64} {X Z xh xl z zh zl D : ℝ} (fch : Fin64 ch) (fs : Fin64 s)
    (fsl : Fin64 sl) (f1 : Fin64 d1) (f2 : Fin64 d2) (hZ : Z = X * X) (Z4 : Z ≤ 4)
    (hx : |X| ≤ 2) (η1 : η ≤ 1 / 2 ^ 70) (η3 : η ≤ 1 / 2 ^ 70 * (|X| * Z)) (hX : xh + xl = X) (hxh : |xh| ≤ |X|)
    (hxl : |xl| ≤ 1 / 2 ^ 13 * |X|) (hch : val ch = xh * zh)
    (hz : |z - Z| ≤ 1 / 2 ^ 53 * (Z * (1001 / 1000))) (hzh : |zh| ≤ Z) (hzl' : |Z - zh| ≤ 1 / 2 ^ 12 * Z)
    (hzl : |zl - (Z - zh)| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 10 * Z))
    (hco : |val s + val sl - D| ≤ 1 / 2 ^ 53 * (Z * Z * (193 / 100000) + 1 / 1000))
    (hslb : |val sl| ≤ Z * Z * (202 / 1000000) + 1 / 3000) (hD : |D| ≤ 1 / 4) (hs : |val s| ≤ 1 / 4)
    (hg : OnGrid (val ch * val s)) (b1 : |val d1| ≤ 100) (b2 : |val d2| ≤ 100)
    (hd1 : |val d1 - xh * zl| ≤ 1 / 2 ^ 53 * |xh * zl| + η)
    (hd2 : |val d2 - xl * z| ≤ 1 / 2 ^ 53 * |xl * z| + η) :
    ∃ v : ℝ, Fin64 (nC ch (d1 + d2) s sl) ∧ val (nC ch (d1 + d2) s sl) = Model.roundAt fmt v ∧
      |v - X * (Z * D)| ≤ 1 / 2 ^ 53 * (|X| * Z * (3 / 1000 + Z * (95 / 10000))) := by
  have Z0 : 0 ≤ Z := by rw [hZ]; exact mul_self_nonneg X
  have bch : |val ch| ≤ 8 := by rw [hch]; exact (pm (hxh.trans hx) (hzh.trans Z4)).trans (by norm_num)
  have bsl : |val sl| ≤ 1 := hslb.trans (by
    have := mul_le_mul Z4 Z4 Z0 (by norm_num); norm_num at this ⊢; linarith only [this])
  have k1 := (abs_add_le _ _).trans (add_le_add b1 b2)
  obtain ⟨fd, vd⟩ := add_ok f1 f2 (k1.trans (by norm_num))
  have ed := err (val d1 + val d2)
  rw [← vd] at ed
  have bd : |val (d1 + d2)| ≤ 401 := by rw [vd]; exact (rn_bd k1).trans (by norm_num)
  unfold nC
  obtain ⟨d, hd⟩ : ∃ t : Binary64, d1 + d2 = t := ⟨_, rfl⟩
  rw [hd] at fd ed bd ⊢
  have k2 := pm bch hs
  obtain ⟨fp, vp⟩ := mul_ex fch fs hg (k2.trans (by norm_num))
  have k3 := pm bch bsl
  obtain ⟨g1, w1⟩ := mul_ok fch fsl (k3.trans (by norm_num))
  have e1 := err (val ch * val sl)
  rw [← w1] at e1
  have c1 : |val (ch * sl)| ≤ 17 := by rw [w1]; exact (rn_bd k3).trans (by norm_num)
  have k4 := (abs_add_le _ _).trans (add_le_add hs bsl)
  obtain ⟨g2, w2⟩ := add_ok fs fsl (k4.trans (by norm_num))
  have e2 := err (val s + val sl)
  rw [← w2] at e2
  have c2 : |val (s + sl)| ≤ 4 := by rw [w2]; exact (rn_bd k4).trans (by norm_num)
  have k5 := pm bd c2
  obtain ⟨g3, w3⟩ := mul_ok fd g2 (k5.trans (by norm_num))
  have e3 := err (val d * val (s + sl))
  rw [← w3] at e3
  have c3 : |val (d * (s + sl))| ≤ 3300 := by rw [w3]; exact (rn_bd k5).trans (by norm_num)
  have k6 := (abs_add_le _ _).trans (add_le_add c1 c3)
  obtain ⟨g4, w4⟩ := add_ok g1 g3 (k6.trans (by norm_num))
  have e4 := err (val (ch * sl) + val (d * (s + sl)))
  rw [← w4] at e4
  have c4 : |val (ch * sl + d * (s + sl))| ≤ 7000 := by rw [w4]; exact (rn_bd k6).trans (by norm_num)
  have k7 : |val (ch * s) + val (ch * sl + d * (s + sl))| ≤ 8000 := by
    rw [vp]; exact (abs_add_le _ _).trans ((add_le_add k2 c4).trans (by norm_num))
  obtain ⟨g5, w5⟩ := add_ok fp g4 (k7.trans (by norm_num))
  refine ⟨_, g5, w5, ?_⟩
  rw [vp]
  exact nofma_real hZ Z4 η1 η3 hX hxh hxl hch hz hzh hzl' hzl hco hslb hD hd1 hd2 ed e2 e1 e3 e4

/-- **The kernel without FMA**, before the last rounding. -/
theorem nfK_spec {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-330 : ℤ) ≤ |val x|) (h2 : |val x| ≤ 2) :
    ∃ v : ℝ, Fin64 (nfK x) ∧ val (nfK x) = Model.roundAt fmt v ∧
      |v - val x * (val x * val x * polyD (val x * val x))| ≤
        1 / 2 ^ 53 * (|val x| * (val x * val x) * (3 / 1000 + val x * val x * (95 / 10000))) := by
  obtain ⟨Z1, Z4, η1, η2, η3⟩ := sizes h1 h2
  obtain ⟨fh, ⟨M, e, vh, hM⟩, gl, hl, hh⟩ := hi39_spec fx ((zp (by norm_num)).trans h1)
  unfold nfK
  obtain ⟨xh, hxh⟩ : ∃ t : Binary64, hi x 39 = t := ⟨_, rfl⟩
  rw [hxh] at fh vh gl hl hh ⊢
  have x0 := abs_nonneg (val x)
  have Z0 := mul_self_nonneg (val x)
  have eZ : val x * val x = |val x| * |val x| := (abs_mul_abs_self _).symm
  -- the exponent of `xh`
  have he : -345 ≤ e := by
    have a : (2 : ℝ) ^ (-331 : ℤ) ≤ |val xh| := by
      have k := abs_sub_abs_le_abs_sub (val x) (val xh)
      have k2 : (2 : ℝ) ^ (-330 : ℤ) = 2 * 2 ^ (-331 : ℤ) := by
        rw [← zpow_one_add₀ (by norm_num)]; norm_num
      have k3 := two_zpow_pos (-331)
      norm_num at hl
      rw [k2] at h1
      generalize (2 : ℝ) ^ (-331 : ℤ) = q at *
      linarith only [k, hl, h1, k3]
    rw [vh, abs_mul, abs_of_pos (two_zpow_pos e)] at a
    have hM' : |(M : ℝ)| < 2 ^ 14 := by exact_mod_cast hM
    have b := a.trans_lt (mul_lt_mul_of_pos_right hM' (two_zpow_pos e))
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at b
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 b
    push_cast at this; omega
  -- `zh`, `ch`
  have hM2 : |M * M| < 2 ^ 28 := by
    rw [abs_mul]
    calc |M| * |M| < 2 ^ 14 * 2 ^ 14 := mul_lt_mul'' hM hM (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 28 := by norm_num
  have hM3 : |M * (M * M)| < 2 ^ 42 := by
    rw [abs_mul]
    calc |M| * |M * M| < 2 ^ 14 * 2 ^ 28 := mul_lt_mul'' hM hM2 (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 42 := by norm_num
  have ezh : val xh * val xh = ((M * M : ℤ) : ℝ) * 2 ^ (e + e) := by
    rw [vh, zpow_add₀ (by norm_num)]; push_cast; ring
  have hx2 := hh.trans h2
  obtain ⟨fzh, vzh⟩ := mul_ex fh fh (by
    rw [ezh]; exact onGrid_of_int _ _ (hM2.trans (by norm_num)) (by omega)) ((pm hx2 hx2).trans (by norm_num))
  have zh0 : 0 ≤ val (xh * xh) := by rw [vzh]; exact mul_self_nonneg _
  have zhZ : val (xh * xh) ≤ val x * val x := by
    rw [vzh, eZ, ← abs_mul_abs_self (val xh)]; exact mul_self_le_mul_self (abs_nonneg _) hh
  have ech : val xh * val (xh * xh) = ((M * (M * M) : ℤ) : ℝ) * 2 ^ (e + (e + e)) := by
    rw [vzh, vh, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; push_cast; ring
  have bzh : |val (xh * xh)| ≤ val x * val x := by rw [abs_of_nonneg zh0]; exact zhZ
  obtain ⟨fch, vch⟩ := mul_ex fh fzh (by
    rw [ech]; exact onGrid_of_int _ _ (hM3.trans (by norm_num)) (by omega))
    ((pm hx2 (bzh.trans Z4)).trans (by norm_num))
  -- `xl`, `zl`
  have hl2 : |val x - val xh| ≤ 1 := hl.trans (by norm_num; linarith only [h2])
  obtain ⟨fl, vl⟩ := sub_ex fx fh gl (hl2.trans (by norm_num))
  have k1 := (abs_add_le _ _).trans (add_le_add h2 hx2)
  obtain ⟨fa, va⟩ := add_ok fx fh (k1.trans (by norm_num))
  have ea := err (val x + val xh)
  rw [← va] at ea
  have ba : |val (x + xh)| ≤ 9 := by rw [va]; exact (rn_bd k1).trans (by norm_num)
  rw [← vl] at hl hl2
  have k2 := pm hl2 ba
  obtain ⟨fzl, vzl⟩ := mul_ok fl fa (k2.trans (by norm_num))
  have ezl := err (val (x - xh) * val (x + xh))
  rw [← vzl] at ezl
  have bzl : |val ((x - xh) * (x + xh))| ≤ 19 := by rw [vzl]; exact (rn_bd k2).trans (by norm_num)
  have eZl : val x * val x - val (xh * xh) = val (x - xh) * (val x + val xh) := by rw [vzh, vl]; ring
  have k3 : |val x + val xh| ≤ 2 * |val x| := by
    have := abs_add_le (val x) (val xh); linarith only [this, hh]
  have hzl' : |val x * val x - val (xh * xh)| ≤ 1 / 2 ^ 12 * (val x * val x) := by
    rw [eZl]; refine (pm hl k3).trans (le_of_eq ?_); rw [eZ]; ring
  have hzl : |val ((x - xh) * (x + xh)) - (val x * val x - val (xh * xh))| ≤
      1 / 2 ^ 53 * (1 / 2 ^ 10 * (val x * val x)) := by
    rw [eZl]
    have c1 : |val (x + xh) - (val x + val xh)| ≤ 1 / 2 ^ 53 * (2 * |val x|) + η := by linarith only [ea, k3]
    have c2 : |val (x + xh) - (val x + val xh)| ≤ 1 / 2 ^ 53 * (21 / 10 * |val x|) := by
      have : η ≤ 1 / 2 ^ 70 * |val x| := by
        have := mul_le_mul_of_nonneg_left h2 x0
        rw [eZ] at η2
        have q : (2 : ℝ) ^ (-1005 : ℤ) ≤ |val x| := (zp (by norm_num)).trans h1
        have r := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 70)
        refine le_trans ?_ r
        rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zp (by norm_num)
      linarith only [c1, this, x0]
    have c3 := pm hl c2
    have c4 : |val (x - xh) * val (x + xh)| ≤ 1 / 2 ^ 13 * |val x| * (201 / 100 * |val x|) :=
      pm hl (by have := abs_le_of_sub c2; linarith only [this, k3, x0])
    rw [show val ((x - xh) * (x + xh)) - val (x - xh) * (val x + val xh) =
      (val ((x - xh) * (x + xh)) - val (x - xh) * val (x + xh)) +
        val (x - xh) * (val (x + xh) - (val x + val xh)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [eZ] at η2 ⊢
    have x2 := mul_nonneg x0 x0
    linarith only [ezl, c3, c4, η2, x2]
  -- `z`
  have bZ : |val x * val x| ≤ 4 := by rw [abs_of_nonneg Z0]; exact Z4
  obtain ⟨fz, vz⟩ := mul_ok fx fx (bZ.trans (by norm_num))
  have ez := err (val x * val x)
  rw [← vz] at ez
  have hz4 : val (x * x) ≤ 4 := by
    rw [vz]; exact rn_le (by simpa using onGrid_int 4 (by norm_num)) Z4
  have hz0 : 0 ≤ val (x * x) := by rw [vz]; exact rn_ge onGrid_zero Z0
  have ez' : |val (x * x) - val x * val x| ≤ 1 / 2 ^ 53 * (val x * val x * (1001 / 1000)) := by
    rw [abs_of_nonneg Z0] at ez; linarith only [ez, η2, Z0]
  -- the coefficient
  have vzh' := vzh.trans ezh
  obtain ⟨-, -, fs, ⟨m, vs, hm⟩, -⟩ := nS_spec fzh vzh' hM2 (by omega) zh0 (zhZ.trans Z4)
  obtain ⟨fsl, r1, r2⟩ := nL_spec fz hz0 hz4 fzh fzl Z0 Z4 η2 ez vzh' hM2 (by omega) zh0 zhZ hzl' hzl
  have bs : |val (nS (xh * xh))| ≤ 1 / 4 := by
    have : |(m : ℝ)| ≤ 2 ^ 11 := by exact_mod_cast hm.le
    rw [vs, abs_mul, abs_of_pos (two_zpow_pos _)]; norm_num at this ⊢; linarith only [this]
  have hD : |polyD (val x * val x)| ≤ 1 / 4 := by
    have q := abs_le.1 (polyQ_le Z0 (Z4.trans (by norm_num)))
    have w0 := mul_nonneg Z0 Z0
    have q1 := mul_le_mul_of_nonneg_left q.2 w0
    have q2 := mul_le_mul_of_nonneg_left q.1 w0
    have q3 := mul_le_mul Z4 Z4 Z0 (by norm_num)
    rw [polyD_eq]
    unfold qC0h qC0l qC1; push_cast
    rw [abs_le]; constructor <;> linarith only [q1, q2, q3, Z0, Z4]
  -- `d`
  have k4 := pm hx2 bzl
  obtain ⟨g1, w1⟩ := mul_ok fh fzl (k4.trans (by norm_num))
  have e1 := err (val xh * val ((x - xh) * (x + xh)))
  rw [← w1] at e1
  have k5 := pm hl2 (show |val (x * x)| ≤ 4 by rw [abs_of_nonneg hz0]; exact hz4)
  obtain ⟨g2, w2⟩ := mul_ok fl fz (k5.trans (by norm_num))
  have e2 := err (val (x - xh) * val (x * x))
  rw [← w2] at e2
  unfold nfA
  exact nC_spec fch fs fsl g1 g2 rfl Z4 h2 (η1.trans (by norm_num)) η3 (by rw [vl]; ring) hh hl vch ez' bzh hzl'
    hzl r1 r2 hD bs (by
      rw [vch, ech, vs]
      refine ⟨M * (M * M) * m, e + (e + e) + -13, ?_, ?_, by omega⟩
      · rw [zpow_add₀ (by norm_num) (e + (e + e))]; push_cast; ring
      · rw [abs_mul]
        calc |M * (M * M)| * |m| < 2 ^ 42 * 2 ^ 11 := mul_lt_mul'' hM3 hm (abs_nonneg _) (abs_nonneg _)
          _ = 2 ^ 53 := by norm_num)
    (by rw [w1]; exact (rn_bd k4).trans (by norm_num)) (by rw [w2]; exact (rn_bd k5).trans (by norm_num)) e1 e2

end Mathri.Special.Sinmx.F64
