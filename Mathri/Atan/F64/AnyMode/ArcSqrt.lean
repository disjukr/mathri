/-
**The square root of the reduction of `asin` and `acos` in every rounding mode**: `ar_w`, the
double-double `wh + wl` of `1 - a²`, and `ar_sqrt`, that of its square root.
-/
module

public import Mathri.Atan.F64.AnyMode.ArcFn
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

theorem ar_tiny {X : ℝ} (h : 1 / 2 ^ 120 ≤ X) : (1 : ℝ) / 2 ^ 1000 ≤ X / 2 ^ 500 := by
  have := div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 500 by positivity)
  refine le_trans ?_ this
  norm_num

/-- A value within one rounding of `z`, as `z` times a factor near `1`. -/
theorem ar_rel {x z : ℝ} (hz : 1 / 2 ^ 120 ≤ |z|)
    (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000) : |x - z| ≤ |z| / 2 ^ 52 * (101 / 100) := by
  have t := ar_tiny hz
  have : |z| / 2 ^ 500 ≤ |z| / 2 ^ 52 * (1 / 100) := by
    have p := abs_nonneg z
    linarith only [p]
  linarith only [h, t, this]

/-- **`1 - a²`**: with `z - y² = W` and `z/2 ≤ W ≤ 2z` between two binary64, `wh + wl` within
`2^-101` of `W`, relatively. -/
theorem ar_w (m : Mode) {y z : Binary64} (fy : Fin64 y) (fz : Fin64 z) {W g1 g2 : ℝ}
    (hW : val z - val y * val y = W) (G1 : OnGrid g1) (G2 : OnGrid g2) (h1 : g1 ≤ W) (h2 : W ≤ g2)
    (z1 : val z ≤ 2 * g1) (z2 : g2 ≤ 2 * val z) (W0 : 1 / 2 ^ 60 ≤ W) (W1 : W ≤ 1)
    (zb : |val z| ≤ 2) :
    let wh := ExecFloat.Binary.fma (-y) y z m
    let wl := ExecFloat.Binary.fma (-y) y (ExecFloat.Binary.sub z wh m) m
    Fin64 wh ∧ Fin64 wl ∧ |val wh - W| ≤ W / 2 ^ 51 ∧ |val wh + val wl - W| ≤ W / 2 ^ 101 ∧
      |val wl| ≤ W / 2 ^ 50 := by
  intro wh wl
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have vn : val (-y) * val y + val z = W := by rw [val_neg fy, ← hW]; ring
  have r1 : |val (-y) * val y + val z| ≤ 2 ^ (1023 : ℤ) := by
    rw [vn, abs_of_pos Wp]; linarith only [W1, big]
  obtain ⟨fwh, vwh⟩ := fmaM_val m (neg_fin fy) fy fz r1
  rw [vn] at vwh
  have btw := roundAtM_between m G1 G2 (z := W) h1 h2
  rw [← vwh] at btw
  have ew := am_weaken (roundAtM_err m W)
  rw [← vwh, abs_of_pos Wp] at ew
  have tW : (1 : ℝ) / 2 ^ 1000 ≤ W / 2 ^ 500 := ar_tiny (le_trans (by norm_num) W0)
  have ew' : |val wh - W| ≤ W / 2 ^ 51 := by linarith only [ew, tW, Wp]
  have gs : OnGrid (val z - val wh) := by
    have s := sterbenz (onGrid_val fz) (onGrid_val fwh) (by linarith only [btw.1, z1])
      (by linarith only [btw.2, z2])
    rw [← s]
    exact onGrid_roundAtM .nearest _
  have bwh : |val wh| ≤ 2 := by
    have := abs_le.1 ew'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, W1, Wp]
  obtain ⟨fs, vs⟩ := subM_exact m fz fwh
    (((abs_sub _ _).trans (add_le_add zb bwh)).trans (le_trans (by norm_num) big)) gs
  have vn2 : val (-y) * val y + val (ExecFloat.Binary.sub z wh m) = W - val wh := by
    rw [val_neg fy, vs, ← hW]; ring
  have dW : |W - val wh| ≤ W / 2 ^ 51 := by rwa [abs_sub_comm]
  have r2 : |val (-y) * val y + val (ExecFloat.Binary.sub z wh m)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vn2]; exact dW.trans (by linarith only [W1, big, Wp])
  obtain ⟨fwl, vwl⟩ := fmaM_val m (neg_fin fy) fy fs r2
  rw [vn2] at vwl
  have el := am_weaken (roundAtM_err m (W - val wh))
  rw [← vwl] at el
  have el' : |val wl - (W - val wh)| ≤ W / 2 ^ 102 := by linarith only [el, dW, tW, Wp]
  refine ⟨fwh, fwl, ew', ?_, ?_⟩
  · rw [show val wh + val wl - W = val wl - (W - val wh) by ring]
    exact el'.trans (by linarith only [Wp])
  · have := abs_sub_abs_le_abs_sub (val wl) (W - val wh)
    linarith only [this, el', dW, Wp]

/-- **The square root**: `sh + sl` within `2^-95` of `S = √W`, relatively, and `ish` within
`2^-49` of `1/S`. -/
theorem ar_sqrt (m : Mode) {wh wl : Binary64} (fwh : Fin64 wh) (fwl : Fin64 wl) {S : ℝ}
    (S0 : 1 / 2 ^ 30 ≤ S) (S1 : S ≤ 1) (hw : |val wh - S * S| ≤ S * S / 2 ^ 51)
    (hwl : |val wh + val wl - S * S| ≤ S * S / 2 ^ 101) (bwl : |val wl| ≤ S * S / 2 ^ 50) :
    let sh := ExecFloat.Binary.sqrt wh m
    let ish := ExecFloat.Binary.mul sh (ExecFloat.Binary.div (d64 wOne64) wh m) m
    let sl := ExecFloat.Binary.mul
      (ExecFloat.Binary.add (ExecFloat.Binary.fma (-sh) sh wh m) wl m)
      (ExecFloat.Binary.mul (d64 wArHalf) ish m) m
    Fin64 sh ∧ Fin64 ish ∧ Fin64 sl ∧ |val sh - S| ≤ S / 2 ^ 50 ∧
      |val ish * S - 1| ≤ 1 / 2 ^ 49 * (90 / 100) ∧
      |val sh + val sl - S| ≤ S / 2 ^ 95 ∧ |val sl| ≤ S / 2 ^ 47 := by
  intro sh ish sl
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S0
  obtain ⟨W, hW⟩ : ∃ W, W = S * S := ⟨_, rfl⟩
  rw [← hW] at hw hwl bwl
  have Wp : 0 < W := by rw [hW]; exact mul_pos Sp Sp
  have W0 : 1 / 2 ^ 60 ≤ W := by
    rw [hW]
    have := mul_le_mul S0 S0 (by positivity) Sp.le
    linarith only [this]
  have W1 : W ≤ 1 := by rw [hW]; exact (mul_le_mul S1 S1 Sp.le zero_le_one).trans (mul_one 1).le
  have wha := abs_le.1 hw
  have whp : 0 < val wh := by linarith only [wha.1, Wp]
  -- `sh`
  obtain ⟨fsh, esh'⟩ := sqrtM_err m fwh whp.le
  have esh := am_weaken esh'
  change Fin64 sh at fsh
  change |val sh - _| ≤ _ at esh
  obtain ⟨T, hT⟩ : ∃ T, T = √(val wh) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact Real.sqrt_nonneg _
  have TT : T * T = val wh := by rw [hT]; exact Real.mul_self_sqrt whp.le
  rw [← hT, abs_of_nonneg T0] at esh
  have TS : |T - S| ≤ S / 2 ^ 51 := by
    have e : (T - S) * (T + S) = val wh - W := by rw [hW, ← TT]; ring
    have p : 0 < T + S := by linarith only [T0, Sp]
    have h : |T - S| * (T + S) ≤ S / 2 ^ 51 * (T + S) := by
      rw [← abs_of_pos p, ← abs_mul, e, abs_of_pos p]
      refine hw.trans ?_
      rw [hW]
      have := mul_nonneg Sp.le T0
      linarith only [this]
    exact le_of_mul_le_mul_right h p
  have ta := abs_le.1 TS
  have Tb : |T| ≤ S * (101 / 100) := by
    rw [abs_of_nonneg T0]; linarith only [ta.2, Sp]
  have Tlo : S * (99 / 100) ≤ T := by linarith only [ta.1, Sp]
  have Tp : 0 < T := lt_of_lt_of_le (mul_pos Sp (by norm_num)) Tlo
  have esh2 : |val sh - T| ≤ T / 2 ^ 52 * (101 / 100) := by
    have h := ar_rel (x := val sh) (z := T)
      (by rw [abs_of_pos Tp]; linarith only [Tlo, S0]) (by rwa [abs_of_pos Tp])
    rwa [abs_of_pos Tp] at h
  have shS : |val sh - S| ≤ S / 2 ^ 50 := by
    have := abs_sub_le (val sh) T S
    have t : T ≤ S * (101 / 100) := (le_abs_self _).trans Tb
    linarith only [this, esh2, TS, t, Sp]
  have sha := abs_le.1 shS
  have shp : 0 < val sh := by linarith only [sha.1, Sp]
  have bsh : |val sh| ≤ 2 := by
    rw [abs_of_pos shp]; linarith only [sha.2, S1, Sp]
  -- `ish`
  obtain ⟨f1, v1⟩ := wOne64_spec
  have iw : 1 / val wh ≤ 2 ^ 61 := by
    rw [div_le_iff₀ whp]
    linarith only [wha.1, W0, Wp]
  have big : (2 : ℝ) ^ 70 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have iwp : 0 < 1 / val wh := by positivity
  obtain ⟨fiv, eiv'⟩ := divM_err m f1 fwh whp.ne' (by
    rw [v1, abs_of_pos iwp]; exact iw.trans (le_trans (by norm_num) big))
  have eiv := am_weaken eiv'
  rw [v1] at eiv
  have iw1 : 1 / 2 ≤ 1 / val wh := by
    rw [div_le_div_iff₀ (by norm_num) whp]; linarith only [wha.2, W1, Wp]
  have eiv2 := ar_rel (x := val (ExecFloat.Binary.div (d64 wOne64) wh m)) (z := 1 / val wh)
    (by rw [abs_of_pos iwp]; exact le_trans (by norm_num) iw1) eiv
  rw [abs_of_pos iwp] at eiv2
  generalize hiv : ExecFloat.Binary.div (d64 wOne64) wh m = iv at *
  have eiv3 : |val iv * val wh - 1| ≤ 1 / 2 ^ 52 * (101 / 100) := by
    have e : val iv * val wh - 1 = (val iv - 1 / val wh) * val wh := by field_simp
    rw [e, abs_mul, abs_of_pos whp]
    refine (mul_le_mul_of_nonneg_right eiv2 whp.le).trans (le_of_eq ?_)
    field_simp
  have biv : |val iv| ≤ 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (val iv) (1 / val wh)
    rw [abs_of_pos iwp] at this
    linarith only [this, eiv2, iw, iwp]
  have eish' : ish = ExecFloat.Binary.mul sh iv m := by simp only [ish, hiv]
  obtain ⟨fish, eish, -⟩ := am_mulM m fsh fiv bsh biv (by norm_num)
  rw [← eish'] at fish eish
  have wiv : val wh * val iv ≤ 2 := by
    have := (abs_le.1 eiv3).2; linarith only [this]
  have wiv0 : 1 / 2 ≤ val wh * val iv := by
    have := (abs_le.1 eiv3).1; linarith only [this]
  have ivp : 0 < val iv := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) wiv0) whp.le
  have piv : 1 / 2 ^ 120 ≤ |val sh * val iv| := by
    rw [abs_of_pos (mul_pos shp ivp)]
    have h4 : 1 / 4 ≤ val iv := by
      have wh2 : val wh ≤ 2 := by linarith only [wha.2, W1, Wp]
      have := mul_le_mul_of_nonneg_right wh2 ivp.le
      linarith only [this, wiv0]
    have s4 : 1 / 2 ^ 31 ≤ val sh := by linarith only [sha.1, S0, Sp]
    have := mul_le_mul s4 h4 (by norm_num) shp.le
    linarith only [this]
  have eish2 := ar_rel piv eish
  -- `ish` against `1/S`
  have shivS : |val sh * val iv * S - 1| ≤ 1 / 2 ^ 49 * (75 / 100) := by
    have e : val sh * val iv * S - 1 =
        (val iv * val wh - 1) * (val sh * S / val wh) + (val sh * S - val wh) / val wh := by
      field_simp; ring
    have num : |val sh * S - val wh| ≤ W / 2 ^ 49 * (6 / 10) := by
      have e2 : val sh * S - val wh = (val sh - T) * S - T * (T - S) := by rw [← TT]; ring
      have t1 := am_mul esh2 (abs_of_pos Sp).le
      have t2 := am_mul Tb TS
      have t3 := abs_sub ((val sh - T) * S) (T * (T - S))
      have t : T ≤ S * (101 / 100) := (le_abs_self _).trans Tb
      have t4 := mul_le_mul_of_nonneg_right t Sp.le
      rw [e2, hW]
      have := mul_nonneg Sp.le Sp.le
      linarith only [t1, t2, t3, t4, this]
    have q1 : |(val sh * S - val wh) / val wh| ≤ 1 / 2 ^ 49 * (61 / 100) := by
      rw [abs_div, abs_of_pos whp, div_le_iff₀ whp]
      linarith only [num, wha.1, Wp]
    have q2 : |val sh * S / val wh| ≤ 101 / 100 := by
      have d : val sh * S / val wh = 1 + (val sh * S - val wh) / val wh := by field_simp; ring
      rw [d]
      have := abs_add_le (1 : ℝ) ((val sh * S - val wh) / val wh)
      rw [abs_one] at this
      linarith only [this, q1]
    have t1 := am_mul eiv3 q2
    have t2 := abs_add_le ((val iv * val wh - 1) * (val sh * S / val wh))
      ((val sh * S - val wh) / val wh)
    rw [e]
    linarith only [t1, t2, q1]
  have ishS : |val ish * S - 1| ≤ 1 / 2 ^ 49 * (90 / 100) := by
    have e : val ish * S - 1 = (val ish - val sh * val iv) * S + (val sh * val iv * S - 1) := by
      ring
    have shiv : |val sh * val iv * S| ≤ 101 / 100 := by
      have := abs_sub_abs_le_abs_sub (val sh * val iv * S) 1
      rw [abs_one] at this
      linarith only [this, shivS]
    have t1 := am_mul eish2 (abs_of_pos Sp).le
    have t2 : |val sh * val iv| / 2 ^ 52 * (101 / 100) * S ≤ 1 / 2 ^ 52 * (103 / 100) := by
      have e3 : |val sh * val iv| * S = |val sh * val iv * S| := by
        rw [abs_mul _ S, abs_of_pos Sp]
      linarith only [e3, shiv]
    have t3 := abs_add_le ((val ish - val sh * val iv) * S) (val sh * val iv * S - 1)
    rw [e]
    linarith only [t1, t2, t3, shivS]
  have isa := abs_le.1 ishS
  have ishSl : 1 / 2 ≤ val ish * S := by linarith only [isa.1]
  have ishp : 0 < val ish := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) ishSl) Sp.le
  have bish : |val ish| ≤ 2 ^ 31 := by
    rw [abs_of_pos ishp]
    have := mul_le_mul_of_nonneg_left S0 ishp.le
    linarith only [this, isa.2]
  -- the remainder of the square root
  have nsh := neg_fin fsh
  have bnsh : |val (-sh)| ≤ 2 := by rw [val_neg fsh, abs_neg]; exact bsh
  have bwh : |val wh| ≤ 2 := by rw [abs_of_pos whp]; linarith only [wha.2, W1, Wp]
  have rsq : |W - val sh * val sh| ≤ W / 2 ^ 48 := by
    rw [show W - val sh * val sh = -((val sh - S) * (val sh + S)) by rw [hW]; ring, abs_neg]
    have p : |val sh + S| ≤ S * (201 / 100) := by
      rw [abs_of_pos (by linarith only [shp, Sp])]
      linarith only [sha.2, Sp]
    have := am_mul shS p
    rw [hW]
    have z := mul_nonneg Sp.le Sp.le
    linarith only [this, z]
  have vr : val (-sh) * val sh + val wh = val wh - val sh * val sh := by
    rw [val_neg fsh]; ring
  have r1b : |val wh - val sh * val sh| ≤ W / 2 ^ 47 := by
    have := abs_sub_le (val wh) W (val sh * val sh)
    linarith only [this, hw, rsq, Wp]
  obtain ⟨fr1, er1, -⟩ := am_fmaM m nsh fsh fwh bnsh bsh bwh (by norm_num)
  rw [vr] at er1
  have tW : (1 : ℝ) / 2 ^ 1000 ≤ W / 2 ^ 500 := ar_tiny (le_trans (by norm_num) W0)
  generalize hr1 : ExecFloat.Binary.fma (-sh) sh wh m = r1 at *
  have er1' : |val r1 - (val wh - val sh * val sh)| ≤ W / 2 ^ 98 := by
    linarith only [er1, r1b, tW, Wp]
  have br1 : |val r1| ≤ W / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (val r1) (val wh - val sh * val sh)
    linarith only [this, er1', r1b, Wp]
  have br1' : |val r1| ≤ 1 := br1.trans (by linarith only [W1])
  have bwl' : |val wl| ≤ 1 := bwl.trans (by linarith only [W1])
  obtain ⟨fr2, er2, -⟩ := am_addM m fr1 fwl br1' bwl' (by norm_num)
  have s12 : |val r1 + val wl| ≤ W / 2 ^ 45 :=
    ((abs_add_le _ _).trans (add_le_add br1 bwl)).trans (by linarith only [Wp])
  generalize hr2 : ExecFloat.Binary.add r1 wl m = r2 at *
  -- `r2` against `W - sh²`
  have er2' : |val r2 - (W - val sh * val sh)| ≤ W / 2 ^ 96 * (14 / 10) := by
    have d : |val r2 - (val r1 + val wl)| ≤ W / 2 ^ 96 := by linarith only [er2, s12, tW, Wp]
    have e : val r2 - (W - val sh * val sh) =
        (val r2 - (val r1 + val wl)) + (val r1 - (val wh - val sh * val sh)) +
          (val wh + val wl - W) := by ring
    have t1 := abs_add_le (val r2 - (val r1 + val wl) + (val r1 - (val wh - val sh * val sh)))
      (val wh + val wl - W)
    have t2 := abs_add_le (val r2 - (val r1 + val wl)) (val r1 - (val wh - val sh * val sh))
    rw [e]
    linarith only [t1, t2, d, er1', hwl, Wp]
  have br2 : |val r2| ≤ W / 2 ^ 47 := by
    have := abs_sub_abs_le_abs_sub (val r2) (W - val sh * val sh)
    linarith only [this, er2', rsq, Wp]
  -- `half`
  obtain ⟨fh, vh⟩ : Fin64 (d64 wArHalf) ∧ val (d64 wArHalf) = 1 / 2 := by
    have := of_decodes (w := wArHalf) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have bh : |val (d64 wArHalf)| ≤ 1 := by rw [vh]; norm_num [abs_of_nonneg]
  obtain ⟨fhi, ehi, -⟩ := am_mulM m fh fish bh bish (by norm_num)
  rw [vh] at ehi
  generalize hhi : ExecFloat.Binary.mul (d64 wArHalf) ish m = hi at *
  have ehi2 := ar_rel (x := val hi) (z := 1 / 2 * val ish) (by
    rw [abs_of_pos (mul_pos (by norm_num) ishp)]
    have h4 : 1 / 2 ≤ val ish := by
      have := mul_le_mul_of_nonneg_left S1 ishp.le
      linarith only [this, ishSl]
    linarith only [h4]) ehi
  rw [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ishp)] at ehi2
  have hiS : |val hi * (2 * S) - 1| ≤ 1 / 2 ^ 48 * (7 / 10) := by
    have e : val hi * (2 * S) - 1 =
        (val hi - 1 / 2 * val ish) * (2 * S) + (val ish * S - 1) := by ring
    have t1 := am_mul ehi2 (abs_of_pos (mul_pos two_pos Sp)).le
    have t2 := abs_add_le ((val hi - 1 / 2 * val ish) * (2 * S)) (val ish * S - 1)
    rw [e]
    linarith only [t1, t2, ishS, isa.2]
  have hia := abs_le.1 hiS
  have hip : 0 < val hi :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith only [hia.1])) (by linarith only [Sp] : (0 : ℝ) ≤ 2 * S)
  have bhi : |val hi| ≤ 2 ^ 31 := by
    rw [abs_of_pos hip]
    have := mul_le_mul_of_nonneg_left S0 hip.le
    linarith only [this, hia.2]
  have br2' : |val r2| ≤ 1 := br2.trans (by linarith only [W1])
  obtain ⟨fsl, esl, -⟩ := am_mulM m fr2 fhi br2' bhi (by norm_num)
  have esl' : sl = ExecFloat.Binary.mul r2 hi m := by simp only [sl, hr1, hr2, hhi]
  rw [← esl'] at fsl esl
  -- `sl` against `S - sh`
  have prod : |val r2 * val hi| ≤ S / 2 ^ 47 * (6 / 10) := by
    have h1 : |val hi| ≤ 51 / 100 / S := by
      rw [abs_of_pos hip, le_div_iff₀ Sp]
      linarith only [hia.2]
    have := am_mul br2 h1
    have e : W / 2 ^ 47 * (51 / 100 / S) = 51 / 100 * S / 2 ^ 47 := by rw [hW]; field_simp
    linarith only [this, e, Sp]
  have tS : (1 : ℝ) / 2 ^ 1000 ≤ S / 2 ^ 500 := ar_tiny (le_trans (by norm_num) S0)
  have esl2 : |val sl - val r2 * val hi| ≤ S / 2 ^ 99 := by linarith only [esl, prod, tS, Sp]
  have bsl : |val sl| ≤ S / 2 ^ 47 * (7 / 10) := by
    have := abs_sub_abs_le_abs_sub (val sl) (val r2 * val hi)
    linarith only [this, esl2, prod, Sp]
  refine ⟨fsh, fish, fsl, shS, ishS, ?_, bsl.trans (by linarith only [Sp])⟩
  -- the error of `sh + sl`
  have p0 : 0 < val sh + S := by linarith only [shp, Sp]
  have eS : S - val sh = (W - val sh * val sh) / (val sh + S) := by
    rw [hW, eq_div_iff p0.ne']; ring
  have k1 : |(W - val sh * val sh) * val hi - (S - val sh)| ≤ S / 2 ^ 96 := by
    have e : (W - val sh * val sh) * val hi - (S - val sh) =
        (S - val sh) * ((val hi * (2 * S) - 1) + val hi * (val sh - S)) := by
      have : W - val sh * val sh = (S - val sh) * (val sh + S) := by rw [hW]; ring
      rw [this]; ring
    have t1 := am_mul (show |val hi| ≤ 51 / 100 / S by
      rw [abs_of_pos hip, le_div_iff₀ Sp]; linarith only [hia.2]) shS
    have e3 : 51 / 100 / S * (S / 2 ^ 50) = 51 / 100 / 2 ^ 50 := by field_simp
    have t2 := abs_add_le (val hi * (2 * S) - 1) (val hi * (val sh - S))
    have t3 := am_mul (show |S - val sh| ≤ S / 2 ^ 50 by rwa [abs_sub_comm])
      (show |(val hi * (2 * S) - 1) + val hi * (val sh - S)| ≤ 1 / 2 ^ 48 by
        linarith only [t1, t2, e3, hiS])
    rw [e]
    exact t3.trans (by linarith only [Sp])
  have k2 : |val r2 * val hi - (W - val sh * val sh) * val hi| ≤ S / 2 ^ 96 * (3 / 4) := by
    rw [← sub_mul]
    have h1 : |val hi| ≤ 51 / 100 / S := by
      rw [abs_of_pos hip, le_div_iff₀ Sp]; linarith only [hia.2]
    have := am_mul er2' h1
    have e : W / 2 ^ 96 * (14 / 10) * (51 / 100 / S) = 51 / 100 * (14 / 10) * S / 2 ^ 96 := by
      rw [hW]; field_simp
    linarith only [this, e, Sp]
  have e : val sh + val sl - S = (val sl - val r2 * val hi) +
      (val r2 * val hi - (W - val sh * val sh) * val hi) +
      ((W - val sh * val sh) * val hi - (S - val sh)) := by ring
  have t1 := abs_add_le (val sl - val r2 * val hi +
    (val r2 * val hi - (W - val sh * val sh) * val hi))
    ((W - val sh * val sh) * val hi - (S - val sh))
  have t2 := abs_add_le (val sl - val r2 * val hi)
    (val r2 * val hi - (W - val sh * val sh) * val hi)
  rw [e]
  linarith only [t1, t2, esl2, k1, k2, Sp]

end Mathri.Atan
