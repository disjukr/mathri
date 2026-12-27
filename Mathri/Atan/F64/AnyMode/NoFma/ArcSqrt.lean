/-
`wh + wl = 1 - a^2` of the FMA-free `asin` and `acos`, and its square root with the correction.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.ArcFn
public import Mathri.Atan.F64.AnyMode.ArcRed
import Mathri.Atan.F64.AnyMode.ArcSqrt
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.AnyMode.NoFma.KernelSpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.TwoProdM
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **`1 - a²`** without FMA: with `z - y² = W` and `y² ≤ 97/100 W`, `wh + wl` within `2^-101` of `W`,
relatively. -/
theorem anf_w (m : Mode) {y z : Binary64} (fy : Fin64 y) (fz : Fin64 z) {W : ℝ}
    (hW : val z - val y * val y = W) (y0 : 1 / 2 ^ 60 ≤ val y) (yW : val y * val y ≤ 97 / 100 * W)
    (gz : OnGrid (val z / 2)) (W0 : 1 / 2 ^ 60 ≤ W) (W1 : W ≤ 1) (zb : |val z| ≤ 2) :
    let p := ExecFloat.Binary.mul y y m
    let wh := ExecFloat.Binary.sub z p m
    let wl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m)
      (dkPM m y y p) m
    Fin64 wh ∧ Fin64 wl ∧ |val wh - W| ≤ W / 2 ^ 51 ∧ |val wh + val wl - W| ≤ W / 2 ^ 101 ∧
      |val wl| ≤ W / 2 ^ 50 := by
  intro p wh wl
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) W0
  have yp : 0 < val y := lt_of_lt_of_le (by positivity) y0
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have yy0 : 1 / 2 ^ 120 ≤ val y * val y := by
    have := mul_le_mul y0 y0 (by positivity) yp.le
    linarith only [this]
  have tW : (1 : ℝ) / 2 ^ 1000 ≤ W / 2 ^ 500 := ar_tiny (le_trans (by norm_num) W0)
  have tiny : ∀ t : ℝ, |t| ≤ 4 * W → |Model.roundAt fmt t m - t| ≤ |t| / 2 ^ 52 + W / 2 ^ 500 :=
    fun t _ => (am_weaken (roundAtM_err m t)).trans (by linarith only [tW])
  have l484 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y| := by
    rw [abs_of_pos yp]
    refine le_trans ?_ y0
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have y1 : val y ≤ 1 := by
    by_contra hc
    have h1 : (1 : ℝ) < val y := not_le.1 hc
    have := mul_lt_mul'' h1 h1 zero_le_one zero_le_one
    linarith only [this, yW, W1, Wp]
  have l500 : |val y| ≤ 2 ^ (500 : ℤ) := by
    rw [abs_of_pos yp]
    exact y1.trans (one_le_zpow₀ one_le_two (by norm_num))
  obtain ⟨fp, fd, vd⟩ := dkPM_spec m fy fy (.inr l484) l500 (.inr l484) l500
  have vp : val p = Model.roundAt fmt (val y * val y) m := by
    have h : |val y * val y| ≤ 2 ^ (1023 : ℤ) := by
      rw [abs_of_nonneg (mul_self_nonneg _)]; linarith only [yW, W1, Wp, big]
    exact (mulM_spec m fy fy h).2
  change Fin64 p at fp
  change Fin64 (dkPM m y y p) at fd
  change val (dkPM m y y p) = val y * val y - val p at vd
  have ep := tiny (val y * val y) (by
    rw [abs_of_nonneg (mul_self_nonneg _)]; linarith only [yW, Wp])
  rw [← vp, abs_of_nonneg (mul_self_nonneg (val y))] at ep
  have zW : val z = W + val y * val y := by linarith only [hW]
  have half : val y * val y ≤ val z / 2 := by linarith only [yW, zW, Wp]
  have p0 : 0 ≤ val p := by
    rw [vp, ← roundAtM_of_onGrid m onGrid_zero]
    exact Model.roundAt_mono fmt (mul_self_nonneg _) m
  have ph : val p ≤ val z / 2 := by
    rw [vp, ← roundAtM_of_onGrid m gz]
    exact Model.roundAt_mono fmt half m
  have z0 : 0 ≤ val z := by linarith only [p0, ph]
  have zp2 : |val z - val p| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [ph, z0])]
    linarith only [p0, le_abs_self (val z), zb]
  obtain ⟨fwh, vwh⟩ := subM_spec m fz fp (zp2.trans (by linarith only [big]))
  change Fin64 wh at fwh
  change val wh = _ at vwh
  have btw := roundAtM_between m gz (onGrid_val fz) (z := val z - val p) (by linarith only [ph])
    (by linarith only [p0])
  rw [← vwh] at btw
  have zpW : |val z - val p| ≤ W * (101 / 100) := by
    rw [abs_of_nonneg (by linarith only [ph, z0])]
    have := (abs_le.1 ep).1
    linarith only [this, zW, yW, Wp, tW]
  have ew := tiny (val z - val p) (zpW.trans (by linarith only [Wp]))
  rw [← vwh] at ew
  have dp : |val p - val y * val y| ≤ W / 2 ^ 52 * (98 / 100) := by
    linarith only [ep, yW, tW, Wp]
  have dz : |val wh - (val z - val p)| ≤ W / 2 ^ 52 * (101 / 100) * (1 + 1 / 1000) := by
    linarith only [ew, zpW, tW, Wp]
  have ew' : |val wh - W| ≤ W / 2 ^ 51 := by
    have e : val wh - W = (val wh - (val z - val p)) - (val p - val y * val y) := by
      rw [zW]; ring
    have := abs_sub (val wh - (val z - val p)) (val p - val y * val y)
    rw [← e] at this
    linarith only [this, dz, dp, Wp]
  have gs : OnGrid (val z - val wh) := by
    have s := sterbenz (onGrid_val fz) (onGrid_val fwh) (by linarith only [btw.1])
      (by linarith only [btw.2, z0])
    rw [← s]
    exact onGrid_roundAtM .nearest _
  have bwh : |val wh| ≤ 2 := by
    have := abs_le.1 ew'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, W1, Wp]
  obtain ⟨f1, v1⟩ := subM_exact m fz fwh
    (((abs_sub _ _).trans (add_le_add zb bwh)).trans (le_trans (by norm_num) big)) gs
  have d1 : val (ExecFloat.Binary.sub z wh m) - val p = -(val wh - (val z - val p)) := by rw [v1]; ring
  have bd1 : |val (ExecFloat.Binary.sub z wh m) - val p| ≤ W / 2 ^ 51 := by
    rw [d1, abs_neg]; linarith only [dz, Wp]
  obtain ⟨f2, v2⟩ := subM_spec m f1 fp (bd1.trans (by linarith only [W1, Wp, big]))
  have e2 := tiny (val (ExecFloat.Binary.sub z wh m) - val p) (bd1.trans (by linarith only [Wp]))
  rw [← v2] at e2
  have e2' : |val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - (val (ExecFloat.Binary.sub z wh m) - val p)| ≤ W / 2 ^ 102 * (6 / 10) := by
    linarith only [e2, bd1, tW, Wp]
  have d3 : |val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - val (dkPM m y y p) - (W - val wh)| ≤ W / 2 ^ 102 * (6 / 10) := by
    rw [show val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - val (dkPM m y y p) - (W - val wh) = val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - (val (ExecFloat.Binary.sub z wh m) - val p) by
      rw [vd, d1, zW]; ring]
    exact e2'
  have dW : |W - val wh| ≤ W / 2 ^ 51 := by rwa [abs_sub_comm]
  have b3 : |val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - val (dkPM m y y p)| ≤ W / 2 ^ 51 * (101 / 100) := by
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - val (dkPM m y y p)) (W - val wh)
    linarith only [this, d3, dW, Wp]
  obtain ⟨fwl, vwl⟩ := subM_spec m f2 fd (b3.trans (by linarith only [W1, Wp, big]))
  change Fin64 wl at fwl
  change val wl = _ at vwl
  have e3 := tiny (val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - val (dkPM m y y p)) (b3.trans (by linarith only [Wp]))
  rw [← vwl] at e3
  have el' : |val wl - (W - val wh)| ≤ W / 2 ^ 101 := by
    have := abs_sub_le (val wl) (val (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m) - val (dkPM m y y p)) (W - val wh)
    linarith only [this, e3, b3, d3, tW, Wp]
  refine ⟨fwh, fwl, ew', ?_, ?_⟩
  · rw [show val wh + val wl - W = val wl - (W - val wh) by ring]
    exact el'
  · have := abs_sub_abs_le_abs_sub (val wl) (W - val wh)
    linarith only [this, el', dW, Wp]

/-- **The square root**: `sh + sl` within `2^-95` of `S = √W`, relatively, and `ish` within
`2^-49` of `1/S`. -/
theorem anf_sqrt (m : Mode) {wh wl : Binary64} (fwh : Fin64 wh) (fwl : Fin64 wl) {S : ℝ}
    (S0 : 1 / 2 ^ 30 ≤ S) (S1 : S ≤ 1) (hw : |val wh - S * S| ≤ S * S / 2 ^ 51)
    (hwl : |val wh + val wl - S * S| ≤ S * S / 2 ^ 101) (bwl : |val wl| ≤ S * S / 2 ^ 50) :
    let sh := ExecFloat.Binary.sqrt wh m
    let ish := ExecFloat.Binary.mul sh (ExecFloat.Binary.div (d64 wOne64) wh m) m
    let sl := ExecFloat.Binary.mul
      (ExecFloat.Binary.add (anfE m (-sh) sh wh) wl m)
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
  have h200 : (2 : ℝ) ≤ 2 ^ (200 : ℤ) := by
    refine le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (show (1 : ℤ) ≤ 200 by norm_num))
  have l484 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val sh| := by
    rw [abs_of_pos shp]
    refine le_trans (b := 1 / 2 ^ 40) ?_ (by linarith only [sha.1, S0])
    rw [show (1 : ℝ) / 2 ^ 40 = 2 ^ (-40 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have wlo : 1 / 2 ^ 500 ≤ |val wh| := by
    rw [abs_of_pos whp]
    refine le_trans (b := 1 / 2 ^ 61) (by norm_num) (by linarith only [wha.1, W0, Wp])
  have near : |val (-sh) * val sh + val wh| ≤ |val wh| / 4 := by
    rw [vr, abs_of_pos whp]; linarith only [r1b, wha.1, Wp]
  obtain ⟨fr1, vr1⟩ := anfE_spec m nsh fsh fwh (.inr (by rw [val_neg fsh, abs_neg]; exact l484))
    (bnsh.trans h200) (.inr l484) (bsh.trans h200) (.inr wlo) (bwh.trans (by norm_num)) near
  have er1 := am_weaken (roundAtM_err m (val (-sh) * val sh + val wh))
  rw [← vr1] at er1
  rw [vr] at er1
  have tW : (1 : ℝ) / 2 ^ 1000 ≤ W / 2 ^ 500 := ar_tiny (le_trans (by norm_num) W0)
  generalize hr1 : anfE m (-sh) sh wh = r1 at *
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
