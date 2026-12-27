/-
**The kernel of `exp2` without FMA in any mode** (`a2KerNf_spec`): the conclusion of
`Mathri.Exp2.a2Ker_spec`.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.KerFn
public import Mathri.F64.Mode
import Mathri.Exp2.F64.CR.AnyFn
import Mathri.Exp2.F64.CR.AnyErr
import Mathri.Exp2.F64.Kernel
import Mathri.F64.Directed
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp.F64.CR.AnySpec
import Mathri.Exp2.F64.CR.AnyRed
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Exp.F64.AnyMode.NoFma.KerTab
import Mathri.Exp2.F64.CR.AnyInst

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp (acTT acTab_prod acTest_spec isRound_of_normal)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in

set_option maxHeartbeats 1000000 in
/-- `a2Main_real` with the table product of `Mathri.Exp.acnTT`, within `2^-71`. -/
private theorem a2nMain_real {th tl T z zt P Pex tz w fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (2 + th) / 2 ^ 52 + 1 / 2 ^ 98)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 71)
    (hz : |z| ≤ 1 / 4095) (hzz : |z - zt| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 199) (hzt : |zt| ≤ 1 / 4096)
    (hP : |P - Pex| ≤ 6932 / 10000 / 2 ^ 52 + 1 / 2 ^ 62) (hPa : |Pex| ≤ 6933 / 10000)
    (hE : |z * Pex - ((2 : ℝ) ^ z - 1)| ≤ 1 / 2 ^ 66)
    (etz : |tz - th * z| ≤ 1 / 4503599627370496 * |th * z| + 1 / 2 ^ 199)
    (ew : |w - tz * P| ≤ 1 / 4503599627370496 * |tz * P| + 1 / 2 ^ 199)
    (efl : |fl - (w + tl)| ≤ 1 / 4503599627370496 * |w + tl| + 1 / 2 ^ 199) :
    |th + fl - T * (2 : ℝ) ^ zt| ≤ 27 * th / 2 ^ 66 ∧ |fl| ≤ th / 2 ^ 12 := by
  have hth0 : 0 < th := by linarith only [h1]
  have hzth : |th * z| ≤ th * (1 / 4095) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hz hth0.le
  have hPb : |P| ≤ 6934 / 10000 := by have := abs_le_of_sub hP; linarith only [this, hPa]
  have hsm : (1 : ℝ) / 2 ^ 199 ≤ th * (1 / 2 ^ 199) := by linarith only [h1]
  -- tz
  have etz' : |tz - th * z| ≤ th * (1 / 4095) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzth (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [etz, this]
  have htz : |tz| ≤ th * (1 / 4094) := by
    have := abs_le_of_sub etz'; linarith only [this, hzth, hsm, h1]
  -- w
  have htzP : |tz * P| ≤ th * (1 / 4094) * (6934 / 10000) := pm htz hPb
  have ew' : |w - tz * P| ≤ th * (1 / 4094) * (6934 / 10000) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left htzP (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ew, this]
  have hw : |w| ≤ th * (1 / 5900) := by
    have := abs_le_of_sub ew'; linarith only [this, htzP, hsm, h1]
  -- fl
  have htl2 : |tl| ≤ th / 2 ^ 50 := by
    have : (2 + th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ th / 2 ^ 50 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [h1]
    linarith only [htl, this]
  have hwtl : |w + tl| ≤ th * (1 / 5900) + th / 2 ^ 50 := (abs_add_le _ _).trans (by
    linarith only [hw, htl2])
  have efl' : |fl - (w + tl)| ≤ (th * (1 / 5900) + th / 2 ^ 50) / 4503599627370496 +
      1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hwtl (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [efl, this]
  -- `2^z` against `2^zt`
  set Ez := (2 : ℝ) ^ zt - 1 with hEzd
  have hl := Real.log_two_lt_d9
  have hzl : |zt * Real.log 2| ≤ 1 / 4096 * (6932 / 10000) := by
    rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
    exact mul_le_mul hzt (by norm_num at hl ⊢; linarith only [hl]) Mathri.Real.log2_pos.le
      (by norm_num)
  have h2zt : (2 : ℝ) ^ zt ≤ 1 + 1 / 2000 := by
    have hb := Real.abs_exp_sub_one_le (x := zt * Real.log 2) (hzl.trans (by norm_num))
    rw [Mathri.Real.two_rpow_eq]; have := (abs_le.1 hb).2; linarith only [this, hzl]
  have h2zt0 : 0 < (2 : ℝ) ^ zt := Real.rpow_pos_of_pos (by norm_num) _
  have hdz : |(2 : ℝ) ^ z - (2 : ℝ) ^ zt| ≤ (1 + 1 / 2000) * (6932 / 10000 * (1 / 2 ^ 64 +
      1 / 2 ^ 199) * (1 + 1 / 2 ^ 20)) := by
    have e : (2 : ℝ) ^ z - (2 : ℝ) ^ zt = (2 : ℝ) ^ zt * ((2 : ℝ) ^ (z - zt) - 1) := by
      rw [mul_sub, ← Mathri.Real.two_rpow_add]; ring_nf
    rw [e, abs_mul, abs_of_pos h2zt0]
    refine mul_le_mul h2zt ?_ (abs_nonneg _) (by norm_num)
    rw [Mathri.Real.two_rpow_eq]
    set d := (z - zt) * Real.log 2 with hdd
    have hda : |d| ≤ 6932 / 10000 * (1 / 2 ^ 64 + 1 / 2 ^ 199) := by
      rw [hdd, abs_mul, abs_of_pos Mathri.Real.log2_pos, mul_comm]
      exact mul_le_mul (by norm_num at hl ⊢; linarith only [hl]) hzz (abs_nonneg _) (by norm_num)
    have hd1 : |d| ≤ 1 := hda.trans (by norm_num)
    have h := Real.abs_exp_sub_one_sub_id_le hd1
    have hd2 : d ^ 2 ≤ |d| * (1 / 2 ^ 20) := by
      rw [sq, ← abs_mul_abs_self]
      exact mul_le_mul_of_nonneg_left (hda.trans (by norm_num)) (abs_nonneg _)
    have : |Real.exp d - 1| ≤ |d| + d ^ 2 := by
      have e2 : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
      rw [e2]; exact (abs_add_le _ _).trans (by linarith only [h])
    have h3 := mul_le_mul_of_nonneg_right hda (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 20)
    linarith only [this, hd2, h3]
  have hEz : |Ez| ≤ 1 / 5898 := by
    have hzP : |z * Pex| ≤ 1 / 4095 * (6933 / 10000) := pm hz hPa
    have e : Ez = ((2 : ℝ) ^ zt - (2 : ℝ) ^ z) + ((2 : ℝ) ^ z - 1 - z * Pex) + z * Pex := by
      rw [hEzd]; ring
    rw [e]
    have a1 := abs_add_le (((2 : ℝ) ^ zt - (2 : ℝ) ^ z) + ((2 : ℝ) ^ z - 1 - z * Pex)) (z * Pex)
    have a2 := abs_add_le ((2 : ℝ) ^ zt - (2 : ℝ) ^ z) ((2 : ℝ) ^ z - 1 - z * Pex)
    have hdz' : |(2 : ℝ) ^ zt - (2 : ℝ) ^ z| ≤ (1 + 1 / 2000) * (6932 / 10000 * (1 / 2 ^ 64 +
        1 / 2 ^ 199) * (1 + 1 / 2 ^ 20)) := by rw [abs_sub_comm]; exact hdz
    have hE' : |(2 : ℝ) ^ z - 1 - z * Pex| ≤ 1 / 2 ^ 66 := by rw [abs_sub_comm]; exact hE
    linarith only [a1, a2, hdz', hE', hzP]
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 5000 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  -- the sum
  have X1 : |(tz - th * z) * P| ≤ (th * (1 / 4095) / 4503599627370496 + 1 / 2 ^ 199) *
      (6934 / 10000) := pm etz' hPb
  have X2 : |th * z * (P - Pex)| ≤ th * (1 / 4095) * (6932 / 10000 / 2 ^ 52 + 1 / 2 ^ 62) :=
    pm hzth hP
  have X3 : |th * (z * Pex - ((2 : ℝ) ^ z - 1))| ≤ th * (1 / 2 ^ 66) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hE hth0.le
  have X3' : |th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt)| ≤ th * ((1 + 1 / 2000) * (6932 / 10000 *
      (1 / 2 ^ 64 + 1 / 2 ^ 199) * (1 + 1 / 2 ^ 20))) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hdz hth0.le
  have X4 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 71 * (1 + 1 / 5000) := pm hH hEz1
  have X5 : |tl * Ez| ≤ ((2 + th) / 2 ^ 52 + 1 / 2 ^ 98) * (1 / 5898) := pm htl hEz
  have e : th + fl - T * (2 : ℝ) ^ zt = (fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1)) +
      th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt) + (th + tl - T) * (1 + Ez) - tl * Ez := by
    rw [hEzd]; ring
  have hsum : |th + fl - T * (2 : ℝ) ^ zt| ≤ |fl - (w + tl)| + |w - tz * P| +
      |(tz - th * z) * P| + |th * z * (P - Pex)| + |th * (z * Pex - ((2 : ℝ) ^ z - 1))| +
      |th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt)| + |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1)) +
      th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1)) +
      th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt)) ((th + tl - T) * (1 + Ez))
    have a3 := abs_add_le ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - ((2 : ℝ) ^ z - 1))) (th * ((2 : ℝ) ^ z - (2 : ℝ) ^ zt))
    have a4 := abs_add_le ((fl - (w + tl)) + (w - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex)) (th * (z * Pex - ((2 : ℝ) ^ z - 1)))
    have a5 := abs_add4 (fl - (w + tl)) (w - tz * P) ((tz - th * z) * P) (th * z * (P - Pex))
    linarith only [a1, a2, a3, a4, a5]
  have hsmall : (1 : ℝ) / 2 ^ 71 ≤ th * (1 / 2 ^ 71) := by linarith only [h1]
  constructor
  · linarith only [hsum, efl', ew', X1, X2, X3, X3', X4, X5, hsmall, hsm, h1]
  · have := abs_le_of_sub efl'
    linarith only [this, hwtl, h1, hsm]

set_option maxHeartbeats 1000000 in
/-- **The kernel without FMA in any mode.** -/
theorem a2KerNf_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1021) :
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((a2KerNf m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (a2KerNf m x).1 ∧ Fin64 (a2KerNf m x).2.1 ∧
      1 ≤ val (a2KerNf m x).1 ∧ val (a2KerNf m x).1 ≤ 2 ∧
      |val (a2KerNf m x).2.1| ≤ val (a2KerNf m x).1 / 2 ^ 12 ∧
      |val (a2KerNf m x).1 + val (a2KerNf m x).2.1 - (2 : ℝ) ^ (val x - ie)| ≤
        27 * val (a2KerNf m x).1 / 2 ^ 66 := by
  obtain ⟨c1, c2, c3, c4, hI, hQ⟩ : ∃ c1 c2 c3 c4 : ℚ, E64Inst F64.Data.W c1 c2 c3 c4 ∧
      a2PolyOK c1 c2 c3 c4 = true := ⟨_, _, _, _, F64.Inst.inst, F64.CR.AnyInst.polyOK⟩
  obtain ⟨k, hk1, hk2, hmod, hzf, hzz, hzt⟩ := a2Red_spec m hx hxa
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (a2S m x)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hI.tab1
  have t0 : tabF F64.Data.W.T0h (a2SB m x >>> 6) = tabW F64.Data.W.T0h i0 := by unfold tabF a2SB; rw [hl0, hx0]
  have t0' : tabF F64.Data.W.T0l (a2SB m x >>> 6) = tabW F64.Data.W.T0l i0 := by unfold tabF a2SB; rw [hl1, hx0]
  have t1 : tabF F64.Data.W.T1h (a2SB m x) = tabW F64.Data.W.T1h i1 := by unfold tabF a2SB; rw [hl0', hx1]
  have t1' : tabF F64.Data.W.T1l (a2SB m x) = tabW F64.Data.W.T1l i1 := by unfold tabF a2SB; rw [hl1', hx1]
  set tt := Mathri.Exp.acnTT m (tabW F64.Data.W.T0h i0) (tabW F64.Data.W.T0l i0) (tabW F64.Data.W.T1h i1) (tabW F64.Data.W.T1l i1) with httd
  set z := a2Z m x with hzd
  have hK : a2KerNf m x = (tt.1, a2Fl m tt.1 tt.2 z (a2P F64.Data.W m z), a2SB m x) := by
    simp only [a2KerNf]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := Mathri.Exp.acnTab_prod hI m (by decide +kernel) hi0 hi1
  rw [← httd] at fth ftl h1 h2 htl hH
  have hle : val tt.1 / 2 ^ 51 ≤ (2 + val tt.1) / 2 ^ 52 + 1 / 2 ^ 98 := by
    linarith only [h2]
  set th := tt.1
  set tl := tt.2
  set zt := val x - k / 4096 with hztd
  have hz : |val z| ≤ 1 / 4095 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  -- the polynomial
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 F64.Data.W.wC1)| ≤ 1 := by rw [v1]; linarith only [r1]
  have b2 : |val (d64 F64.Data.W.wC2)| ≤ 1 := by rw [v2]; linarith only [r2]
  have b3 : |val (d64 F64.Data.W.wC3)| ≤ 1 := by rw [v3]; linarith only [r3]
  have b4 : |val (d64 F64.Data.W.wC4)| ≤ 1 := by rw [v4]; linarith only [r4]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g4, e4, a4⟩ := rm_mul m hzf f4 hz1 b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_add m f3 g4 b3 a4 (by norm_num)
  obtain ⟨gzz, ezz, azz⟩ := rm_mul m hzf hzf hz1 hz1 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_mul m gzz g3 azz a3 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_mul m hzf f2 hz1 b2 (by norm_num)
  obtain ⟨gs, es, as⟩ := rm_add m g1 g2 a1 a2 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rm_add m f1 gs b1 as (by norm_num)
  rw [v4] at e4; rw [v3] at e3; rw [v2] at e1; rw [v1] at eP
  have hPd : a2P F64.Data.W m z = ExecFloat.Binary.add (d64 F64.Data.W.wC1)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul z (d64 F64.Data.W.wC2) m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
          (ExecFloat.Binary.add (d64 F64.Data.W.wC3) (ExecFloat.Binary.mul z (d64 F64.Data.W.wC4) m) m) m) m) m := rfl
  rw [← hPd] at gP eP aP
  obtain ⟨hPP, hPa⟩ := a2P_real hz r1 r2 r3 r4 (weakM e4) (weakM e3) (weakM ezz) (weakM e2)
    (weakM e1) (weakM es) (weakM eP)
  have hE := a2Approx hQ hz
  -- the last operations
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hPb : |val (a2P F64.Data.W m z)| ≤ 1 := by
    have := abs_le_of_sub hPP; linarith only [this, hPa]
  have htla : |val tl| ≤ 1 := by
    have : (2 + val th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_one (by norm_num)]
      linarith only [h2]
    linarith only [htl, hle, this]
  obtain ⟨gtz, etz, atz⟩ := rm_mul m fth hzf htha hz1 (by norm_num)
  obtain ⟨gw, ew, aw⟩ := rm_mul m gtz gP atz hPb (by norm_num)
  obtain ⟨gfl, efl, -⟩ := rm_add m gw ftl aw htla (by norm_num)
  have hfl : a2Fl m th tl z (a2P F64.Data.W m z) = ExecFloat.Binary.add (ExecFloat.Binary.mul
      (ExecFloat.Binary.mul th z m) (a2P F64.Data.W m z) m) tl m := rfl
  rw [← hfl] at gfl efl
  have hzt' : |zt| ≤ 1 / 4096 := hzt
  obtain ⟨hm1, hm2⟩ := a2nMain_real h1 (htl.trans hle) hH hz hzz hzt' hPP hPa hE (weakM etz) (weakM ew)
    (weakM efl)
  -- `x - ie = i0/64 + i1/4096 + zt`
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt := by
    rw [hztd, hkr]; ring
  have h2X : (2 : ℝ) ^ (val x - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (2 : ℝ) ^ zt := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add]
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hz3, hz4⟩ := abs_le.1 hzt'
  obtain ⟨hXa1, hXa2⟩ := abs_lt.1 hxa
  refine ⟨ie, ?_, ?_, hsc, fth, gfl, h1, h2, hm2, ?_⟩
  · have : (-1023 : ℝ) < ie := by linarith only [hX, hXa1, hi0r, hi1r, hz4]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  · have : (ie : ℝ) < 1022 := by linarith only [hX, hXa2, hi0p, hi1p, hz3]
    have : ie < (1022 : ℤ) := by exact_mod_cast this
    omega
  · rw [h2X]; exact hm1

end Mathri.Exp2
