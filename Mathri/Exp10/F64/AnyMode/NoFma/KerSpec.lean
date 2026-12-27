/-
**The kernel of `exp10` without FMA in any mode** (`a10KerNf_spec`): the conclusion of
`Mathri.Exp10.a10Ker_spec`.
-/
module

public import Mathri.Exp10.F64.AnyMode.NoFma.KerFn
public import Mathri.F64.Mode
import Mathri.Exp.F64.AnyMode.NoFma.KerRed
import Mathri.Exp.F64.AnyMode.NoFma.KerTab
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp.F64.CR.AnyRed
import Mathri.Exp10.F64.CR.AnyErr
import Mathri.Exp10.F64.CR.AnyRed
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Exp10.F64.CR.AnyFn
import Mathri.Exp10.F64.Kernel
import Mathri.Exp10.F64.Red
import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Exp10

open Mathri.Exp2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp (acnTT)

set_option exponentiation.threshold 2000

private theorem big1023n {a : ℝ} (h : |a| ≤ 2 ^ 60) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

/-- The constants against `log2 10` and `log10 2` (as `e10_consts`). -/
private theorem a10_consts {inv : ℚ} {M : ℕ} {l2l : ℚ}
    (hinv : 4096 * (ln10Hi / Mathri.Real.ln2Lo) - 1 / 2 ^ 39 ≤ inv ∧
      inv ≤ 4096 * (ln10Lo / Mathri.Real.ln2Hi) + 1 / 2 ^ 39)
    (hl2 : Mathri.Real.ln2Hi / (4096 * ln10Lo) - 1 / 2 ^ 120 ≤ (M : ℚ) / 2 ^ 66 + l2l ∧
      (M : ℚ) / 2 ^ 66 + l2l ≤ Mathri.Real.ln2Lo / (4096 * ln10Hi) + 1 / 2 ^ 120) :
    |(inv : ℝ) - 4096 * (Real.log 10 / Real.log 2)| ≤ 1 / 2 ^ 39 ∧
      |(M : ℝ) / 2 ^ 66 + l2l - Real.log 2 / Real.log 10 / 4096| ≤ 1 / 2 ^ 120 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have ht0 : (0 : ℝ) < ln10Lo := by unfold ln10Lo; norm_num
  have hL0 : (0 : ℝ) < Real.log 2 := Mathri.Real.log2_pos
  have a1 : (ln10Lo : ℝ) / Mathri.Real.ln2Hi ≤ Real.log 10 / Real.log 2 :=
    div_le_div₀ (ht0.le.trans t1) t1 hL0 l2
  have a2 : Real.log 10 / Real.log 2 ≤ (ln10Hi : ℝ) / Mathri.Real.ln2Lo :=
    div_le_div₀ (ht0.le.trans (t1.trans t2)) t2 hl0 l1
  have b1 : (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) ≤ Real.log 2 / Real.log 10 / 4096 := by
    rw [div_div]; exact div_le_div₀ hL0.le l1 (by positivity) (by linarith only [t2])
  have b2 : Real.log 2 / Real.log 10 / 4096 ≤ (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) := by
    rw [div_div]; exact div_le_div₀ (hl0.le.trans (l1.trans l2)) l2 (by positivity)
      (by linarith only [t1])
  have i1 : 4096 * ((ln10Hi : ℝ) / Mathri.Real.ln2Lo) - 1 / 2 ^ 39 ≤ inv := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.1; push_cast at this; exact this
  have i2 : (inv : ℝ) ≤ 4096 * ((ln10Lo : ℝ) / Mathri.Real.ln2Hi) + 1 / 2 ^ 39 := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.2; push_cast at this; exact this
  have j1 : (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) - 1 / 2 ^ 120 ≤ (M : ℝ) / 2 ^ 66 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (M : ℝ) / 2 ^ 66 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) + 1 / 2 ^ 120 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, b2]
    · linarith only [j2, b1]

set_option maxHeartbeats 1000000 in
/-- `log 10` and the coefficients' magnitudes. -/
private theorem a10_coeffs {c1 c2 c3 c4 : ℚ} (r1 : |(c1 : ℝ) - Real.log 10| ≤ 1 / 2 ^ 52)
    (r2 : |(c2 : ℝ) - Real.log 10 ^ 2 / 2| ≤ 1 / 2 ^ 50)
    (r3 : |(c3 : ℝ) - Real.log 10 ^ 3 / 6| ≤ 1 / 2 ^ 50)
    (r4 : |(c4 : ℝ) - Real.log 10 ^ 4 / 24| ≤ 1 / 2 ^ 48) :
    0 < Real.log 10 ∧ Real.log 10 ≤ 23026 / 10000 ∧ |Real.log 10| ≤ 23026 / 10000 ∧
      |(c1 : ℝ)| ≤ 23026 / 10000 ∧ |(c2 : ℝ)| ≤ 2651 / 1000 ∧ |(c3 : ℝ)| ≤ 2035 / 1000 ∧
      |(c4 : ℝ)| ≤ 1172 / 1000 := by
  obtain ⟨t1l, t2l⟩ := ln10_mem
  have hLlo : (23025 / 10000 : ℝ) ≤ Real.log 10 := by
    have : (23025 / 10000 : ℝ) ≤ ln10Lo := by unfold ln10Lo; norm_num
    linarith only [this, t1l]
  have hLhi : Real.log 10 ≤ 23026 / 10000 := by
    have : (ln10Hi : ℝ) ≤ 23026 / 10000 := by unfold ln10Hi; norm_num
    linarith only [this, t2l]
  have hL0 : 0 < Real.log 10 := log10_pos
  have hLa : |Real.log 10| ≤ 23026 / 10000 := by rw [abs_of_pos hL0]; exact hLhi
  -- coefficient magnitudes
  have hL2 : Real.log 10 ^ 2 ≤ (23026 / 10000) ^ 2 := pow_le_pow_left₀ hL0.le hLhi 2
  have hL3 : Real.log 10 ^ 3 ≤ (23026 / 10000) ^ 3 := pow_le_pow_left₀ hL0.le hLhi 3
  have hL4 : Real.log 10 ^ 4 ≤ (23026 / 10000) ^ 4 := pow_le_pow_left₀ hL0.le hLhi 4
  have hL2' : (23025 / 10000) ^ 2 ≤ Real.log 10 ^ 2 := pow_le_pow_left₀ (by norm_num) hLlo 2
  have hL3' : (23025 / 10000) ^ 3 ≤ Real.log 10 ^ 3 := pow_le_pow_left₀ (by norm_num) hLlo 3
  have hL4' : (23025 / 10000) ^ 4 ≤ Real.log 10 ^ 4 := pow_le_pow_left₀ (by norm_num) hLlo 4
  have hLhi' : Real.log 10 ≤ 230259 / 100000 := by
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [this, t2l]
  have q1 : |(c1 : ℝ)| ≤ 23026 / 10000 := by
    have := abs_le.1 r1; rw [abs_le]; constructor <;> norm_num at this ⊢ <;>
      linarith only [this.1, this.2, hLlo, hLhi']
  have q2 : |(c2 : ℝ)| ≤ 2651 / 1000 := by
    have := abs_le.1 r2; rw [abs_le]; constructor <;> norm_num at this hL2 hL2' ⊢ <;>
      linarith only [this.1, this.2, hL2, hL2']
  have q3 : |(c3 : ℝ)| ≤ 2035 / 1000 := by
    have := abs_le.1 r3; rw [abs_le]; constructor <;> norm_num at this hL3 hL3' ⊢ <;>
      linarith only [this.1, this.2, hL3, hL3']
  have q4 : |(c4 : ℝ)| ≤ 1172 / 1000 := by
    have := abs_le.1 r4; rw [abs_le]; constructor <;> norm_num at this hL4 hL4' ⊢ <;>
      linarith only [this.1, this.2, hL4, hL4']
  exact ⟨hL0, hLhi, hLa, q1, q2, q3, q4⟩

set_option maxHeartbeats 1000000 in
/-- The polynomial `C1 + z·(C2 + z·(C3 + z·C4))`, evaluated with separate products. -/
private theorem a10nP_real {z c1 c2 c3 c4 m1 a1 m2 a2 m3 P : ℝ} (hz : |z| ≤ 1 / 13590)
    (hc1 : |c1| ≤ 23026 / 10000) (hc2 : |c2| ≤ 27 / 10) (hc3 : |c3| ≤ 21 / 10) (hc4 : |c4| ≤ 12 / 10)
    (e1 : |m1 - z * c4| ≤ 1 / 4503599627370496 * |z * c4| + 1 / 2 ^ 199)
    (e2 : |a1 - (c3 + m1)| ≤ 1 / 4503599627370496 * |c3 + m1| + 1 / 2 ^ 199)
    (e3 : |m2 - z * a1| ≤ 1 / 4503599627370496 * |z * a1| + 1 / 2 ^ 199)
    (e4 : |a2 - (c2 + m2)| ≤ 1 / 4503599627370496 * |c2 + m2| + 1 / 2 ^ 199)
    (e5 : |m3 - z * a2| ≤ 1 / 4503599627370496 * |z * a2| + 1 / 2 ^ 199)
    (e6 : |P - (c1 + m3)| ≤ 1 / 4503599627370496 * |c1 + m3| + 1 / 2 ^ 199) :
    |P - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 2311 / 1000 / 2 ^ 52 ∧
      |c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3| ≤ 23029 / 10000 := by
  have U : (0 : ℝ) ≤ 1 / 4503599627370496 := by norm_num
  have m1a : |z * c4| ≤ 1 / 13590 * (12 / 10) := pm hz hc4
  have d1 : |m1 - z * c4| ≤ 1 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left m1a U; linarith only [e1, this]
  have hm1 : |m1| ≤ 1 / 10000 := by have := abs_le_of_sub d1; linarith only [this, m1a]
  have s1 : |c3 + m1| ≤ 22 / 10 := (abs_add_le _ _).trans (by linarith only [hc3, hm1])
  have d2 : |a1 - (c3 + m1)| ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left s1 U; linarith only [e2, this]
  have ha1 : |a1| ≤ 23 / 10 := by have := abs_le_of_sub d2; linarith only [this, s1]
  have m2a : |z * a1| ≤ 1 / 13590 * (23 / 10) := pm hz ha1
  have d3 : |m2 - z * a1| ≤ 1 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left m2a U; linarith only [e3, this]
  have hm2 : |m2| ≤ 2 / 10000 := by have := abs_le_of_sub d3; linarith only [this, m2a]
  have s2 : |c2 + m2| ≤ 28 / 10 := (abs_add_le _ _).trans (by linarith only [hc2, hm2])
  have d4 : |a2 - (c2 + m2)| ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left s2 U; linarith only [e4, this]
  have ha2 : |a2| ≤ 29 / 10 := by have := abs_le_of_sub d4; linarith only [this, s2]
  have m3a : |z * a2| ≤ 1 / 13590 * (29 / 10) := pm hz ha2
  have d5 : |m3 - z * a2| ≤ 1 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left m3a U; linarith only [e5, this]
  have hm3 : |m3| ≤ 22 / 100000 := by have := abs_le_of_sub d5; linarith only [this, m3a]
  have s3 : |c1 + m3| ≤ 23029 / 10000 := (abs_add_le _ _).trans (by linarith only [hc1, hm3])
  have d6 : |P - (c1 + m3)| ≤ 23029 / 10000 / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left s3 U; linarith only [e6, this]
  have hz2 : |z ^ 2| ≤ (1 / 13590) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hz3 : |z ^ 3| ≤ (1 / 13590) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have X1 := pm hz d4
  have X2 := pm hz d3
  have X3 := pm hz2 d2
  have X4 := pm hz2 d1
  have e : P - (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) = (P - (c1 + m3)) + (m3 - z * a2) +
      z * (a2 - (c2 + m2)) + z * (m2 - z * a1) + z ^ 2 * (a1 - (c3 + m1)) +
      z ^ 2 * (m1 - z * c4) := by ring
  constructor
  · rw [e]
    have b1 := abs_add_le ((P - (c1 + m3)) + (m3 - z * a2) + z * (a2 - (c2 + m2)) +
      z * (m2 - z * a1) + z ^ 2 * (a1 - (c3 + m1))) (z ^ 2 * (m1 - z * c4))
    have b2 := abs_add_le ((P - (c1 + m3)) + (m3 - z * a2) + z * (a2 - (c2 + m2)) +
      z * (m2 - z * a1)) (z ^ 2 * (a1 - (c3 + m1)))
    have b3 := abs_add4 (P - (c1 + m3)) (m3 - z * a2) (z * (a2 - (c2 + m2))) (z * (m2 - z * a1))
    linarith only [b1, b2, b3, d6, d5, X1, X2, X3, X4]
  · have b1 := pm hc2 hz
    have b2 := pm hc3 hz2
    have b3 := pm hc4 hz3
    have t1 := abs_add4 c1 (c2 * z) (c3 * z ^ 2) (c4 * z ^ 3)
    linarith only [t1, hc1, b1, b2, b3]

set_option maxHeartbeats 1000000 in
/-- **The kernel's error**, on real numbers: `T` the exact table value, `zt` the exact reduced
argument, `Pex` the exact polynomial, then the five roundings of `w = z·P` and `fl`. -/
private theorem a10nMain_real {th tl T z zt L P Pex w a b c fl : ℝ} (h1 : 1 ≤ th)
    (htl : |tl| ≤ th / 2 ^ 51) (hH : |th + tl - T| ≤ 1 / 2 ^ 71) (hz : |z| ≤ 1 / 13590)
    (hzz : |z - zt| ≤ 61 / 100 / 2 ^ 64) (hzt : |zt| ≤ 1 / 13600) (hL0 : 0 < L)
    (hL : L ≤ 23026 / 10000) (hP : |P - Pex| ≤ 2311 / 1000 / 2 ^ 52) (hPa : |Pex| ≤ 23029 / 10000)
    (hE : |z * Pex - (Real.exp (z * L) - 1)| ≤ 335 / 1000 / 2 ^ 64)
    (ew : |w - z * P| ≤ 1 / 4503599627370496 * |z * P| + 1 / 2 ^ 199)
    (ea : |a - th * w| ≤ 1 / 4503599627370496 * |th * w| + 1 / 2 ^ 199)
    (eb : |b - tl * w| ≤ 1 / 4503599627370496 * |tl * w| + 1 / 2 ^ 199)
    (ec : |c - (tl + b)| ≤ 1 / 4503599627370496 * |tl + b| + 1 / 2 ^ 199)
    (efl : |fl - (a + c)| ≤ 1 / 4503599627370496 * |a + c| + 1 / 2 ^ 199) :
    |th + fl - T * Real.exp (zt * L)| ≤ 27 * th / 2 ^ 66 ∧ |fl| ≤ th / 2 ^ 12 := by
  have hth0 : 0 < th := by linarith only [h1]
  have hsm : (1 : ℝ) / 2 ^ 199 ≤ th * (1 / 2 ^ 199) := by linarith only [h1]
  have hPb : |P| ≤ 23030 / 10000 := by have := abs_le_of_sub hP; linarith only [this, hPa]
  have hzP : |z * P| ≤ 1 / 13590 * (23030 / 10000) := pm hz hPb
  have ew' : |w - z * P| ≤ 1 / 13590 * (23030 / 10000) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzP (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ew, this]
  have hw : |w| ≤ 1 / 5900 := by
    have := abs_le_of_sub ew'; linarith only [this, hzP]
  have hthw : |th * w| ≤ th * (1 / 5900) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hw hth0.le
  have ea' : |a - th * w| ≤ th * (1 / 5900) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hthw (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ea, this]
  have htlw : |tl * w| ≤ th / 2 ^ 51 * (1 / 5900) := pm htl hw
  have eb' : |b - tl * w| ≤ th / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left htlw (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [eb, this, h1, hsm]
  have hb : |b| ≤ th / 2 ^ 60 := by
    have := abs_le_of_sub eb'; linarith only [this, htlw, h1]
  have htlb : |tl + b| ≤ th / 2 ^ 50 := (abs_add_le _ _).trans (by linarith only [htl, hb, h1])
  have ec' : |c - (tl + b)| ≤ th / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left htlb (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ec, this, h1, hsm]
  have hc : |c| ≤ th / 2 ^ 49 := by
    have := abs_le_of_sub ec'; linarith only [this, htlb, h1]
  have ha : |a| ≤ th * (1 / 5899) := by
    have := abs_le_of_sub ea'; linarith only [this, hthw, h1, hsm]
  have hac : |a + c| ≤ th * (1 / 5899) + th / 2 ^ 49 := (abs_add_le _ _).trans (by
    linarith only [ha, hc])
  have hthw' : |a + c| ≤ th * (1 / 5898) := by linarith only [hac, h1]
  have efl' : |fl - (a + c)| ≤ th * (1 / 5898) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hthw' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [efl, this]
  obtain ⟨hdz, hEz⟩ := a10_dz hzz hzt hL0 hL
  set Ez := Real.exp (zt * L) - 1 with hEzd
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 5900 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  have htt : |th + tl| ≤ th * (1 + 1 / 2 ^ 51) := (abs_add_le _ _).trans (by
    rw [abs_of_pos hth0]; linarith only [htl])
  -- `w - Ez`
  have hwE : |w - Ez| ≤ 1 / 13590 * (23030 / 10000) / 4503599627370496 + 1 / 2 ^ 199 +
      1 / 13590 * (2311 / 1000 / 2 ^ 52) + 335 / 1000 / 2 ^ 64 + 1406 / 1000 / 2 ^ 64 := by
    have e : w - Ez = (w - z * P) + z * (P - Pex) + (z * Pex - (Real.exp (z * L) - 1)) +
        (Real.exp (z * L) - Real.exp (zt * L)) := by rw [hEzd]; ring
    have h3 : |z * (P - Pex)| ≤ 1 / 13590 * (2311 / 1000 / 2 ^ 52) := pm hz hP
    rw [e]
    have a1 := abs_add4 (w - z * P) (z * (P - Pex)) (z * Pex - (Real.exp (z * L) - 1))
      (Real.exp (z * L) - Real.exp (zt * L))
    linarith only [a1, ew', h3, hE, hdz]
  have X1 : |(th + tl) * (w - Ez)| ≤ th * (1 + 1 / 2 ^ 51) * (1 / 13590 * (23030 / 10000) /
      4503599627370496 + 1 / 2 ^ 199 + 1 / 13590 * (2311 / 1000 / 2 ^ 52) + 335 / 1000 / 2 ^ 64 +
      1406 / 1000 / 2 ^ 64) := pm htt hwE
  have X2 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 71 * (1 + 1 / 5900) := pm hH hEz1
  have e : th + fl - T * Real.exp (zt * L) = (fl - (a + c)) + (c - (tl + b)) + (b - tl * w) +
      (a - th * w) + (th + tl) * (w - Ez) + (th + tl - T) * (1 + Ez) := by rw [hEzd]; ring
  have hsum : |th + fl - T * Real.exp (zt * L)| ≤ |fl - (a + c)| + |c - (tl + b)| +
      |b - tl * w| + |a - th * w| + |(th + tl) * (w - Ez)| + |(th + tl - T) * (1 + Ez)| := by
    rw [e]
    have a1 := abs_add_le ((fl - (a + c)) + (c - (tl + b)) + (b - tl * w) + (a - th * w) +
      (th + tl) * (w - Ez)) ((th + tl - T) * (1 + Ez))
    have a2 := abs_add_le ((fl - (a + c)) + (c - (tl + b)) + (b - tl * w) + (a - th * w))
      ((th + tl) * (w - Ez))
    have a3 := abs_add4 (fl - (a + c)) (c - (tl + b)) (b - tl * w) (a - th * w)
    linarith only [a1, a2, a3]
  have hsmall : (1 : ℝ) / 2 ^ 71 ≤ th * (1 / 2 ^ 71) := by linarith only [h1]
  constructor
  · linarith only [hsum, efl', ec', eb', ea', X1, X2, hsmall, hsm, h1]
  · have := abs_le_of_sub efl'
    linarith only [this, hthw', h1, hsm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** `kd·L2H` is exact, and so is `x - kd·L2H` unless `|x| < 2^-14`,
where `k` is at most 2. -/
private theorem a10nRed (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 307) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧ |(k : ℝ) - 4096 * (val x * (Real.log 10 / Real.log 2))| ≤
        1 + 1 / 2 ^ 28 ∧
      (ExecFloat.Binary.toNatBits (a10nS m x) : ℤ) % 4503599627370496 = 2251799813685248 + k ∧
      Fin64 (a10nZ m x) ∧
      |val (a10nZ m x) - (val x - k * (Real.log 2 / Real.log 10) / 4096)| ≤ 61 / 100 / 2 ^ 64 ∧
      |val x - k * (Real.log 2 / Real.log 10) / 4096| ≤ 1 / 13600 := by
  have hR := F64.Inst.inst.red
  have hN := F64.Inst.instN
  set X := val x with hXd
  set L := Real.log 2 / Real.log 10 with hLd
  obtain ⟨hL1, hL2⟩ := log10_2_mem
  rw [← hLd] at hL1 hL2
  obtain ⟨g1, g2⟩ := log2_10_mem
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, -⟩, -⟩ := hdec
  obtain ⟨fI, vI⟩ := of_decodes d1
  have hdec' := hN.dec
  simp only [Bool.and_eq_true] at hdec'
  obtain ⟨d2, d3⟩ := hdec'
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨hinv, -⟩ := a10_consts hR.inv hR.l2
  obtain ⟨N, hNd⟩ : ∃ n : ℕ, n = 646456993 := ⟨_, rfl⟩
  obtain ⟨l2l, hll⟩ : ∃ q : ℚ, q = (8859860184723755 / 316912650057057350374175801344 : ℚ) :=
    ⟨_, rfl⟩
  rw [← hll] at vL
  have vH' : val (d64 F64.Inst.En.wL2H) = (N : ℝ) / 2 ^ 43 := by rw [vH, hNd]; norm_num
  have hN2 := hN.N_lt
  have hl2q := hN.l2
  have hl2q' := hN.l2l_le
  rw [← hll] at hl2q hl2q'
  rw [show (646456993 : ℕ) = N from hNd.symm] at hN2 hl2q
  have hl2 : |(N : ℝ) / 2 ^ 43 + l2l - L / 4096| ≤ 1 / 2 ^ 96 := by
    obtain ⟨b1, b2⟩ := log10_2_lohi
    rw [← hLd] at b1 b2
    have j1 : (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) - 1 / 2 ^ 96 ≤ (N : ℝ) / 2 ^ 43 + l2l := by
      have := (Rat.cast_le (K := ℝ)).2 hl2q.1; push_cast at this; exact this
    have j2 : (N : ℝ) / 2 ^ 43 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) + 1 / 2 ^ 96 := by
      have := (Rat.cast_le (K := ℝ)).2 hl2q.2; push_cast at this; exact this
    rw [abs_le]; constructor <;> linarith only [j1, j2, b1, b2]
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 43 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2q'; push_cast at this; exact this
  have hN30 : (N : ℝ) < 2 ^ 30 := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hXa : |X| ≤ 307 := hxa.le
  obtain ⟨inv, hinvd⟩ : ∃ q : ℚ, q = (7480317065143153 / 549755813888 : ℚ) := ⟨_, rfl⟩
  rw [← hinvd] at hinv vI
  have hIa : |(inv : ℝ)| ≤ 13607 := by
    rw [hinvd, abs_of_nonneg (by push_cast; norm_num)]; push_cast; norm_num
  have hXC : |X * inv| ≤ 4190000 := (pm hXa hIa).trans (by norm_num)
  obtain ⟨k, hka, hkXC, hkdf, hkdv, hmod⟩ := Mathri.Exp.mulSH_spec m hx fI vI hXC
  replace hkdf : Fin64 (a10nKd m x) := hkdf
  replace hkdv : val (a10nKd m x) = k := hkdv
  replace hmod : (ExecFloat.Binary.toNatBits (a10nS m x) : ℤ) % 4503599627370496 =
    2251799813685248 + k := hmod
  set Y := X * (Real.log 10 / Real.log 2) with hYd
  have hY : X = L * Y := by
    rw [hYd, hLd]
    have : Real.log 10 ≠ 0 := ne_of_gt log10_pos
    have : Real.log 2 ≠ 0 := ne_of_gt Mathri.Real.log2_pos
    field_simp
  have hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 28 := by
    have h1 : |X * inv - X * (4096 * (Real.log 10 / Real.log 2))| ≤ 307 * (1 / 2 ^ 39) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (k : ℝ) - 4096 * Y = ((k : ℝ) - X * inv) +
        (X * inv - X * (4096 * (Real.log 10 / Real.log 2))) := by rw [hYd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkXC, h1]
  have hk1 : -4403200 ≤ k := by
    have : (-4403200 : ℝ) ≤ k := by have := (abs_le.1 hka).1; linarith only [this]
    exact_mod_cast this
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) ≤ 4194304 := by have := (abs_le.1 hka).2; linarith only [this]
    exact_mod_cast this
  have hzt : |X - k * L / 4096| ≤ 1 / 13600 := by
    have e : X - k * L / 4096 = L / 4096 * (4096 * Y - k) := by rw [hY]; ring
    rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 4096), abs_sub_comm]
    have := mul_le_mul (show L / 4096 ≤ 30103 / 100000 / 4096 by linarith only [hL2]) hk
      (abs_nonneg _) (by norm_num)
    linarith only [this]
  -- `p1 = kd·L2H`, exact
  have hkN : |(k : ℝ) * N| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hN0]
    have := mul_le_mul hka hN30.le hN0 (by norm_num); linarith only [this]
  have gp1 : OnGrid ((k : ℝ) * ((N : ℝ) / 2 ^ 43)) := by
    have hkN' : |((k * N : ℤ) : ℝ)| ≤ 2 ^ 53 := by push_cast; exact hkN
    rw [← Int.cast_abs] at hkN'
    have := onGrid_of_int_le (k * N) (-43) (by exact_mod_cast hkN') (by norm_num)
    rw [show ((k * N : ℤ) : ℝ) * 2 ^ (-43 : ℤ) = (k : ℝ) * ((N : ℝ) / 2 ^ 43) by
      push_cast; ring] at this
    exact this
  have hp1a : |(k : ℝ) * ((N : ℝ) / 2 ^ 43)| ≤ 2 ^ 11 := by
    rw [show (k : ℝ) * ((N : ℝ) / 2 ^ 43) = k * N / 2 ^ 43 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 43)]
    rw [div_le_iff₀ (by norm_num)]; linarith only [hkN]
  have fp1 := mulM_exact m hkdf fH (by
    rw [hkdv, vH']; exact big1023n (hp1a.trans (by norm_num))) (by rw [hkdv, vH']; exact gp1)
  rw [hkdv, vH'] at fp1
  obtain ⟨fp1, vp1⟩ := fp1
  -- `zh = x - p1`
  set zh0 := X - k * ((N : ℝ) / 2 ^ 43) with hzh0
  have ezh : zh0 = (X - k * L / 4096) + k * (L / 4096 - (N : ℝ) / 2 ^ 43) := by
    rw [hzh0]; ring
  have hd : |L / 4096 - (N : ℝ) / 2 ^ 43| ≤ 1 / 2 ^ 43 + 1 / 2 ^ 96 := by
    have e : L / 4096 - (N : ℝ) / 2 ^ 43 = -((N : ℝ) / 2 ^ 43 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have hzha : |zh0| ≤ 1 / 13400 := by
    rw [ezh]; refine (abs_add_le _ _).trans ?_
    have := pm hka hd; linarith only [this, hzt]
  obtain ⟨fzh, vzh⟩ := subM_spec m hx fp1 (by
    rw [vp1]; exact big1023n (hzha.trans (by norm_num)))
  rw [vp1] at vzh
  have hzh : a10nZh m x = ExecFloat.Binary.sub x
      (ExecFloat.Binary.mul (a10nKd m x) (d64 F64.Inst.En.wL2H) m) m := rfl
  rw [← hzh] at fzh vzh
  have hzhe : |val (a10nZh m x) - zh0| ≤ 3015 / 10000 / 2 ^ 64 := by
    by_cases hbig : 1 / 16384 ≤ |X|
    · have g : OnGrid zh0 := by
        obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-14)
          (by rw [show (2 : ℝ) ^ (-14 : ℤ) = 1 / 16384 by norm_num]; exact hbig)
        rw [show (-14 : ℤ) - 52 = -66 by norm_num] at hn
        have h66 : (2 : ℝ) ^ (-66 : ℤ) = 1 / 2 ^ 66 := by norm_num
        have e : zh0 = ((n - k * N * 2 ^ 23 : ℤ) : ℝ) * 2 ^ (-66 : ℤ) := by
          rw [hzh0, hXd, hn, h66]; push_cast; ring
        refine ⟨_, -66, e, ?_, by norm_num⟩
        have h := hzha
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-66 : ℤ)), h66] at h
        have hN53 : |((n - k * N * 2 ^ 23 : ℤ) : ℝ)| < 2 ^ 53 := by
          by_contra hc
          push Not at hc
          have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 66)
          norm_num at this h; linarith only [this, h]
        rw [← Int.cast_abs] at hN53; exact_mod_cast hN53
      rw [vzh, roundAtM_of_onGrid m g, sub_self, abs_zero]; norm_num
    · push Not at hbig
      have hXs : |X * inv| ≤ 9 / 10 := (pm hbig.le hIa).trans (by norm_num)
      have hk3 : |(k : ℝ)| ≤ 2 := by
        have := abs_le_of_sub hkXC; linarith only [this, hXs]
      have hs : |zh0| ≤ 1 / 13599 := by
        rw [ezh]; refine (abs_add_le _ _).trans ?_
        have := pm hk3 hd; linarith only [this, hzt]
      have h := weakM (by
        have := roundAtM_err m zh0
        rwa [← vzh] at this)
      linarith only [h, hs]
  have hzhv : |val (a10nZh m x)| ≤ 1 / 13399 := by
    have := abs_le_of_sub hzhe; linarith only [this, hzha]
  -- `p2 = kd·L2L`
  have hkl : |(k : ℝ) * l2l| ≤ 4190002 * (1 / 2 ^ 43) := pm hka hl2l
  obtain ⟨fp2, ep2, -⟩ := rm_mul (A := 4190002) (B := 1 / 2 ^ 43) m hkdf fL
    (by rw [hkdv]; exact hka) (by rw [vL]; exact hl2l) (by norm_num)
  have ep2' := weakM ep2
  rw [hkdv, vL] at ep2'
  set p2 := ExecFloat.Binary.mul (a10nKd m x) (d64 F64.Inst.En.wL2L) m with hp2d
  have ep2'' : |val p2 - k * l2l| ≤ 101 / 100 / 2 ^ 73 := by
    have h := mul_le_mul_of_nonneg_left hkl (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ep2', h]
  have hp2v : |val p2| ≤ 1 / 2 ^ 20 := by
    have := abs_le_of_sub ep2''; linarith only [this, hkl]
  -- `z`
  have hsa : |val (a10nZh m x) - val p2| ≤ 1 / 13000 := (abs_sub _ _).trans (by
    linarith only [hzhv, hp2v])
  obtain ⟨fz, vz⟩ := subM_spec m fzh fp2 (big1023n (hsa.trans (by norm_num)))
  have hz : a10nZ m x = ExecFloat.Binary.sub (a10nZh m x) p2 m := rfl
  rw [← hz] at fz vz
  have ez' := weakM (by
    have := roundAtM_err m (val (a10nZh m x) - val p2)
    rwa [← vz] at this)
  have hdl : |(k : ℝ) * (L / 4096 - ((N : ℝ) / 2 ^ 43 + l2l))| ≤ 4190002 * (1 / 2 ^ 96) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have hsz : |val (a10nZh m x) - val p2 - (X - k * L / 4096)| ≤
      3015 / 10000 / 2 ^ 64 + 1 / 2 ^ 72 := by
    have e : val (a10nZh m x) - val p2 - (X - k * L / 4096) =
        (val (a10nZh m x) - zh0) - (val p2 - k * l2l) +
          k * (L / 4096 - ((N : ℝ) / 2 ^ 43 + l2l)) := by rw [hzh0]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have := abs_sub (val (a10nZh m x) - zh0) (val p2 - k * l2l)
    linarith only [this, hzhe, ep2'', hdl]
  have hsa' : |val (a10nZh m x) - val p2| ≤ 1 / 13599 := by
    have := abs_le_of_sub hsz; linarith only [this, hzt]
  refine ⟨k, hk1, hk2, hk, hmod, fz, ?_, hzt⟩
  have h := abs_sub_le (val (a10nZ m x)) (val (a10nZh m x) - val p2) (X - k * L / 4096)
  have b1 := mul_le_mul_of_nonneg_left hsa' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  linarith only [h, ez', hsz, b1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The kernel without FMA in any mode.** -/
theorem a10KerNf_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 307) :
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((a10KerNf m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (a10KerNf m x).1 ∧ Fin64 (a10KerNf m x).2.1 ∧
      1 ≤ val (a10KerNf m x).1 ∧ val (a10KerNf m x).1 ≤ 2 ∧
      |val (a10KerNf m x).2.1| ≤ val (a10KerNf m x).1 / 2 ^ 12 ∧
      |val (a10KerNf m x).1 + val (a10KerNf m x).2.1 -
          (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie)| ≤
        27 * val (a10KerNf m x).1 / 2 ^ 66 := by
  have hI := F64.Inst.inst
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  replace hB : E64Inst F64.Inst.En.E.W a1 a2 a3 a4 := hB
  obtain ⟨k, hk1, hk2, hk', hmod, hzf, hzz, hzt⟩ := a10nRed m hx hxa
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (a10nS m x)) k hk1 hk2 hmod
  obtain ⟨hl0, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  have t0 : tabF F64.Inst.En.E.W.T0h (a10nSB m x >>> 6) = tabW F64.Inst.En.E.W.T0h i0 := by
    unfold tabF a10nSB; rw [hl0, hx0]
  have t0' : tabF F64.Inst.En.E.W.T0l (a10nSB m x >>> 6) = tabW F64.Inst.En.E.W.T0l i0 := by
    unfold tabF a10nSB; rw [hl1, hx0]
  have t1 : tabF F64.Inst.En.E.W.T1h (a10nSB m x) = tabW F64.Inst.En.E.W.T1h i1 := by
    unfold tabF a10nSB; rw [hl0', hx1]
  have t1' : tabF F64.Inst.En.E.W.T1l (a10nSB m x) = tabW F64.Inst.En.E.W.T1l i1 := by
    unfold tabF a10nSB; rw [hl1', hx1]
  set tt := acnTT m (tabW F64.Inst.En.E.W.T0h i0) (tabW F64.Inst.En.E.W.T0l i0)
    (tabW F64.Inst.En.E.W.T1h i1) (tabW F64.Inst.En.E.W.T1l i1) with httd
  set z := a10nZ m x with hzd
  have hK : a10KerNf m x = (tt.1, a10nFl m tt.1 tt.2 (a10nW m z), a10nSB m x) := by
    simp only [a10KerNf]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ :=
    Mathri.Exp.acnTab_prod hB m (by decide +kernel) hi0 hi1
  rw [← httd] at fth ftl h1 h2 htl hH
  set th := tt.1
  set tl := tt.2
  set zt := val x - k * (Real.log 2 / Real.log 10) / 4096 with hztd
  have hz : |val z| ≤ 1 / 13590 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  -- the polynomial
  obtain ⟨r1, r2, r3, r4⟩ := e10_coeffs hI.c1 hI.c2 hI.c3 hI.c4
  obtain ⟨hL0, hLhi, hLa, q1, q2, q3, q4⟩ := a10_coeffs r1 r2 r3 r4
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  replace f1 : Fin64 (d64 F64.Inst.En.E.wC1) := f1
  replace f2 : Fin64 (d64 F64.Inst.En.E.wC2) := f2
  replace f3 : Fin64 (d64 F64.Inst.En.E.wC3) := f3
  replace f4 : Fin64 (d64 F64.Inst.En.E.wC4) := f4
  replace v1 : val (d64 F64.Inst.En.E.wC1) = _ := v1
  replace v2 : val (d64 F64.Inst.En.E.wC2) = _ := v2
  replace v3 : val (d64 F64.Inst.En.E.wC3) = _ := v3
  replace v4 : val (d64 F64.Inst.En.E.wC4) = _ := v4
  have b1 : |val (d64 F64.Inst.En.E.wC1)| ≤ 3 := by rw [v1]; linarith only [q1]
  have b2 : |val (d64 F64.Inst.En.E.wC2)| ≤ 3 := by rw [v2]; linarith only [q2]
  have b3 : |val (d64 F64.Inst.En.E.wC3)| ≤ 3 := by rw [v3]; linarith only [q3]
  have b4 : |val (d64 F64.Inst.En.E.wC4)| ≤ 3 := by rw [v4]; linarith only [q4]
  obtain ⟨g1, e1, a1'⟩ := rm_mul m hzf f4 hz1 b4 (by norm_num)
  obtain ⟨g2, e2, a2'⟩ := rm_add m f3 g1 b3 a1' (by norm_num)
  obtain ⟨g3, e3, a3'⟩ := rm_mul m hzf g2 hz1 a2' (by norm_num)
  obtain ⟨g4, e4, a4'⟩ := rm_add m f2 g3 b2 a3' (by norm_num)
  obtain ⟨g5, e5, a5'⟩ := rm_mul m hzf g4 hz1 a4' (by norm_num)
  obtain ⟨gp, ep, a6'⟩ := rm_add m f1 g5 b1 a5' (by norm_num)
  set P := ExecFloat.Binary.add (d64 F64.Inst.En.E.wC1) (ExecFloat.Binary.mul z
    (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC2) (ExecFloat.Binary.mul z
      (ExecFloat.Binary.add (d64 F64.Inst.En.E.wC3)
        (ExecFloat.Binary.mul z (d64 F64.Inst.En.E.wC4) m) m) m) m) m) m with hPd
  have W1 := weakM e1
  have W2 := weakM e2
  have W3 := weakM e3
  have W4 := weakM e4
  have W5 := weakM e5
  have W6 := weakM ep
  rw [v4] at W1
  rw [v3] at W2
  rw [v2] at W4
  rw [v1] at W6
  obtain ⟨hPP, hPa⟩ := a10nP_real hz q1 (q2.trans (by norm_num)) (q3.trans (by norm_num))
    (q4.trans (by norm_num)) W1 W2 W3 W4 W5 W6
  have hE := a10Approx hz hLa r1 r2 r3 r4
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hPb : |val P| ≤ 3 := by
    have := abs_le_of_sub hPP; linarith only [this, hPa]
  obtain ⟨gw, ew, -⟩ := rm_mul m hzf gp hz1 hPb (by norm_num)
  have hwe : a10nW m z = ExecFloat.Binary.mul z P m := rfl
  rw [← hwe] at gw ew
  have Ww := weakM ew
  have hwb : |val (a10nW m z)| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (pm hz1 hPb) (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have := abs_le_of_sub Ww
    have h3 : |val z * val P| ≤ 1 / 4000 := (pm hz hPb).trans (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, h3, h4]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨ga, ea, aa⟩ := rm_mul m fth gw htha hwb (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rm_mul m ftl gw htla hwb (by norm_num)
  obtain ⟨gc, ec, ac⟩ := rm_add m ftl gb htla ab (by norm_num)
  obtain ⟨gfl, efl, -⟩ := rm_add m ga gc aa ac (by norm_num)
  have hfl : a10nFl m th tl (a10nW m z) = ExecFloat.Binary.add
      (ExecFloat.Binary.mul th (a10nW m z) m)
      (ExecFloat.Binary.add tl (ExecFloat.Binary.mul tl (a10nW m z) m) m) m := rfl
  rw [← hfl] at gfl efl
  obtain ⟨hm1, hm2⟩ := a10nMain_real h1 htl hH hz hzz hzt hL0 hLhi hPP hPa hE Ww (weakM ea)
    (weakM eb) (weakM ec) (weakM efl)
  -- `x·log2 10 - ie = i0/64 + i1/4096 + zt·log2 10`, and `2^(zt·log2 10) = e^(zt·log 10)`
  have hL20 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x * (Real.log 10 / Real.log 2) - ie =
      (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt * (Real.log 10 / Real.log 2) := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * Real.exp (zt * Real.log 10) := by
    have e10 : (10 : ℝ) ^ zt = Real.exp (zt * Real.log 10) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, ← exp10_eq_two_rpow zt, e10]
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨g1, g2'⟩ := log2_10_mem
  have hzt2 : |zt * (Real.log 10 / Real.log 2)| ≤ 1 / 4000 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.log 10 / Real.log 2 by linarith only [g1])]
    have := mul_le_mul hzt g2'.le (by linarith only [g1]) (by norm_num)
    linarith only [this]
  obtain ⟨hz3, hz4⟩ := abs_le.1 hzt2
  have hXa : |val x * (Real.log 10 / Real.log 2)| ≤ 10199 / 10 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.log 10 / Real.log 2 by linarith only [g1])]
    have := mul_le_mul hxa.le g2'.le (by linarith only [g1]) (by norm_num)
    linarith only [this]
  obtain ⟨hXa1, hXa2⟩ := abs_le.1 hXa
  refine ⟨ie, ?_, ?_, hsc, fth, gfl, h1, h2, hm2, ?_⟩
  · have : (-1023 : ℝ) < ie := by linarith only [hX, hXa1, hi0r, hi1r, hz4]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  · have : (ie : ℝ) < 1022 := by linarith only [hX, hXa2, hi0p, hi1p, hz3]
    have : ie < (1022 : ℤ) := by exact_mod_cast this
    omega
  · rw [h2X]; exact hm1

end Mathri.Exp10
