/-
`x·y + z` with or without FMA (`Mathri.F64.ma`) in the degree functions, whose values are up to 180: the error on
operands with an error (`ad_maB`), on exact operands (`ad_ma`), and where the sum is below 2 (`ad_maH`), by half
an ulp there.
-/
module

public import Mathri.F64.MulAdd
import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F64.PnEst
import Mathri.F64.Near

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `ma` on inexact operands. -/
theorem ad_maB (m : Bool) {a b c : Binary64} {A B C EA EB EC MA MB MC M E : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (ec : |val c - C| ≤ EC)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC) (hM : MA * MB + MC ≤ M)
    (hE : (MA + EA) * EB + MB * EA + EC + (2001 / 1000 * ((MA + EA) * (MB + EB)) + (MC + EC)) / 2 ^ 53 +
      4 / 2 ^ 200 ≤ E)
    (hbig : (MA + EA) * (MB + EB) + (MC + EC) ≤ 2 ^ 30) :
    Fin64 (ma m a b c) ∧ |val (ma m a b c) - (A * B + C)| ≤ E ∧ |A * B + C| ≤ M := by
  have hEA : 0 ≤ EA := (abs_nonneg _).trans ea
  have hEB : 0 ≤ EB := (abs_nonneg _).trans eb
  have hEC : 0 ≤ EC := (abs_nonneg _).trans ec
  have hMA : 0 ≤ MA := (abs_nonneg _).trans hA
  have hMB : 0 ≤ MB := (abs_nonneg _).trans hB
  have hMC : 0 ≤ MC := (abs_nonneg _).trans hC
  have hP : 0 ≤ (MA + EA) * (MB + EB) := by positivity
  cases m with
  | true =>
    exact sq_fmaB fa fb fc ea eb ec hA hB hC hM (by linarith only [hE, hP]) (hbig.trans (by norm_num))
  | false =>
    obtain ⟨fp, ep, bp⟩ := sq_mulB fa fb ea eb hA hB le_rfl le_rfl
      (by linarith only [hbig, hMC, hEC, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 60)])
    have e : MA * MB + ((MA + EA) * EB + MB * EA) = (MA + EA) * (MB + EB) := by ring
    have h30 : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
    have h60 : (2 : ℝ) ^ 60 = 1152921504606846976 := by norm_num
    generalize (MA + EA) * (MB + EB) = P at *
    generalize (MA + EA) * EB + MB * EA = D at *
    exact sq_addB fp fc ep ec bp hC hM (by linarith only [hE, hP, e]) (by linarith only [hbig, hP, e, h30, h60, hMC, hEC])

/-- `ma` on exact operands. -/
theorem ad_ma (m : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hbig : A * B + C ≤ 2 ^ 30) :
    Fin64 (ma m a b c) ∧ |val (ma m a b c) - (val a * val b + val c)| ≤
      (2001 / 1000 * |val a * val b| + |val c|) / 2 ^ 53 + 4 / 2 ^ 200 ∧
      |val (ma m a b c)| ≤ 4 * (A * B + C) + 3 := by
  have hP := pm hA hB
  have h30 : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
  have h64 : (2 : ℝ) ^ 64 = 18446744073709551616 := by norm_num
  have hC0 := (abs_nonneg _).trans hC
  have hP0 := (abs_nonneg _).trans hP
  have k := abs_add_le (val a * val b) (val c)
  have t0 := abs_nonneg (val a * val b)
  cases m with
  | true =>
    obtain ⟨f, e, bb⟩ := rn_fma fa fb fc hA hB hC (hbig.trans (by norm_num))
    refine ⟨f, ?_, by change |val (ExecFloat.Binary.fma a b c)| ≤ _; linarith only [bb, hC0, hP0]⟩
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    linarith only [weaken_η e, k, t0]
  | false =>
    obtain ⟨fp, ep, bp⟩ := rn_mul fa fb hA hB (by linarith only [hbig, hC0, h30, h64])
    obtain ⟨f, e, bb⟩ := rn_add fp fc bp hC (by linarith only [hbig, hC0, hP0, h30, h64])
    refine ⟨f, ?_, by change |val (a * b + c)| ≤ _; linarith only [bb, hC0, hP0]⟩
    change |val (a * b + c) - _| ≤ _
    replace ep := weaken_η ep; replace e := weaken_η e
    have k1 := abs_add_le (val (a * b)) (val c)
    have k2 := abs_le_of_sub ep
    have k3 := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at k3
    linarith only [k1, k2, k3, ep, e, t0]

/-- `ma` where the sum is below 2: half an ulp for it. -/
theorem ad_maH (m : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hbig : A * B + C ≤ 2 ^ 30)
    (hs : |val a * val b + val c| ≤ 19 / 10) :
    Fin64 (ma m a b c) ∧ |val (ma m a b c) - (val a * val b + val c)| ≤
      (|val a * val b| + 1) / 2 ^ 53 + 1 / 2 ^ 200 := by
  have hP := pm hA hB
  have hh : ∀ v : ℝ, |v| ≤ 195 / 100 → |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 53 := fun v hv =>
    (rnd_half 1 (by norm_num) (lt_of_le_of_lt hv (by norm_num))).trans (by norm_num)
  have h30 : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
  have h64 : (2 : ℝ) ^ 64 = 18446744073709551616 := by norm_num
  have hC0 := (abs_nonneg _).trans hC
  have t0 := abs_nonneg (val a * val b)
  refine ⟨(ad_ma m fa fb fc hA hB hC hbig).1, ?_⟩
  cases m with
  | true =>
    have f := (ad_ma true fa fb fc hA hB hC hbig).1
    change Fin64 (ExecFloat.Binary.fma a b c) at f
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val f]
    have := hh _ (hs.trans (by norm_num))
    linarith only [this, t0]
  | false =>
    have f := (ad_ma false fa fb fc hA hB hC hbig).1
    change Fin64 (a * b + c) at f
    obtain ⟨fp, ep, -⟩ := rn_mul fa fb hA hB (by linarith only [hbig, hC0, h30, h64])
    replace ep := weaken_η ep
    change |val (a * b + c) - _| ≤ _
    have k3 := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at k3
    have k4 := abs_add_le (val (a * b) - val a * val b) (val a * val b + val c)
    rw [show val (a * b) - val a * val b + (val a * val b + val c) = val (a * b) + val c by ring] at k4
    have := hh (val (a * b) + val c) (by linarith only [k4, ep, hs, hP, hbig, hC0, h30])
    rw [← add_val f] at this
    linarith only [this, k3, ep]

end Mathri.Special.ArcDeg.F64
