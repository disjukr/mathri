/-
The error `ab - RN(ab)` of a product, by one fused operation or by Dekker's product
(`Mathri.F64.TwoProd`), as `Mathri.F64.FmaChoice` says. A kernel written and proved with `prodE` under
`variable [FmaChoice]` serves the build with FMA and the one without: its programs fix the choice, with
`FmaChoice.yes` or `FmaChoice.no`. The theorems on `prodE` are those on `dkP`, name by name; the fused operation
satisfies each of them.
-/
module

public import Mathri.F64.TwoProd
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option linter.concreteInstances false

/-- Whether the products' errors are fused. -/
class FmaChoice where
  fma : Bool

abbrev FmaChoice.yes : FmaChoice := ⟨true⟩
abbrev FmaChoice.no : FmaChoice := ⟨false⟩

variable [FmaChoice]

/-- What the names of the C functions of a kernel end in: `_nf` without FMA. -/
def nfSfx : String := if FmaChoice.fma then "" else "_nf"

/-- `ab - p`, for `p = RN(ab)` or near it. -/
def prodE (a b p : Binary64) : Binary64 :=
  if FmaChoice.fma then ExecFloat.Binary.fma a b (-p) else dkP a b p

/-- `prodE a b p`. -/
def prodECall {Γ : List Mathri.IR.Ty} (a b p : Mathri.IR.Exp Γ .f64) : Mathri.IR.Exp Γ .f64 :=
  if FmaChoice.fma then .fma64 a b (.neg64 p) else dkPCall a b p

theorem prodECall_eval {Γ : List Mathri.IR.Ty} (a b p : Mathri.IR.Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Mathri.IR.Env Γ) :
    (prodECall a b p).evalP pool ρ = prodE (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ) := by
  unfold prodECall prodE
  split_ifs
  · rfl
  · exact dkPCall_eval a b p pool ρ

omit [FmaChoice] in
/-- The fused operation is exact where the error is a binary64. -/
private theorem fma_err {a b p : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fp : Fin64 p)
    {e : Binary64} (fe : Fin64 e) (he : val e = val a * val b - val p) (hr : |val e| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b (-p)) ∧
      val (ExecFloat.Binary.fma a b (-p)) = val a * val b - val p := by
  have h : val a * val b + val (-p) = val e := by rw [val_neg fp, he]; ring
  have f := fma_fin fa fb (neg_fin fp) (by rw [h]; exact hr)
  exact ⟨f, by rw [fma_exact f (by rw [h]; exact onGrid_val fe), h, he]⟩

omit [FmaChoice] in
private theorem err_le {x : ℝ} (h : |x| ≤ 2 ^ (1000 : ℤ)) :
    |x - Model.roundAt fmt x| ≤ 2 ^ (1023 : ℤ) := by
  have r := round_err x
  rw [abs_sub_comm] at r
  have hη : η ≤ 1 := by norm_num [η]
  have hu : u * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right (by norm_num [u]) (abs_nonneg _)
  have big : (2 : ℝ) ^ (1000 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
  linarith only [r, hη, hu, big, h]

/-- **The error exactly**, for `2^-484 ≤ |a|, |b| ≤ 2^500` with `|ab| ≤ 2^1000`. -/
theorem prodE_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (prodE a b (a * b)) ∧
      val (prodE a b (a * b)) = val a * val b - val (a * b) := by
  obtain ⟨f1, f2, v⟩ := dkP_spec fa fb ha0 ha1 hb0 hb1 hab
  unfold prodE
  split_ifs
  · exact ⟨f1, fma_err fa fb f1 f2 v (by rw [v, mul_val f1]; exact err_le hab)⟩
  · exact ⟨f1, f2, v⟩

/-- A zero factor. -/
theorem prodE_zero {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| < 2 ^ (65 : ℤ))
    (hb : |val b| < 2 ^ (65 : ℤ)) (h0 : val a = 0 ∨ val b = 0) :
    Fin64 (a * b) ∧ Fin64 (prodE a b (a * b)) ∧ val (prodE a b (a * b)) = 0 ∧ val (a * b) = 0 := by
  obtain ⟨f1, f2, v, vp⟩ := dkP_zero fa fb ha hb h0
  unfold prodE
  split_ifs
  · have e : val a * val b - val (a * b) = 0 := by
      rw [vp, sub_zero]; exact mul_eq_zero.2 h0
    obtain ⟨f, w⟩ := fma_err fa fb f1 f2 (v.trans e.symm) (by rw [v, abs_zero]; positivity)
    exact ⟨f1, f, w.trans e, vp⟩
  · exact ⟨f1, f2, v, vp⟩

/-- `prodE a b c = RN(ab - c)` for `c` near `ab`. -/
theorem prodE_resid {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hc : |val a * val b - val c| ≤ 1 / 2 ^ 49 * |val a * val b|) :
    Fin64 (prodE a b c) ∧ val (prodE a b c) = Model.roundAt fmt (val a * val b - val c) := by
  unfold prodE
  split_ifs
  · have h : val a * val b + val (-c) = val a * val b - val c := by rw [val_neg fc]; ring
    have m : |val a * val b| ≤ 2 ^ (500 : ℤ) * 2 ^ (500 : ℤ) := by
      rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (by positivity)
    have big : (1 : ℝ) / 2 ^ 49 * (2 ^ (500 : ℤ) * 2 ^ (500 : ℤ)) ≤ 2 ^ (1023 : ℤ) := by norm_num
    have f := fma_fin fa fb (neg_fin fc) (by
      rw [h]; exact (hc.trans (mul_le_mul_of_nonneg_left m (by positivity))).trans big)
    exact ⟨f, by rw [fma_val f, h]⟩
  · exact dkP_resid fa fb fc ha0 ha1 hb0 hb1 hc

/-- **Factors up to `2^64`** and a product up to `2^11`: within `2^-300` of the error. -/
theorem prodE_near {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ (64 : ℤ))
    (hb : |val b| ≤ 2 ^ (64 : ℤ)) (hab : |val a * val b| ≤ 2 ^ (11 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (prodE a b (a * b)) ∧
      |val (prodE a b (a * b)) - (val a * val b - val (a * b))| ≤ 1 / 2 ^ 300 := by
  obtain ⟨f1, f2, v⟩ := dkP_near fa fb ha hb hab
  have b500 : (2 : ℝ) ^ (64 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b1000 : (2 : ℝ) ^ (11 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  by_cases h0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a| ∧ (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|
  · obtain ⟨g1, g2, w⟩ := prodE_spec fa fb h0.1 (ha.trans b500) h0.2 (hb.trans b500) (hab.trans b1000)
    exact ⟨g1, g2, by rw [w, sub_self, abs_zero]; positivity⟩
  unfold prodE
  split_ifs
  · have hη : η ≤ 1 / 2 ^ 1000 := by
      show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000; norm_num
    have hu : u ≤ 1 := by norm_num [u]
    have m : |val a * val b| ≤ 2 ^ (-484 : ℤ) * 2 ^ (64 : ℤ) := by
      rw [abs_mul]
      by_cases h1 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|
      · rw [mul_comm]
        exact mul_le_mul (not_le.1 fun h => h0 ⟨h1, h⟩).le ha (abs_nonneg _) (by positivity)
      · exact mul_le_mul (not_le.1 h1).le hb (abs_nonneg _) (by positivity)
    have r := round_err (val a * val b)
    rw [← mul_val f1] at r
    have big : (2 : ℝ) ^ (-484 : ℤ) * 2 ^ (64 : ℤ) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 400 := by norm_num
    have top : (1 : ℝ) / 2 ^ 400 ≤ 2 ^ (1023 : ℤ) := by norm_num
    have fin : (1 : ℝ) / 2 ^ 400 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
    clear hab ha hb h0 b500 b1000 v
    generalize (2 : ℝ) ^ (-484 : ℤ) * 2 ^ (64 : ℤ) = Q at *
    generalize (1 : ℝ) / 2 ^ 1000 = T at *
    generalize (1 : ℝ) / 2 ^ 400 = R at *
    generalize (1 : ℝ) / 2 ^ 300 = S at *
    have z : |val a * val b + val (-(a * b))| ≤ R := by
      rw [val_neg f1, ← sub_eq_add_neg, abs_sub_comm]
      have := mul_le_mul_of_nonneg_right hu (abs_nonneg (val a * val b))
      linarith only [r, this, hη, m, big]
    have f := fma_fin fa fb (neg_fin f1) (z.trans top)
    refine ⟨f1, f, ?_⟩
    have r2 := round_err (val a * val b + val (-(a * b)))
    rw [← fma_val f] at r2
    have e : val a * val b - val (a * b) = val a * val b + val (-(a * b)) := by rw [val_neg f1]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hu (abs_nonneg (val a * val b + val (-(a * b))))
    linarith only [r2, this, hη, z, fin]
  · exact ⟨f1, f2, v⟩

end Mathri.F64
