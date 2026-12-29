/-
`lnPair` on every normal `X > 0`, `1` and its neighbours included, within `118·2^-69·|log X|` (`lnPair_all`).
-/
module

public import Mathri.Special.F64.LnPair
import Mathri.Asinh.F64.Kernel
import Mathri.Asinh.F64.CR.NoFma.Ziv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem m0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x = 0) :
    Fin64 (x * y) ∧ val (x * y) = 0 := by
  have e : val x * val y = 0 := by rw [h, zero_mul]
  obtain ⟨f, v⟩ := mul_ok fx fy (by rw [e]; norm_num)
  exact ⟨f, by rw [v, e, roundAt_of_onGrid onGrid_zero]⟩

private theorem fma0 {x y c : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fc : Fin64 c) (h : val x = 0)
    (hc : val c = 0) : Fin64 (ExecFloat.Binary.fma x y c) ∧ val (ExecFloat.Binary.fma x y c) = 0 := by
  have e : val x * val y + val c = 0 := by rw [h, hc, zero_mul, zero_add]
  have f := fma_fin fx fy fc (by rw [e, abs_zero]; exact (two_zpow_pos _).le)
  exact ⟨f, by rw [fma_val f, e, roundAt_of_onGrid onGrid_zero]⟩

/-- **The pair** against `log X`. -/
theorem lnPair_all (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) :
    Fin64 (lnPair b W X).1 ∧ Fin64 (lnPair b W X).2 ∧
      |val (lnPair b W X).1 + val (lnPair b W X).2 - Real.log (val X)| ≤ 118 / 2 ^ 69 * |Real.log (val X)| ∧
      |val (lnPair b W X).2| ≤ 3 / 2 ^ 13 * |Real.log (val X)| := by
  have hy1 := Mathri.Asinh.abs_logb2_normal fX hlo
  have hlog : Real.log (val X) = Real.logb 2 (val X) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  have hΛ0 := Mathri.Real.log2_pos
  have hΛ2 := Mathri.Real.log2_gt
  have hya : |Real.log (val X)| = |Real.logb 2 (val X)| * Real.log 2 := by
    rw [hlog, abs_mul, abs_of_pos hΛ0]
  have hy0 := abs_nonneg (Real.logb 2 (val X))
  have hℓ0 := abs_nonneg (Real.log (val X))
  have hyl : |Real.logb 2 (val X)| ≤ 3 / 2 * |Real.log (val X)| := by
    have := mul_le_mul_of_nonneg_left hΛ2.le hy0
    linarith only [this, hya, hy0]
  cases b
  · obtain ⟨g1, g2, k1, k2, hz⟩ := Mathri.Asinh.lnKerD_spec hI fX hlo
    simp only [lnPair, Bool.false_eq_true, ite_false]
    rcases hz with hz | hy
    · rw [hz, abs_zero, mul_zero] at k1 k2
      have l0 := abs_nonpos_iff.1 k2
      have h0 := abs_nonpos_iff.1 k1
      rw [l0, add_zero, sub_zero] at h0
      obtain ⟨f1, v1, f2, v2⟩ := lnHeadD_zero g1 g2 h0 l0
      have : Real.log (val X) = 0 := by rw [hlog, hz, zero_mul]
      refine ⟨f1, f2, ?_, ?_⟩
      · rw [v1, v2, this]; simp
      · rw [v2, this]; simp
    · obtain ⟨f1, f2, s, d, -⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
      rw [← hlog] at s
      refine ⟨f1, f2, s.trans ?_, d.trans ?_⟩
      · linarith only [hℓ0]
      · linarith only [hyl]
  · obtain ⟨g1, g2, k1, k2, hz⟩ := Mathri.Asinh.lnKer_spec hI fX hlo
    obtain ⟨fH, fLo, -⟩ := lnw64_spec
    simp only [lnPair, ite_true]
    rcases hz with hz | hy
    · rw [hz, abs_zero, mul_zero] at k1 k2
      have l0 := abs_nonpos_iff.1 k2
      have h0 := abs_nonpos_iff.1 k1
      rw [l0, add_zero, sub_zero] at h0
      have : Real.log (val X) = 0 := by rw [hlog, hz, zero_mul]
      obtain ⟨f1, v1⟩ := m0 g1 fH h0
      obtain ⟨f2, v2⟩ := fma0 g1 fH (neg_fin f1) h0 (by rw [val_neg f1, v1, neg_zero])
      obtain ⟨f3, v3⟩ := fma0 g1 fLo f2 h0 v2
      obtain ⟨f4, v4⟩ := fma0 g2 fH f3 l0 v3
      refine ⟨f1, f4, ?_, ?_⟩
      · simp only [lnHead]; rw [v1, v4, this]; simp
      · simp only [lnHead]; rw [v4, this]; simp
    · obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
      rw [← hlog] at s1 s2 s3
      set h := (l64Ker W X (d64 w1024)).1
      set l := (l64Ker W X (d64 w1024)).2
      set ℓ := Real.log (val X)
      have hℓ1 : |ℓ| ≤ 1074 := by
        rw [hya]
        exact (mul_le_mul hy1 (Mathri.Real.log2_lt.le.trans (by norm_num : _ ≤ (1 : ℝ))) hΛ0.le (by norm_num)).trans
          (by norm_num)
      have hℓ2 : 1 / 2 ^ 55 ≤ |ℓ| := by
        have := mul_le_mul hy hΛ2.le (by norm_num) hy0
        rw [hya]; linarith only [this]
      have ht := abs_add_le (val l * val (d64 wLnH)) (val (lnHead h).2)
      have fd : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) :=
        fma_fin g2 fH f2 (big1023 (by linarith only [ht, s2, s3, hℓ1, hℓ0]))
      have ed := rn_err (val l * val (d64 wLnH) + val (lnHead h).2)
      rw [← fma_val fd] at ed
      have tiny : (1 : ℝ) / 2 ^ 200 ≤ |ℓ| / 2 ^ 140 := by
        rw [le_div_iff₀ (by norm_num)]; linarith only [hℓ2]
      refine ⟨f1, fd, ?_, ?_⟩
      · have e := abs_add_le (val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - ℓ)
          (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) -
            (val l * val (d64 wLnH) + val (lnHead h).2))
        rw [show val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - ℓ +
          (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) -
            (val l * val (d64 wLnH) + val (lnHead h).2)) =
          val (lnHead h).1 + val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - ℓ by ring] at e
        linarith only [e, s1, s2, s3, ed, ht, tiny, hℓ0]
      · have e := abs_le_of_sub ed
        linarith only [e, s2, s3, ht, tiny, hℓ0]

end Mathri.Special.RelEntr.F64
