/-
The model of `chi` on every binary64: the ranges by the word of `x` (`chiF_eq`), and the error at the finite `x > 0` (`chiF_spec`).
-/
module

public import Mathri.Special.Chi.F64.Fn
public import Mathri.Special.Chi.F64.Table
import Mathri.Special.Shi.F64.Rows
import Mathri.Special.Chi.F64.Cert.All
import Mathri.Special.Chi.F64.Cert.Pts
import Mathri.Special.Chi.F64.Cert.Rows2
import Mathri.Special.F64.LogCellWide
import Mathri.Special.Expint.F64.Ends
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Chi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow
  Mathri.Special.Shi.F64 Mathri.Special.Expint FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW nm wQ w8 wMin wInf wSgn subF sub_gen)

set_option exponentiation.threshold 2000

/-- The ranges. -/
theorem chiF_eq (b : Bool) (T T' : List (BitVec 64)) (W : L64Words) (K : Ker64) (x : Binary64) :
    chiF b T T' W K x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4033e00000000000 then hypDir b T (bw x) x
      else if 0x4036000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4086700000000000 then hypFar b T' K x
      else if 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000 then nearF b W x
      else if 0x4033e00000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4036000000000000 then hypMid b T' x
      else chiSlow b W x := by
  unfold chiF
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  exact ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => rfl

private theorem far : FarSame Table.hi := fun k hk => (Table.same.2 (9 + k) (by omega)).trans
  ((show RowSame Data.T Expint.F64.Data.T (128 + (9 + k)) (161 + k) by
    rw [show 128 + (9 + k) = 137 + k by omega]; exact Cert.All.far_rows k hk).trans (Expint.F64.Table.same _ (by omega)).symm)

set_option maxRecDepth 100000 in
private theorem rows (b : Bool) : ∀ j < 80, RowGood b Data.T chiR j := by
  intro j hj
  by_cases h : j = 16
  · subst h
    intro fx hx l r
    cases b
    · exact zero_ulp_wide false Cert.Ser.s_Chi8 Cert.Rows2.ok16 (K := 50) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows2.zok16
        Cert.Pts.runF Cert.Pts.okF fx hx l r
    · exact zero_ulp_wide true Cert.Ser.s_Chi8 Cert.Rows2.ok16 (K := 50) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows2.zok16
        Cert.Pts.runT Cert.Pts.okT fx hx l r
  · exact rowGood_of b Cert.Ser.s_Chi8 (Cert.All.lo_rows j hj h)

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {K : Ker64}

/-- **`chi` at every finite `x > 0`.** -/
theorem chiF_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hK : ChKerGood K) {x : Binary64} (fx : Fin64 x)
    (h0 : 0 < val x) : Close64 (chiF b Table.lo Table.hi W K x) (chiR (val x)) 0 := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc; have := (val_word_sign x fx).2.1 (not_lt.1 hc); linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have fl := sp64_fin_lt fx
  have cQ := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1
  have g22 := word_ge fx (c := 0x4036000000000000) (by norm_num)
  have c718 := (word_cmp fx (c := 0x4086700000000000) (by norm_num)).1
  have g718 := word_ge fx (c := 0x4086700000000000) (by norm_num)
  have gM := word_ge fx (c := 0x0010000000000000) (by norm_num)
  rw [waQ, abs_of_pos h0, hm] at cQ
  rw [wa22, abs_of_pos h0, hm] at g22
  rw [wa718, abs_of_pos h0, hm] at c718 g718
  rw [waMin, abs_of_pos h0, hm] at gM
  rw [hm] at fl
  have c0 : ∀ {z : Binary64} {r : ℝ}, Fin64 z ∧ |val z - r| ≤ ulp r → Close64 z r 0 := fun h =>
    .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩
  rw [chiF_eq]
  by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4033e00000000000
  · rw [ite_eq_left a1]
    exact c0 (hyp_lo b Table.same Cert.Ser.s_Chi23 Cert.All.hi_rows (rows b) fx a1.1 a1.2)
  rw [ite_eq_right a1]
  by_cases a2 : 0x4036000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4086700000000000
  · rw [ite_eq_left a2, chiR_eq_hyp h0]
    exact hyp_large b far (.inl rfl) hK fx (g22 (not_lt.2 a2.1)) (c718 a2.2).le
  rw [ite_eq_right a2]
  by_cases a3 : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000
  · rw [ite_eq_left a3]
    exact c0 (near_spec b hI fx (gM (not_lt.2 a3.1)) (cQ a3.2).le)
  rw [ite_eq_right a3]
  by_cases a5 : 0x4033e00000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4036000000000000
  · rw [ite_eq_left a5]
    exact c0 (hyp_mid b Table.same Cert.Ser.s_Chi23 Cert.All.hi_rows (rows b) fx a5.1 a5.2)
  rw [ite_eq_right a5]
  unfold chiSlow
  rw [bwn]
  by_cases a4 : ExecFloat.Binary.toNatBits x < wMin.toNat
  · rw [ite_eq_left a4, ite_eq_right (fun h => by
      have h2 := congrArg BitVec.toNat h
      rw [bwn] at h2
      exact h0.ne' ((val_word_sign x fx).2.2.2 (by rw [hm, h2]; rfl)))]
    have hx1 : val x ≤ 2 ^ (-1022 : ℤ) := by
      have := (abs_val_lt_of_word (x := x) (by rw [hm]; exact a4)).le
      rwa [abs_of_pos h0] at this
    have hx2 : val x ≤ 1 / 2 ^ 100 := hx1.trans (by
      rw [show (1 / 2 ^ 100 : ℝ) = 2 ^ (-100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have hv : chiR (val x) = cinR (val x) + Real.log (val x) - cR := by
      rw [chiR_eq_hyp h0, hypR_eq _ h0]; unfold cinR; push_cast; ring
    rw [hv]
    exact c0 (sub_gen b hI fx (cin_tiny h0.le hx2) h0 hx1)
  · have a4' : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x := not_lt.1 a4
    rw [ite_eq_right a4, ite_eq_left (by
      rw [show (wInf + 1#64).toNat = 0x7ff0000000000001 from rfl]; norm_num at fl; omega)]
    have hx := g718 (by omega)
    have hb := hyp_big (ε := 1) (.inl rfl) hx
    rw [← chiR_eq_hyp h0] at hb
    have p0 : (0 : ℝ) < 2 ^ 1024 := by positivity
    refine .inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 (p0.le.trans hb))]; rfl
    · rw [max64_def, abs_of_pos (p0.trans_le hb), zpow_zero, one_mul]
      have hu := ulp_ge (chiR (val x))
      have := mul_nonneg (two_zpow_pos (-53)).le (abs_nonneg (chiR (val x)))
      have p1 : (0 : ℝ) < 2 ^ 971 := by positivity
      linarith only [hb, hu, this, p1]

end Mathri.Special.Chi.F64
