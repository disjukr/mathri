/-
The model of `ci` on every binary64: the ranges by the word of `x` (`ciF_eq`), and the error at the finite `x > 0` (`ciF_spec`).
-/
module

public import Mathri.Special.Ci.F64.Fn
public import Mathri.Special.Ci.Spec
public import Mathri.Special.Ci.F64.Table
import Mathri.Special.Ci.F64.Huge
import Mathri.Special.Shi.F64.Rows
import Mathri.Special.Ci.F64.Cert.All
import Mathri.Special.Ci.F64.Cert.Pts
import Mathri.Special.Ci.F64.Cert.Rows2
import Mathri.Special.Ci.F64.Cert.Rows7
import Mathri.Special.Ci.F64.Cert.Rows9
import Mathri.Special.F64.LogCellWide
import Mathri.Special.F64.ZeroTop
import Mathri.Special.Expint.Gamma
import Mathri.Special.Expint.F64.Ends
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Ci.F64

-- `sin` and the quotient without FMA: one program serves both kinds of targets
attribute [local instance] Mathri.F64.FmaChoice.no

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Shi.F64
  Mathri.Special.Sinc.F64 Mathri.Special.Expint Mathri.Special.SinInt FloatLib.Floats
open Mathri.Special.Expint.F64 (topIdx bw ofW nm wQ w8 wMin wInf wSgn subF sub_gen)

set_option exponentiation.threshold 2000

/-- The ranges. -/
theorem ciF_eq (b : Bool) (T : List (BitVec 64)) (W : L64Words) (x : Binary64) :
    ciF b T W x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4020000000000000 then
        dirF b T (topIdx 0x3fd0#32 (bw x)) x
      else if 0x4020000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x43a0000000000000 then ciFar T b x
      else if 0x43a0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 then
        sdKF (bw x &&& 0x7fffffffffffffff#64)
      else if 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000 then nearF b W x
      else ciSlow b W x := by
  unfold ciF
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  exact ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => rfl

private theorem fins : ∀ j < 81, isFinW ((0x3fd0 + j) * 2 ^ 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The rows, the four beside the zeros of `Ci` apart. -/
private theorem rows (b : Bool) : ∀ j < 80, RowGood b Data.T ciR j := by
  intro j hj
  by_cases h1 : j = 19
  · subst h1
    intro fx hx l r
    cases b
    · exact zero_ulp_wide false Cert.Ser.ser Cert.Rows2.ok19 (K := 50) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows2.zok19
        Cert.Pts.runF19 Cert.Pts.okF19 fx hx l r
    · exact zero_ulp_wide true Cert.Ser.ser Cert.Rows2.ok19 (K := 50) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows2.zok19
        Cert.Pts.runT19 Cert.Pts.okT19 fx hx l r
  by_cases h2 : j = 58
  · subst h2
    intro fx hx l r
    rcases le_total (val _) (dq 0x400a800000000000 : ℝ) with g | g
    · exact top_ulp b Cert.Ser.ser Cert.Rows7.ok58f fx hx l g
    · replace l := g
      cases b
      · exact zero_ulp_wide false Cert.Ser.ser Cert.Rows7.ok58 (K := 48) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows7.zok58
          Cert.Pts.runF58 Cert.Pts.okF58 fx hx l r
      · exact zero_ulp_wide true Cert.Ser.ser Cert.Rows7.ok58 (K := 48) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows7.zok58
          Cert.Pts.runT58 Cert.Pts.okT58 fx hx l r
  by_cases h3 : j = 59
  · subst h3
    intro fx hx l r
    cases b
    · exact zero_ulp_wide false Cert.Ser.ser Cert.Rows7.ok59 (K := 48) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows7.zok59
        Cert.Pts.runF59 Cert.Pts.okF59 fx hx l r
    · exact zero_ulp_wide true Cert.Ser.ser Cert.Rows7.ok59 (K := 48) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows7.zok59
        Cert.Pts.runT59 Cert.Pts.okT59 fx hx l r
  by_cases h4 : j = 73
  · subst h4
    intro fx hx l r
    cases b
    · exact zero_ulp_wide false Cert.Ser.ser Cert.Rows9.ok73 (K := 47) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows9.zok73
        Cert.Pts.runF73 Cert.Pts.okF73 fx hx l r
    · exact zero_ulp_wide true Cert.Ser.ser Cert.Rows9.ok73 (K := 47) (N := 8) (by decide +kernel) (by norm_num) Cert.Rows9.zok73
        Cert.Pts.runT73 Cert.Pts.okT73 fx hx l r
  exact rowGood_of b Cert.Ser.ser (Cert.All.rows j hj h1 h2 h3 h4)

/-- `1/4 ≤ x < 8`. -/
private theorem dir (b : Bool) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4020000000000000) (hx : 1 / 4 ≤ val x) :
    Fin64 (dirF b Table.T (topIdx 0x3fd0#32 (bw x)) x) ∧ |val (dirF b Table.T (topIdx 0x3fd0#32 (bw x)) x) - ciR (val x)| ≤ ulp (ciR (val x)) := by
  obtain ⟨j, hj, hn⟩ : ∃ j < 80, ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3fd0 + j :=
    ⟨ExecFloat.Binary.toNatBits x / 2 ^ 48 - 0x3fd0, by omega, by omega⟩
  rw [idx_lo (j := j) (by rw [bwn]; exact hn)]
  obtain ⟨l, r⟩ := top_bounds fx (by linarith only [hx]) hn (by omega) (fins j (by omega)) (fins (j + 1) (by omega))
  rw [dirF_same (Table.same j hj)]
  exact rows b j hj fx hx l r

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem waE : wordAbs 0x43a0000000000000 = 2 ^ 59 := by unfold wordAbs; norm_num

private theorem tol_ge {v : ℝ} (h : ¬(8 ≤ v ∧ v < 2 ^ 120)) : tol64 v = ulp (ciR v) := ite_eq_right h

/-- **`ci` at every finite `x > 0`.** -/
theorem ciF_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 0 < val x) : Fin64 (ciF b Table.T W x) ∧ |val (ciF b Table.T W x) - ciR (val x)| ≤ tol64 (val x) := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc; have := (val_word_sign x fx).2.1 (not_lt.1 hc); linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have fl := sp64_fin_lt fx
  have cQ := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1
  have gQ := word_ge fx (c := 0x3fd0000000000000) (by norm_num)
  have g8 := word_ge fx (c := 0x4020000000000000) (by norm_num)
  have c8 := (word_cmp fx (c := 0x4020000000000000) (by norm_num)).1
  have cE := (word_cmp fx (c := 0x43a0000000000000) (by norm_num)).1
  have gE := word_ge fx (c := 0x43a0000000000000) (by norm_num)
  have gM := word_ge fx (c := 0x0010000000000000) (by norm_num)
  rw [waQ, abs_of_pos h0, hm] at cQ gQ
  rw [wa8, abs_of_pos h0, hm] at g8 c8
  rw [waE, abs_of_pos h0, hm] at cE gE
  rw [waMin, abs_of_pos h0, hm] at gM
  rw [hm] at fl
  rw [ciF_eq]
  by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4020000000000000
  · rw [ite_eq_left a1, tol_ge (fun h => absurd h.1 (not_le.2 (c8 a1.2)))]
    exact dir b fx a1.1 a1.2 (gQ (not_lt.2 a1.1))
  rw [ite_eq_right a1]
  by_cases a2 : 0x4020000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x43a0000000000000
  · rw [ite_eq_left a2]
    have k8 := g8 (not_lt.2 a2.1)
    have kE := cE a2.2
    obtain ⟨f, w, vw, e⟩ := ciFar_spec b Table.fg fx k8 kE.le
    refine ⟨f, ?_⟩
    rw [vw]
    unfold tol64
    rw [ite_eq_left ⟨k8, kE.trans (by norm_num)⟩]
    refine (rn_abs' e).trans (max_le_max le_rfl ?_)
    have q : 1 / 2 ^ 59 ≤ 1 / val x := one_div_le_one_div_of_le h0 kE.le
    rw [div_eq_mul_one_div (1 / 2 ^ 55 : ℝ)]
    generalize 1 / val x = q at *
    norm_num at q ⊢; linarith only [q]
  rw [ite_eq_right a2]
  by_cases a3 : 0x43a0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
  · rw [ite_eq_left a3]
    exact huge_spec fx (gE (not_lt.2 a3.1))
  rw [ite_eq_right a3]
  have lt8 : ExecFloat.Binary.toNatBits x < 0x3fd0000000000000 := by norm_num at fl; omega
  have lq := cQ lt8
  rw [tol_ge (fun h => absurd h.1 (not_le.2 (lq.trans (by norm_num))))]
  by_cases a4 : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000
  · rw [ite_eq_left a4]
    exact near_spec b hI fx (gM (not_lt.2 a4.1)) lq.le
  rw [ite_eq_right a4]
  unfold ciSlow
  rw [bwn]
  have a5 : ExecFloat.Binary.toNatBits x < wMin.toNat := by rw [show wMin.toNat = 0x0010000000000000 from rfl]; omega
  rw [ite_eq_left a5, ite_eq_right (fun h => by
    have h2 := congrArg BitVec.toNat h
    rw [bwn] at h2
    exact h0.ne' ((val_word_sign x fx).2.2.2 (by rw [hm, h2]; rfl)))]
  have hx1 : val x ≤ 2 ^ (-1022 : ℤ) := by
    have := (abs_val_lt_of_word (x := x) (by rw [hm]; exact a5)).le
    rwa [abs_of_pos h0] at this
  have hx2 : val x ≤ 1 / 2 ^ 100 := hx1.trans (by
    rw [show (1 / 2 ^ 100 : ℝ) = 2 ^ (-100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hv : ciR (val x) = cinR (val x) + Real.log (val x) - cR := by unfold cinR; rw [cR_eq_gamma]; ring
  rw [hv]
  exact sub_gen b hI fx (cin_tiny h0.le hx2) h0 hx1

end Mathri.Special.Ci.F64
