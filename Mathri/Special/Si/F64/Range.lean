/-
**`si` in binary64 keeps its promise** (`siF_spec`), for every faithful sine and cosine.
-/
module

public import Mathri.Special.Si.Spec
public import Mathri.Special.Si.F64.Fn
public import Mathri.Special.Si.F64.Table
public import Mathri.Special.Sincos.Spec
import Mathri.Special.Shi.F64.Rows
import Mathri.Special.Si.F64.Cert.All
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.PHR
import Mathri.Cos.F64.Lower
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 Mathri.Special.SinInt
  FloatLib.Floats
open Mathri.Special.Shi.F64 (subW bwn ofW_bw absU absB sgnU ofW_xor0 ofW_xorS waQ wa8 RowGood rowGood_of idx_lo)

set_option exponentiation.threshold 2000

/-- The sign of `x` on `r`. -/
def sg (x r : Binary64) : Binary64 := if ExecFloat.Binary.toNatBits x < 2 ^ 63 then r else -r

private theorem ofW_sg (x r : Binary64) : ofW (bw r ^^^ (bw x &&& wSgn)) = sg x r := by
  unfold sg
  rw [sgnU]
  split_ifs
  · exact ofW_xor0 r
  · exact ofW_xorS r

private theorem wP2_bw : bw (d64 wP2h) = wP2 := by decide +kernel

/-- The ranges, `a = |x|`. -/
theorem siF_eq (b : Bool) (T : List (BitVec 64)) (sc : Binary64 → Binary64 × Binary64) (x : Binary64) :
    siF b T sc x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4020000000000000 then
        sg x (dirF b T (topIdx 0x3fd0#32 (bw (ExecFloat.Binary.abs x))) (ExecFloat.Binary.abs x))
      else if 0x4020000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 then
        sg x (farF T b (sc (ExecFloat.Binary.abs x)).1 (sc (ExecFloat.Binary.abs x)).2 (ExecFloat.Binary.abs x))
      else if 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000 then nearF b x
      else if 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 then ofW 0x7ff8000000000000#64
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 then x
      else sg x (d64 wP2h) := by
  have hm : (bw (ExecFloat.Binary.abs x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [bwn, toNatBits_abs64]
  unfold siF
  rw [← wP2_bw]
  simp only [absB, ofW_bw, ofW_sg]
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (by rw [hm]; rfl) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [← hm]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

private theorem fins : ∀ j < 81, isFinW ((0x3fd0 + j) * 2 ^ 48) = true := by decide +kernel

private theorem dir (b : Bool) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4020000000000000) (hx : 1 / 4 ≤ val x) :
    Fin64 (dirF b Table.T (topIdx 0x3fd0#32 (bw x)) x) ∧ |val (dirF b Table.T (topIdx 0x3fd0#32 (bw x)) x) - siR (val x)| ≤ ulp (siR (val x)) := by
  obtain ⟨j, hj, hn⟩ : ∃ j < 80, ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3fd0 + j :=
    ⟨ExecFloat.Binary.toNatBits x / 2 ^ 48 - 0x3fd0, by omega, by omega⟩
  rw [idx_lo (j := j) (by rw [bwn]; exact hn)]
  obtain ⟨l, r⟩ := top_bounds fx (by linarith only [hx]) hn (by omega) (fins j (by omega)) (fins (j + 1) (by omega))
  rw [dirF_same (Table.same j hj)]
  exact rowGood_of b Cert.Ser.ser (Cert.All.rows j hj) fx hx l r

private theorem siR_zero : siR 0 = 0 := by unfold siR; exact intervalIntegral.integral_same

/-- The sign on a result for `|x|`. -/
private theorem sg_ok {x r : Binary64} (fx : Fin64 x) (h : Fin64 r ∧ |val r - siR (|val x|)| ≤ ulp (siR (|val x|))) :
    Fin64 (sg x r) ∧ |val (sg x r) - siR (val x)| ≤ ulp (siR (val x)) := by
  have hw := val_word_sign x fx
  unfold sg
  split_ifs with hs
  · rwa [abs_of_nonneg (hw.1 hs)] at h
  · rw [abs_of_nonpos (hw.2.1 (not_lt.1 hs))] at h
    have e : siR (val x) = -siR (-val x) := by rw [siR_neg, neg_neg]
    rw [e]
    refine ⟨neg_fin h.1, ?_⟩
    rw [val_neg h.1, ulp_neg, show -val r - -siR (-val x) = -(val r - siR (-val x)) by ring, abs_neg]; exact h.2

private theorem wa54 : wordAbs 0x4350000000000000 = 2 ^ 54 := by unfold wordAbs; norm_num

private theorem lt_one {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) (hq : 1 / 2 ^ 61 ≤ |q|) : |p| < 1 := by
  have h1 : 0 < q ^ 2 := by rw [← sq_abs]; exact pow_pos (lt_of_lt_of_le (by positivity) hq) 2
  rw [← sq_lt_one_iff_abs_lt_one]; linarith only [h, h1]

/-- **`si` at every finite `x`.** -/
theorem siF_fin (b : Bool) {sc : Binary64 → Binary64 × Binary64} (hsc : Sincos.Spec64 sc 0) {x : Binary64} (fx : Fin64 x) :
    Fin64 (siF b Table.T sc x) ∧ |val (siF b Table.T sc x) - siR (val x)| ≤ ulp (siR (val x)) := by
  have fl := sp64_fin_lt fx
  have cQ := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1
  have gQ := word_ge fx (c := 0x3fd0000000000000) (by norm_num)
  have g8 := word_ge fx (c := 0x4020000000000000) (by norm_num)
  have c54 := (word_cmp fx (c := 0x4350000000000000) (by norm_num)).1
  have g54 := word_ge fx (c := 0x4350000000000000) (by norm_num)
  rw [waQ] at gQ cQ
  rw [wa8] at g8
  rw [wa54] at c54 g54
  have fa := abs_fin fx
  have va := val_abs fx
  have ma := toNatBits_abs64 x
  rw [siF_eq]
  by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4020000000000000
  · rw [ite_eq_left a1]
    refine sg_ok fx ?_
    have := dir b fa (by rw [ma]; exact a1.1) (by rw [ma]; exact a1.2) (by rw [va]; exact gQ (not_lt.2 a1.1))
    rwa [va] at this
  rw [ite_eq_right a1]
  by_cases a2 : 0x4020000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000
  · rw [ite_eq_left a2]
    refine sg_ok fx ?_
    have h8 := g8 (not_lt.2 a2.1)
    have h54 := c54 a2.2
    have hs := hsc.1.1 (ExecFloat.Binary.abs x) fa
    have hc := hsc.2.1 (ExecFloat.Binary.abs x) fa
    dsimp only at hs hc
    rw [zpow_zero, one_mul] at hs hc
    have l1 := Mathri.Sin.d1_sin_lower (onGrid_val fa) (by rw [va, abs_abs]; exact le_trans (by norm_num) h8) (Mathri.Sin.abs_val_lt_1024 fa)
    have l2 := Mathri.Cos.d1_cos_lower (onGrid_val fa) (Mathri.Sin.abs_val_lt_1024 fa)
    have := far_spec b Table.fg fa (by rw [va]; exact h8) (by rw [va]; exact h54.le.trans (by norm_num)) hs hc
      (lt_of_lt_of_le (by positivity) l1) (lt_one (Real.sin_sq_add_cos_sq _) l2) (lt_of_lt_of_le (by positivity) l2)
      (lt_one (Real.cos_sq_add_sin_sq _) l1)
    rwa [va] at this
  rw [ite_eq_right a2]
  by_cases a3 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000
  · rw [ite_eq_left a3]
    exact near_spec b fx (cQ a3.2).le
  rw [ite_eq_right a3, ite_eq_right (by norm_num at fl; omega)]
  by_cases a4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0
  · have h0 : val x = 0 := (val_word_sign x fx).2.2.2 a4
    rw [ite_eq_left a4, h0, siR_zero, sub_zero, abs_zero]
    exact ⟨fx, le_trans (by positivity) (ulp_ge 0)⟩
  rw [ite_eq_right a4]
  exact sg_ok fx ⟨(of_decodes (w := wP2h) (q := 884279719003555 / 2 ^ 49) (by decide +kernel)).1, huge_spec (g54 (by omega))⟩

/-- **The promise.** -/
theorem siF_spec (b : Bool) {sc : Binary64 → Binary64 × Binary64} (hsc : Sincos.Spec64 sc 0) : Spec64 (siF b Table.T sc) 0 := by
  refine ⟨fun x fx => by rw [zpow_zero, one_mul]; exact siF_fin b hsc fx, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · have k := sp64_nan_word hx
    rw [siF_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact sp64_isNaN_nan
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [siF_eq, e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    unfold sg
    rw [e, ite_eq_left (by decide)]; rfl
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [siF_eq, e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    unfold sg
    rw [e, ite_eq_right (by decide)]; decide +kernel
  · have h := sp64_zero fx h0
    rw [siF_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

end Mathri.Special.Si.F64
