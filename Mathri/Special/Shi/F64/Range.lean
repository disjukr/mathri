/-
The model of `shi` on every binary64: the ranges by the word of `|x|` (`shiF_eq`), and the error at the finite `x` (`shiF_spec`).
-/
module

public import Mathri.Special.Shi.F64.Fn
public import Mathri.Special.Shi.F64.Table
import Mathri.Special.Shi.F64.Rows
import Mathri.Special.Shi.F64.Cert.All
import Mathri.Special.Shi.Real
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64
  FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The sign of `x` on `r`. -/
def sg (x r : Binary64) : Binary64 := if ExecFloat.Binary.toNatBits x < 2 ^ 63 then r else -r

private theorem ofW_sg (x r : Binary64) : ofW (bw r ^^^ (bw x &&& wSgn)) = sg x r := by
  unfold sg
  rw [sgnU]
  split_ifs
  · exact ofW_xor0 r
  · exact ofW_xorS r

/-- The ranges, `a = |x|`. -/
theorem shiF_eq (b : Bool) (T T' : List (BitVec 64)) (K : Ker64) (x : Binary64) :
    shiF b T T' K x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4033e00000000000 then
        sg x (hypDir b T (bw (ExecFloat.Binary.abs x)) (ExecFloat.Binary.abs x))
      else if 0x4036000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4086700000000000 then
        sg x (hypFar b T' K (ExecFloat.Binary.abs x))
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000 then nearF b x
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4036000000000000 then sg x (hypMid b T' (ExecFloat.Binary.abs x))
      else shiSlow x := by
  have hm : (bw (ExecFloat.Binary.abs x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [bwn, toNatBits_abs64]
  unfold shiF
  simp only [absB, ofW_bw, ofW_sg]
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (by rw [hm]; rfl) (fun _ => rfl) fun _ => ?_
  exact ite_congr (by rw [hm]; rfl) (fun _ => rfl) fun _ => rfl

private theorem dir (b : Bool) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4033e00000000000) :
    Fin64 (hypDir b Table.lo (bw x) x) ∧ |val (hypDir b Table.lo (bw x) x) - shiR (val x)| ≤ ulp (shiR (val x)) :=
  hyp_lo b Table.same Cert.Ser.s_Shi23 Cert.All.hi_rows (fun j hj => rowGood_of b Cert.Ser.s_Shi8 (Cert.All.lo_rows j hj)) fx h0 h1

private theorem far : FarSame Table.hi := fun k hk => (Table.same.2 (9 + k) (by omega)).trans
  ((show RowSame Data.T Expint.F64.Data.T (128 + (9 + k)) (161 + k) by
    rw [show 128 + (9 + k) = 137 + k by omega]; exact Cert.All.far_rows k hk).trans (Expint.F64.Table.same _ (by omega)).symm)

private theorem mid (b : Bool) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x4033e00000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4036000000000000) :
    Fin64 (hypMid b Table.hi x) ∧ |val (hypMid b Table.hi x) - shiR (val x)| ≤ ulp (shiR (val x)) :=
  hyp_mid b Table.same Cert.Ser.s_Shi23 Cert.All.hi_rows (fun j hj => rowGood_of b Cert.Ser.s_Shi8 (Cert.All.lo_rows j hj)) fx h0 h1

private theorem max_lt : max64 < 2 ^ 1024 := by
  rw [max64_def]
  have p1 : (0 : ℝ) < 2 ^ 971 := by positivity
  linarith only [p1]

/-- The sign on a result for `|x|`. -/
private theorem sg_close {x r : Binary64} (fx : Fin64 x) (h : Close64 r (shiR |val x|) 0) (hp : 0 < shiR |val x|) :
    Close64 (sg x r) (shiR (val x)) 0 := by
  have hw := val_word_sign x fx
  unfold sg
  split_ifs with hs
  · rwa [abs_of_nonneg (hw.1 hs)] at h
  · have hn := hw.2.1 (not_lt.1 hs)
    rw [abs_of_nonpos hn] at h hp
    have e : shiR (val x) = -shiR (-val x) := by rw [shiR_neg, neg_neg]
    rw [e]
    rcases h with ⟨f, h⟩ | ⟨h, k⟩
    · refine .inl ⟨neg_fin f, ?_⟩
      rw [val_neg f, ulp_neg, show -val r - -shiR (-val x) = -(val r - shiR (-val x)) by ring, abs_neg]; exact h
    · refine .inr ⟨?_, by rwa [abs_neg, ulp_neg]⟩
      rw [h]; unfold infOf64
      rw [ite_eq_right (not_lt.2 hp.le), ite_eq_left (neg_lt_zero.2 hp)]
      decide +kernel

/-- **`shi` at every finite `x`.** -/
theorem shiF_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {x : Binary64} (fx : Fin64 x) :
    Close64 (shiF b Table.lo Table.hi K x) (shiR (val x)) 0 := by
  have fl := sp64_fin_lt fx
  have cQ := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1
  have gQ := word_ge fx (c := 0x3fd0000000000000) (by norm_num)
  have g22 := word_ge fx (c := 0x4036000000000000) (by norm_num)
  have c718 := (word_cmp fx (c := 0x4086700000000000) (by norm_num)).1
  have g718 := word_ge fx (c := 0x4086700000000000) (by norm_num)
  rw [waQ] at gQ cQ
  rw [wa22] at g22
  rw [wa718] at c718 g718
  have fa := abs_fin fx
  have va := val_abs fx
  have ma := toNatBits_abs64 x
  have pos : 1 / 4 ≤ |val x| → 0 < shiR |val x| := fun h =>
    lt_of_lt_of_le (by linarith only [h]) (le_shiR (abs_nonneg (val x)))
  rw [shiF_eq]
  by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4033e00000000000
  · rw [ite_eq_left a1]
    refine sg_close fx ?_ (pos (gQ (not_lt.2 a1.1)))
    have := dir b fa (by rw [ma]; exact a1.1) (by rw [ma]; exact a1.2)
    rw [va] at this
    exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  rw [ite_eq_right a1]
  by_cases a2 : 0x4036000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4086700000000000
  · rw [ite_eq_left a2]
    have h22 := g22 (not_lt.2 a2.1)
    refine sg_close fx ?_ (pos (le_trans (by norm_num) h22))
    have := hyp_large b far (.inr rfl) hK fa (by rw [va]; exact h22) (by rw [va]; exact (c718 a2.2).le)
    rwa [va, ← shiR_eq_hyp (by linarith only [h22])] at this
  rw [ite_eq_right a2]
  by_cases a3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000
  · rw [ite_eq_left a3]
    have := near_spec b fx (cQ a3).le
    exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  rw [ite_eq_right a3]
  by_cases a4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4036000000000000
  · rw [ite_eq_left a4]
    refine sg_close fx ?_ (pos (gQ a3))
    have := mid b fa (by rw [ma]; omega) (by rw [ma]; exact a4)
    rw [va] at this
    exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  rw [ite_eq_right a4]
  have hx := g718 (by omega)
  have hb := hyp_big (ε := -1) (.inr rfl) hx
  rw [← shiR_eq_hyp (by linarith only [hx])] at hb
  have e : shiSlow x = sg x (infOf64 (shiR |val x|)) := by
    unfold shiSlow
    rw [ite_eq_right (by rw [absU, show wInf.toNat = 0x7ff0000000000000 from rfl]; norm_num at fl; omega), ← ofW_sg]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 (le_trans (by positivity) hb))]
    refine congrArg (fun w => ofW (w ^^^ (bw x &&& wSgn))) ?_
    decide +kernel
  rw [e]
  refine sg_close fx (.inr ⟨rfl, ?_⟩) (lt_of_lt_of_le (by positivity) hb)
  have hu := ulp_ge (shiR |val x|)
  have := mul_nonneg (two_zpow_pos (-53)).le (abs_nonneg (shiR |val x|))
  rw [zpow_zero, one_mul]
  exact max_lt.trans_le (hb.trans ((le_abs_self _).trans (by linarith only [hu, this])))

end Mathri.Special.Shi.F64
