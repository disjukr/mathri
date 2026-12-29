/-
The models of `expint_e1` and `expint` on every binary64: the ranges by the words (`e1F_eq`, `eiF_pos`, `eiF_neg`), and the
errors at the finite `x` (`e1F_pos`, `eiF_spec`).
-/
module

public import Mathri.Special.Expint.F64.Main
public import Mathri.Special.Expint.F64.Ends
import Mathri.F64.Abs
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

private theorem bwn (x : Binary64) : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

private theorem ofW_bw (x : Binary64) : ofW (bw x) = x := by
  unfold ofW; rw [bwn, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem neg_ulp {z : Binary64} {r : ℝ} (h : Fin64 z ∧ |val z - r| ≤ ulp r) : Fin64 (-z) ∧ |val (-z) - -r| ≤ ulp (-r) := by
  refine ⟨neg_fin h.1, ?_⟩
  rw [val_neg h.1, ulp_neg, show -val z - -r = -(val z - r) by ring, abs_neg]; exact h.2

private theorem wa : wordAbs 0x3fd0000000000000 = 1 / 4 ∧ wordAbs 0x4010000000000000 = 4 ∧ wordAbs 0x4020000000000000 = 8 ∧
    wordAbs 0x4087200000000000 = 740 ∧ wordAbs 0x4086680000000000 = 717 := by
  unfold wordAbs; norm_num

private theorem waMin : wordAbs 0x0010000000000000 = 2 ^ (-1022 : ℤ) := by
  unfold wordAbs; norm_num

/-- Subnormal words. -/
private theorem subn {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0010000000000000) : |val x| ≤ 2 ^ (-1022 : ℤ) :=
  (abs_val_lt_of_word (by norm_num at h ⊢; exact h)).le

/-- The ranges of `expint_e1`. -/
theorem e1F_eq (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (x : Binary64) :
    e1F b T W K x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4010000000000000 then
        dirF b T (topIdx 0x3fd0#32 (bw x)) x
      else if 0x4010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4087200000000000 then
        expTimes b K (d64 wCn) (farP b T wM6 144#32 (d64 wKn) (d64 wKnN) x).1 (farP b T wM6 144#32 (d64 wKn) (d64 wKnN) x).2 (-x)
      else if 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000 then
        -nearF b W x (-x)
      else e1Slow b W x := by
  unfold e1F
  dsimp only
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  exact ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => rfl

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {K : Ker64}

/-- `E₁(x)` next to `0`, as `-Ei(-x)`. -/
private theorem e1_ei {x : ℝ} (h : 0 < x) : ExpintE1.expintE1R x = -(binR (-x) + Real.log x - cR) := by
  rw [← cR_eq h]; ring

/-- **`expint_e1` at `x > 0`.** -/
theorem e1F_pos (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hK : ChKerGood K) {x : Binary64} (fx : Fin64 x)
    (h0 : 0 < val x) :
    Fin64 (e1F b Table.T W K x) ∧ |val (e1F b Table.T W K x) - ExpintE1.expintE1R (val x)| ≤ ulp (ExpintE1.expintE1R (val x)) := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc; have := (val_word_sign x fx).2.1 (not_lt.1 hc); linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have fl := sp64_fin_lt fx
  obtain ⟨wQ', w4', -, wU, -⟩ := wa
  have gQ := word_ge fx (c := 0x3fd0000000000000) (by norm_num)
  have cQ := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1
  have g4 := word_ge fx (c := 0x4010000000000000) (by norm_num)
  have gU := word_ge fx (c := 0x4087200000000000) (by norm_num)
  have cU := (word_cmp fx (c := 0x4087200000000000) (by norm_num)).1
  have gM := word_ge fx (c := 0x0010000000000000) (by norm_num)
  rw [wQ', abs_of_pos h0, hm] at gQ cQ
  rw [w4', abs_of_pos h0, hm] at g4
  rw [wU, abs_of_pos h0, hm] at gU cU
  rw [waMin, abs_of_pos h0, hm] at gM
  rw [hm] at fl
  have fn := neg_fin fx
  have vn := val_neg fx
  rw [e1F_eq]
  by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4010000000000000
  · rw [ite_eq_left a1]
    exact e1_dir b fx (gQ (not_lt.2 a1.1)) a1.1 a1.2
  rw [ite_eq_right a1]
  by_cases a2 : 0x4010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4087200000000000
  · rw [ite_eq_left a2]
    exact e1_far b hK fx (g4 (not_lt.2 a2.1)) (cU a2.2).le fn vn
  rw [ite_eq_right a2]
  by_cases a3 : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000
  · rw [ite_eq_left a3]
    have := near_spec b hI fx fn (gM (not_lt.2 a3.1)) (cQ a3.2).le (by rw [vn, abs_neg, abs_of_pos h0])
    rw [vn] at this
    rw [e1_ei h0]; exact neg_ulp this
  rw [ite_eq_right a3]
  unfold e1Slow
  rw [bwn]
  by_cases a4 : ExecFloat.Binary.toNatBits x < wMin.toNat
  · rw [ite_eq_left a4, ite_eq_right (fun h => by
      have h2 := congrArg BitVec.toNat h
      rw [bwn] at h2
      exact h0.ne' ((val_word_sign x fx).2.2.2 (by rw [hm, h2]; rfl)))]
    have := sub_spec b hI fx (x := -val x) (by rw [abs_neg, abs_of_pos h0]) h0
      (by have := subn (x := x) (by rw [hm]; exact a4); rwa [abs_of_pos h0] at this)
    rw [e1_ei h0]; exact neg_ulp this
  · have a4' : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x := not_lt.1 a4
    rw [ite_eq_right a4, ite_eq_left (by
      rw [show (wInf + 1#64).toNat = 0x7ff0000000000001 from rfl]; norm_num at fl; omega)]
    have hx := gU (by omega)
    obtain ⟨z0, z1⟩ := e1_tiny hx
    refine ⟨sp64_zero64.1, ?_⟩
    rw [show val (d64 0) = 0 from sp64_zero64.2, zero_sub, abs_neg, abs_of_nonneg z0]
    exact z1.trans (ulp64_ge_min _)

/-! ## `expint` -/

private theorem absU (x : Binary64) : (bw x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x

private theorem sgnU (x : Binary64) : bw x &&& wSgn = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else wSgn :=
  sp64_sign_mask _ (toNatBits_lt64 x)

private theorem ofW_xor0 (r : Binary64) : ofW (bw r ^^^ 0#64) = r := by rw [BitVec.xor_zero, ofW_bw]

private theorem ofW_xorS (r : Binary64) : ofW (bw r ^^^ wSgn) = -r := sp64_xor_neg r

/-- The ranges of `expint` for a clear sign bit. -/
theorem eiF_pos (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) {x : Binary64} (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    eiF b T W K x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4020000000000000 then
        dirF b T (topIdx 0x3f90#32 (bw x)) x
      else if 0x4020000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4086680000000000 then
        expTimesL b K (d64 wCp) (farP b T wM7 161#32 (d64 wKp) (d64 wKp) x).1 (farP b T wM7 161#32 (d64 wKp) (d64 wKp) x).2
          (x - d64 wLh) (d64 wLl)
      else if 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000 then
        nearF b W x x
      else eiSlow b W x := by
  have hu : bw x &&& 0x7fffffffffffffff#64 = bw x := BitVec.eq_of_toNat_eq (by rw [absU, bwn, Nat.mod_eq_of_lt hs])
  have hg : bw x &&& wSgn = 0#64 := by rw [sgnU, ite_eq_left hs]
  unfold eiF
  simp only [hu, hg, ite_true, ofW_bw, ofW_xor0]
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => ?_
  exact ite_congr (propext ((subW (by decide)).trans (by rw [bwn]; rfl))) (fun _ => rfl) fun _ => rfl

/-- The ranges of `expint` for a set sign bit, `a = |x|`. -/
theorem eiF_neg (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) {x : Binary64} (hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    eiF b T W K x =
      if 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4010000000000000 then
        -dirF b T (topIdx 0x3fd0#32 (bw (ExecFloat.Binary.abs x))) (ExecFloat.Binary.abs x)
      else if 0x4010000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4087200000000000 then
        -expTimesL b K (d64 wCn) (farP b T wM6 144#32 (d64 wKn) (d64 wKnN) (ExecFloat.Binary.abs x)).1
          (farP b T wM6 144#32 (d64 wKn) (d64 wKnN) (ExecFloat.Binary.abs x)).2 (x - d64 0) (d64 0)
      else if 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000 then
        nearF b W (ExecFloat.Binary.abs x) x
      else eiSlow b W x := by
  have hu : bw x &&& 0x7fffffffffffffff#64 = bw (ExecFloat.Binary.abs x) :=
    BitVec.eq_of_toNat_eq (by rw [absU, bwn, toNatBits_abs64])
  have hg : bw x &&& wSgn = wSgn := by rw [sgnU, ite_eq_right hs]
  have hn : ¬ wSgn = 0#64 := by decide
  have hm : (bw (ExecFloat.Binary.abs x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [bwn, toNatBits_abs64]
  unfold eiF
  simp only [hu, hg, hn, ite_false, ofW_bw, ofW_xorS]
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  refine ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => ?_
  exact ite_congr (propext ((subW (by decide)).trans (by rw [hm]; rfl))) (fun _ => rfl) fun _ => rfl

private theorem c0 {z : Binary64} {r : ℝ} (h : Fin64 z ∧ |val z - r| ≤ ulp r) : Close64 z r 0 :=
  .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

private theorem eiSlow_sub (b : Bool) (W : L64Words) {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0010000000000000) : eiSlow b W x = subF b W (ExecFloat.Binary.abs x) := by
  unfold eiSlow
  dsimp only
  rw [ite_eq_left (by rw [absU]; exact h), ite_eq_right (fun hc => by
    have h2 := congrArg BitVec.toNat hc
    rw [absU] at h2
    exact h0 ((val_word_sign x fx).2.2.2 h2)), ofW, absU, ← abs_eq_word]

/-- **`expint` at every finite `x ≠ 0`.** -/
theorem eiF_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hK : ChKerGood K) {x : Binary64} (fx : Fin64 x)
    (h0 : val x ≠ 0) : Close64 (eiF b Table.T W K x) (expintR (val x)) 0 := by
  have fl := sp64_fin_lt fx
  obtain ⟨wQ', w4', w8', wU, wO⟩ := wa
  have gQ := word_ge fx (c := 0x3fd0000000000000) (by norm_num)
  have cQ := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1
  have g4 := word_ge fx (c := 0x4010000000000000) (by norm_num)
  have g8 := word_ge fx (c := 0x4020000000000000) (by norm_num)
  have gU := word_ge fx (c := 0x4087200000000000) (by norm_num)
  have cU := (word_cmp fx (c := 0x4087200000000000) (by norm_num)).1
  have gO := word_ge fx (c := 0x4086680000000000) (by norm_num)
  have cO := (word_cmp fx (c := 0x4086680000000000) (by norm_num)).1
  have gM := word_ge fx (c := 0x0010000000000000) (by norm_num)
  rw [wQ'] at gQ cQ
  rw [w4'] at g4
  rw [w8'] at g8
  rw [wU] at gU cU
  rw [wO] at gO cO
  rw [waMin] at gM
  have fa := abs_fin fx
  have va := val_abs fx
  have a0 : 0 < |val x| := abs_pos.2 h0
  have hE : expintR (val x) = binR (val x) + Real.log |val x| - cR := by rw [expintR_eq h0, Real.log_abs]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
    have hp : 0 < val x := lt_of_le_of_ne ((val_word_sign x fx).1 hs) (Ne.symm h0)
    have hax : |val x| = val x := abs_of_pos hp
    rw [hax, hm] at gQ g8 cO gO gM cQ
    rw [hm] at fl
    rw [eiF_pos b _ W K hs]
    by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4020000000000000
    · rw [ite_eq_left a1]
      exact c0 (ei_dir b fx (gQ (not_lt.2 a1.1)) a1.1 a1.2)
    rw [ite_eq_right a1]
    by_cases a2 : 0x4020000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4086680000000000
    · rw [ite_eq_left a2]
      exact ei_far b hK fx (g8 (not_lt.2 a2.1)) (cO a2.2).le
    rw [ite_eq_right a2]
    by_cases a3 : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3fd0000000000000
    · rw [ite_eq_left a3, hE, hax]
      exact c0 (near_spec b hI fx fx (gM (not_lt.2 a3.1)) (cQ a3.2).le hax)
    rw [ite_eq_right a3]
    by_cases a4 : ExecFloat.Binary.toNatBits x < 0x0010000000000000
    · rw [eiSlow_sub b W fx h0 (by rw [hm]; exact a4), hE]
      have := sub_spec b hI fa (x := val x) va.symm (by rw [va]; exact a0) (by rw [va]; exact subn (by rw [hm]; exact a4))
      rw [va] at this; exact c0 this
    · have hx := ei_big (gO (by omega))
      have p0 : (0 : ℝ) < 2 ^ 1024 := by positivity
      refine .inr ⟨?_, ?_⟩
      · unfold eiSlow
        dsimp only
        rw [ite_eq_right (by rw [absU, hm]; exact a4), ite_eq_right (by
          rw [absU, hm, show wInf.toNat = 0x7ff0000000000000 from rfl]; norm_num at fl; omega), ite_eq_left (by rw [bwn]; exact hs)]
        unfold infOf64; rw [ite_eq_right (not_lt.2 (p0.le.trans hx))]; rfl
      · rw [max64_def, abs_of_pos (p0.trans_le hx), zpow_zero, one_mul]
        have hu := ulp_ge (expintR (val x))
        have := mul_nonneg (two_zpow_pos (-53)).le (abs_nonneg (expintR (val x)))
        have p1 : (0 : ℝ) < 2 ^ 971 := by positivity
        linarith only [hx, hu, this, p1]
  · have hn : val x < 0 := lt_of_le_of_ne ((val_word_sign x fx).2.1 (not_lt.1 hs)) h0
    have hax : |val x| = -val x := abs_of_neg hn
    have ma := toNatBits_abs64 x
    have hEn : expintR (val x) = -ExpintE1.expintE1R |val x| := by
      rw [← expintR_neg a0, hax, neg_neg]
    rw [eiF_neg b _ W K hs]
    by_cases a1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4010000000000000
    · rw [ite_eq_left a1, hEn, ← va]
      exact c0 (neg_ulp (e1_dir b fa (by rw [va]; exact gQ (not_lt.2 a1.1)) (by rw [ma]; exact a1.1) (by rw [ma]; exact a1.2)))
    rw [ite_eq_right a1]
    by_cases a2 : 0x4010000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4087200000000000
    · rw [ite_eq_left a2, hEn, ← va]
      obtain ⟨z1, z2⟩ := sp64_zero64
      obtain ⟨fs, vs⟩ := sub_ex fx z1 (by rw [z2, sub_zero]; exact onGrid_val fx)
        (by rw [z2, sub_zero]; exact (cU a2.2).le.trans (by norm_num))
      rw [z2, sub_zero] at vs
      exact c0 (neg_ulp (e1_farL b hK fa (by rw [va]; exact g4 (not_lt.2 a2.1)) (by rw [va]; exact (cU a2.2).le) fs
        (by rw [va, hax, neg_neg]; exact vs) z1 z2))
    rw [ite_eq_right a2]
    by_cases a3 : 0x0010000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000
    · rw [ite_eq_left a3, hE, ← va]
      exact c0 (near_spec b hI fa fx (by rw [va]; exact gM (not_lt.2 a3.1)) (by rw [va]; exact (cQ a3.2).le) va.symm)
    rw [ite_eq_right a3]
    by_cases a4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0010000000000000
    · rw [eiSlow_sub b W fx h0 a4, hE, ← va]
      exact c0 (sub_spec b hI fa (x := val x) va.symm (by rw [va]; exact a0) (by rw [va]; exact subn a4))
    · have hv : eiSlow b W x = -(d64 0) := by
        unfold eiSlow
        dsimp only
        rw [ite_eq_right (by rw [absU]; exact a4), ite_eq_right (by
          rw [absU, show wInf.toNat = 0x7ff0000000000000 from rfl]; norm_num at fl; omega), ite_eq_right (by rw [bwn]; exact hs)]
        decide +kernel
      obtain ⟨z0, z1⟩ := e1_tiny (gU (by omega))
      rw [hv, hEn]
      refine c0 (neg_ulp ⟨sp64_zero64.1, ?_⟩)
      rw [show val (d64 0) = 0 from sp64_zero64.2, zero_sub, abs_neg, abs_of_nonneg z0]
      exact z1.trans (ulp64_ge_min _)

end Mathri.Special.Expint.F64
