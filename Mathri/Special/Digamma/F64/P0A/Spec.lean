/-
**The binary64 `digamma`** (`dgFn_spec`): within an ulp for `x > 0`, and within an ulp or `2^-53` for `x < 0`.
-/
module

public import Mathri.Special.Digamma.Spec
public import Mathri.Special.Digamma.F64.Parts
import Mathri.Special.Digamma.F64.Tiny
import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.F64 Mathri.IR Mathri.Log2 Mathri.Erf Mathri.Sin Mathri.Sin.F64 Mathri.Tan Mathri.Pi Mathri.Special.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the checks of the tables give. -/
structure TabsOK (D : Tabs) : Prop where
  rows : RowsOK D.T
  zero : ∀ (b : Bool) {x : Binary64}, Fin64 x → 1 ≤ val x → val x < 16 → ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3ff7 →
    Fin64 ((dK b D.T x (x - dW D.T x 12)).1 + (dK b D.T x (x - dW D.T x 12)).2) ∧
      |val ((dK b D.T x (x - dW D.T x 12)).1 + (dK b D.T x (x - dW D.T x 12)).2) - psi (val x)| ≤ ulp (psi (val x))
  cot : ∃ (K : D1Tab) (Q : List (ℚ × ℚ)), D.t = K.ws ∧ K.ok = true ∧
    d1TabCR K.qs Mathri.Sin.F64.CR.AccTableData.c64T = true ∧ tabRot K.ws = true ∧ rowsOK D.w K.ws K.qs Q = true
  log : ∃ c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ, L64Inst D.W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9

/-! ## The ranges -/

/-- `1 ≤ x < 16`. -/
theorem reg_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x) (h2 : val x < 16) :
    Fin64 ((dK b D.T x (x - dW D.T x 12)).1 + (dK b D.T x (x - dW D.T x 12)).2) ∧
      |val ((dK b D.T x (x - dW D.T x 12)).1 + (dK b D.T x (x - dW D.T x 12)).2) - psi (val x)| ≤ ulp (psi (val x)) := by
  by_cases h7 : ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3ff7
  · exact hD.zero b fx h1 h2 h7
  obtain ⟨c, g12, w12, -, -, hc, c1, c17, H⟩ := cell_spec b hD.rows fx h1 h2
  have hc' := abs_le.1 hc
  obtain ⟨fz, vz⟩ := sub_sterb fx g12 (by linarith only [hc'.2, w12, c1]) (by linarith only [hc'.1, w12, c1])
    (by norm_num; linarith only [h2])
  rw [w12] at vz
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) 0 (by rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val g12) 0 (by
    rw [w12, abs_of_pos (by linarith only [c1])]; norm_num; exact c1)
  rw [w12] at hn
  obtain ⟨k1, k2, -, -, k5⟩ := H _ fz ⟨(m - n) * 2 ^ 60, by rw [vz, hm, hn]; push_cast; norm_num; ring⟩
    (by rw [vz, add_sub_cancel, sub_self, abs_zero]; positivity)
  have k := k5 h7
  rw [vz, add_sub_cancel] at k
  exact sum_ulp k1 k2 k (psi_le16 h1 h2)

private theorem log_hi {a : ℝ} (h0 : 15 ≤ a) (h1 : a ≤ 2 ^ 52) : Real.log a ≤ 360437 / 10000 := by
  have := Real.log_le_log (by linarith only [h0]) h1
  rw [Real.log_pow] at this
  have h2 := Real.log_two_lt_d9
  push_cast at this
  linarith only [this, h2]

private theorem log_lo {a : ℝ} (h0 : 15 ≤ a) : 2 ≤ Real.log a := by
  rw [Real.le_log_iff_exp_le (by linarith only [h0])]
  have := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith only [this, Real.exp_pos 1, h0]

/-- `15 ≤ x`. -/
theorem far_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {a : Binary64} (fa : Fin64 a) (h0 : 15 ≤ val a) :
    Fin64 ((asyF b false D.W a).1 + (asyF b false D.W a).2) ∧
      |val ((asyF b false D.W a).1 + (asyF b false D.W a).2) - psi (val a)| ≤ ulp (psi (val a)) := by
  obtain ⟨c1h, c1l, c2h, c2l, c3, c4, c5, c6, c7, c8, c9, hI⟩ := hD.log
  obtain ⟨f1, f2, e, -, -⟩ := asy_spec b false hI fa h0
  have v := asy_val false h0
  have l0 := log_lo h0
  have l1 := log_max fa h0
  simp only [Bool.false_eq_true, ite_false] at e v
  have v' := abs_le.1 v
  have hV : |psi (val a)| = psi (val a) := abs_of_pos (by linarith only [v'.1, l0])
  refine sum_ulp f1 f2 ?_ ?_
  · rw [hV]; linarith only [e, v'.1, l0]
  · rw [hV]; norm_num at l1 ⊢; linarith only [v'.2, l1]

/-- `-15 < x < 0`. -/
theorem negMid_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a)
    (h1 : val a ≤ 15 - 1 / 2 ^ 49) (hn : ∀ n : ℤ, val a ≠ n) :
    Fin64 (negF b D (oneP b D.T a).1 (oneP b D.T a).2 a) ∧
      |val (negF b D (oneP b D.T a).1 (oneP b D.T a).2 a) - psi (-val a)| ≤ max (ulp (psi (-val a))) (1 / 2 ^ 53) := by
  obtain ⟨K, Q, k1, k2, k3, k4, k5⟩ := hD.cot
  obtain ⟨f1, f2, e1, e2⟩ := oneP_spec b hD.rows fa h0 h1
  refine negF_spec b k1 k2 k3 k4 k5 f1 f2 fa h0 (by norm_num at h1 ⊢; linarith only [h1]) hn e1 e2 (A := 3) ?_
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have b1 := abs_le.1 (asy_val false (a := 16) (by norm_num))
  have b2 := abs_le.1 psi1_near.1
  have m1 := psi_mono (x := 1) (y := 1 + val a) (by norm_num) (by linarith only [a0])
  have m2 := psi_mono (x := 1 + val a) (y := 16) (by linarith only [a0]) (by linarith only [h1])
  have l : Real.log 16 ≤ 28 / 10 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith only [this]
  simp only [Bool.false_eq_true, ite_false] at b1
  rw [abs_le]
  constructor <;> linarith only [b1.2, b2.1, m1, m2, l]

/-- `x ≤ -15`. -/
theorem negFar_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {a : Binary64} (fa : Fin64 a) (h0 : 15 ≤ val a)
    (h1 : val a ≤ 2 ^ 52) (hn : ∀ n : ℤ, val a ≠ n) :
    Fin64 (negF b D (asyF b true D.W a).1 (asyF b true D.W a).2 a) ∧
      |val (negF b D (asyF b true D.W a).1 (asyF b true D.W a).2 a) - psi (-val a)| ≤
        max (ulp (psi (-val a))) (1 / 2 ^ 53) := by
  obtain ⟨K, Q, k1, k2, k3, k4, k5⟩ := hD.cot
  obtain ⟨c1h, c1l, c2h, c2l, c3, c4, c5, c6, c7, c8, c9, hI⟩ := hD.log
  obtain ⟨f1, f2, e1, e2, -⟩ := asy_spec b true hI fa h0
  have v := asy_val true h0
  have l0 := log_lo h0
  have l1 := log_hi h0 h1
  simp only [ite_true] at e1 v
  have v' := abs_le.1 v
  refine negF_spec b k1 k2 k3 k4 k5 f1 f2 fa (le_trans (by norm_num) h0) h1 hn e1 e2 (A := Real.log (val a) + 7 / 200) ?_
    (by linarith only [l1]) (by linarith only [l1]) (by linarith only [l1])
  rw [abs_le]
  constructor <;> linarith only [v'.1, v'.2, l0]

/-! ## The words -/

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

/-- The model by the words. -/
theorem dgF_eq (b : Bool) (D : Tabs) (x : Binary64) :
    dgF b D x =
      if 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4030000000000000 then
        (dK b D.T x (x - dW D.T x 12)).1 + (dK b D.T x (x - dW D.T x 12)).2
      else if 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
          (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x7ff0000000000000 else 0x4330000000000000) then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x402e000000000000 then
          if ExecFloat.Binary.toNatBits x < 2 ^ 63 then
            posF b (oneP b D.T (ExecFloat.Binary.abs x)).1 (oneP b D.T (ExecFloat.Binary.abs x)).2 (ExecFloat.Binary.abs x)
          else negF b D (oneP b D.T (ExecFloat.Binary.abs x)).1 (oneP b D.T (ExecFloat.Binary.abs x)).2 (ExecFloat.Binary.abs x)
        else if ExecFloat.Binary.toNatBits x < 2 ^ 63 then
          (asyF b false D.W (ExecFloat.Binary.abs x)).1 + (asyF b false D.W (ExecFloat.Binary.abs x)).2
        else negF b D (asyF b true D.W (ExecFloat.Binary.abs x)).1 (asyF b true D.W (ExecFloat.Binary.abs x)).2
          (ExecFloat.Binary.abs x)
      else slowF x := by
  have ha : f64w (F64.absW x).toNat = ExecFloat.Binary.abs x := by rw [sp64_absW, abs_eq_word]
  unfold dgF
  dsimp only
  rw [ha]
  have e : (0x0040000000000000#64) = 0x4030000000000000#64 - 0x3ff0000000000000#64 := by decide
  refine if_congr ?_ rfl (if_congr ?_ (if_congr ?_ (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)) rfl)
  · rw [e, subW (by decide), sp64_bits]; exact Iff.rfl
  · rw [sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    split_ifs <;> rw [subW (by decide), sp64_absW] <;> exact Iff.rfl
  · rw [sp64_absW]; exact Iff.rfl
  · rw [sp64_bits]; exact Iff.rfl
  · rw [sp64_bits]; exact Iff.rfl

private theorem wa0 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa15 : wordAbs 0x402e000000000000 = 15 := by unfold wordAbs; norm_num
private theorem wa15' : wordAbs 0x402dffffffffffff = 15 - 1 / 2 ^ 49 := by unfold wordAbs; norm_num
private theorem wa16 : wordAbs 0x4030000000000000 = 16 := by unfold wordAbs; norm_num
private theorem wa52 : wordAbs 0x4330000000000000 = 2 ^ 52 := by unfold wordAbs; norm_num

/-- Below `15` in the word: at most the double before it. -/
private theorem lt15 {x : Binary64} (fx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x402e000000000000) :
    |val x| ≤ 15 - 1 / 2 ^ 49 := by
  have c := word_cmp fx (c := 0x402dffffffffffff) (by norm_num)
  rw [wa15'] at c
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
  · exact (c.1 h').le
  · exact (c.2.1 h').le

/-- **`x > 0`.** -/
theorem pos_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) :
    Close64 (dgF b D x) (psi (val x)) 0 := by
  have s := val_word_sign x fx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc; have := s.2.1 (not_lt.1 hc); linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have fl := sp64_fin_lt fx
  have g0 := word_ge fx (c := 0x3c30000000000000) (by norm_num)
  have g1 := word_ge fx (c := 0x3ff0000000000000) (by norm_num)
  have c1 := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).1
  have g15 := word_ge fx (c := 0x402e000000000000) (by norm_num)
  have c16 := (word_cmp fx (c := 0x4030000000000000) (by norm_num)).1
  rw [wa0, abs_of_pos h0, hm] at g0
  rw [wa1, abs_of_pos h0, hm] at g1 c1
  rw [wa15, abs_of_pos h0, hm] at g15
  rw [wa16, abs_of_pos h0, hm] at c16
  rw [hm] at fl
  have fa := abs_fin fx
  have va := val_abs fx
  rw [abs_of_pos h0] at va
  rw [dgF_eq, hm, ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
  by_cases a1 : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4030000000000000
  · rw [ite_eq_left a1]
    have := reg_spec b hD fx (g1 (not_lt.2 a1.1)) (c16 a1.2)
    exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  rw [ite_eq_right a1]
  by_cases a2 : 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
  · rw [ite_eq_left a2]
    by_cases a3 : ExecFloat.Binary.toNatBits x < 0x402e000000000000
    · rw [ite_eq_left a3]
      have x1 : val x < 1 := c1 (by omega)
      have x0 := g0 (not_lt.2 a2.1)
      rw [← va] at x0 x1
      obtain ⟨f1, f2, e1, e2⟩ := oneP_spec b hD.rows fa x0 (x1.le.trans (by norm_num))
      have := posF_spec b f1 f2 fa x0 x1 e1 e2
      rw [va] at this
      exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
    · rw [ite_eq_right a3]
      have x0 := g15 a3
      rw [← va] at x0
      have := far_spec b hD fa x0
      rw [va] at this
      exact .inl ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  · rw [ite_eq_right a2]
    exact tiny_spec fx h0.ne' (by rw [hm]; norm_num at fl a2 ⊢; omega)

/-- `x < 0` by its word. -/
private theorem neg_word {x : Binary64} (fx : Fin64 x) (h0 : val x < 0) : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
  intro hc; have := (val_word_sign x fx).1 hc; linarith only [this, h0]

private theorem big_int {x : Binary64} (fx : Fin64 x) (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4330000000000000) :
    ∃ n : ℤ, val x = n := by
  have g := word_ge fx (c := 0x4330000000000000) (by norm_num) h
  rw [wa52] at g
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 52 (by norm_num at g ⊢; exact g)
  exact ⟨n, by rw [hn]; norm_num⟩

/-- **`x < 0`** off the poles. -/
theorem neg_spec (b : Bool) {D : Tabs} (hD : TabsOK D) {x : Binary64} (fx : Fin64 x) (h0 : val x < 0)
    (hn : ∀ n : ℤ, val x ≠ n) :
    Close64 (dgF b D x) (psi (val x)) 0 ∨ (Fin64 (dgF b D x) ∧ |val (dgF b D x) - psi (val x)| ≤ 2 ^ (0 : ℤ) * (1 / 2 ^ 53)) := by
  have hs := neg_word fx h0
  have g0 := word_ge fx (c := 0x3c30000000000000) (by norm_num)
  have g15 := word_ge fx (c := 0x402e000000000000) (by norm_num)
  have c52 := (word_cmp fx (c := 0x4330000000000000) (by norm_num)).1
  rw [wa0] at g0
  rw [wa15] at g15
  rw [wa52] at c52
  have fa := abs_fin fx
  have va := val_abs fx
  have vn : -val (ExecFloat.Binary.abs x) = val x := by rw [va, abs_of_neg h0, neg_neg]
  have hn' : ∀ n : ℤ, val (ExecFloat.Binary.abs x) ≠ n := fun n h => hn (-n) (by push_cast; rw [← vn, h])
  rw [← va] at g0 g15 c52
  have mx : ∀ {y : Binary64}, Fin64 y ∧ |val y - psi (val x)| ≤ max (ulp (psi (val x))) (1 / 2 ^ 53) →
      Close64 y (psi (val x)) 0 ∨ (Fin64 y ∧ |val y - psi (val x)| ≤ 2 ^ (0 : ℤ) * (1 / 2 ^ 53)) := by
    intro y hy
    rw [zpow_zero, one_mul]
    rcases le_max_iff.1 hy.2 with h | h
    · exact .inl (.inl ⟨hy.1, by rw [zpow_zero, one_mul]; exact h⟩)
    · exact .inr ⟨hy.1, h⟩
  rw [dgF_eq, ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, ite_eq_right (fun h => hs (h.2.trans (by norm_num)))]
  by_cases a2 : 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4330000000000000
  · rw [ite_eq_left a2]
    have x0 := g0 (not_lt.2 a2.1)
    by_cases a3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x402e000000000000
    · rw [ite_eq_left a3]
      have l := lt15 fx a3
      rw [← va] at l
      have := negMid_spec b hD fa x0 l hn'
      rw [vn] at this
      exact mx this
    · rw [ite_eq_right a3]
      have := negFar_spec b hD fa (g15 a3) (c52 a2.2).le hn'
      rw [vn] at this
      exact mx this
  · rw [ite_eq_right a2]
    by_cases a4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4330000000000000
    · exact .inl (tiny_spec fx h0.ne (not_le.1 fun h => a2 ⟨h, a4⟩))
    · obtain ⟨n, h⟩ := big_int fx a4
      exact absurd h (hn n)

/-- Off the ranges of the kernels and off the tiny `x`. -/
private theorem dgF_slow (b : Bool) (D : Tabs) {x : Binary64}
    (h : (0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∨ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) ∧
      0x4330000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    dgF b D x = if bits64 x = wI then x else d64 wNaN64 := by
  have h64 := toNatBits_lt64 x
  rw [dgF_eq, ite_eq_right (by omega), ite_eq_right (by split_ifs <;> omega)]
  unfold slowF
  rw [ite_eq_right]
  rw [sp64_absW, show wT0.toNat = 0x3c30000000000000 from rfl]; omega

private theorem ne_inf {x : Binary64} (h : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000) : bits64 x ≠ wI := by
  intro hc
  have := congrArg BitVec.toNat hc
  rw [sp64_bits] at this
  exact h this

/-- The negative integers. -/
private theorem int_spec (b : Bool) (D : Tabs) {x : Binary64} (fx : Fin64 x) (h0 : val x < 0) (hn : ∃ n : ℤ, val x = n) :
    dgF b D x = d64 wNaN64 := by
  have hs := neg_word fx h0
  by_cases a4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4330000000000000
  · have fa := abs_fin fx
    have va := val_abs fx
    have c52 := (word_cmp fx (c := 0x4330000000000000) (by norm_num)).1 a4
    rw [wa52] at c52
    have x1 : 1 ≤ |val x| := by
      obtain ⟨n, h⟩ := hn
      have : n ≠ 0 := by rintro rfl; rw [h, Int.cast_zero] at h0; exact lt_irrefl _ h0
      rw [h, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
    have a0 : 0x3c30000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra hc
      have := (word_cmp fx (c := 0x3c30000000000000) (by norm_num)).1 (not_le.1 hc)
      rw [wa0] at this
      norm_num at this
      linarith only [this, x1]
    have N : ∀ s l : Binary64, negF b D s l (ExecFloat.Binary.abs x) = d64 wNaN64 := fun s l =>
      negF_nan b D fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact c52.le) (by
        obtain ⟨n, h⟩ := hn
        exact ⟨-n, by rw [va, abs_of_neg h0, h]; push_cast; rfl⟩)
    rw [dgF_eq, ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, ite_eq_right (fun h => hs (h.2.trans (by norm_num))),
      ite_eq_left ⟨a0, a4⟩, N, N, ite_self]
  · rw [dgF_slow b D ⟨.inr hs, not_lt.1 a4⟩, ite_eq_right (ne_inf (by intro h; rw [h] at hs; norm_num at hs))]

/-- **The binary64 `digamma`.** -/
theorem dgFn_spec (b : Bool) {D : Tabs} (hD : TabsOK D) (name : String) : Signs64 (dgFn b D name).run 0 := by
  rw [show (dgFn b D name).run = dgF b D from funext (dgFn_run b D name)]
  refine ⟨fun x fx h0 => pos_spec b hD fx h0, fun x fx h0 hn => neg_spec b hD fx h0 hn, ?_, ?_, fun x fx h0 hn => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · have e : ExecFloat.Binary.toNatBits zero64 = 0 := toNatBits_ofNatBits_lt _ (by norm_num)
    rw [dgF_eq, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    unfold slowF
    rw [sp64_absW, e, ite_eq_left (by decide), ite_eq_right (by decide)]
    decide
  · have e : ExecFloat.Binary.toNatBits nzero64 = 0x8000000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    rw [dgF_eq, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    unfold slowF
    rw [sp64_absW, e, ite_eq_left (by decide), ite_eq_right (by decide)]
    decide
  · rw [int_spec b D fx h0 hn]; exact sp64_isNaN_nan
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [dgF_slow b D (by rw [e]; norm_num), ite_eq_left]
    decide
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [dgF_slow b D (by rw [e]; norm_num), ite_eq_right (ne_inf (by rw [e]; norm_num))]
    exact sp64_isNaN_nan
  · have k := sp64_nan_word hx
    rw [dgF_slow b D (by omega), ite_eq_right (ne_inf (by omega))]
    exact sp64_isNaN_nan

end Mathri.Special.Digamma.F64
