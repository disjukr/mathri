/-
The models of the binary64 `y0`, `y1` (`yM`) on every binary64: the ranges by the words, and the values at NaN, `±∞`, `±0`
and below 0.
-/
module

public import Mathri.Special.BesselJ.F64.Parts
import Mathri.Special.BesselIn.F64.Range
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn)
open Mathri.Special.BesselIn.F64 (absU cmpW fin_lt nanW ofW_bw)
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {x : Binary64} {n : ℕ} {D : Dt}

/-- The rows of `Y_n`. -/
def RowsY (n : ℕ) (T : List (BitVec 64)) : Prop := ∀ i, i < 127 → RowOK (yR n) T i (bY i)

private theorem e44 : wordAbs w44.toNat = 44 := by unfold wordAbs w44; norm_num
private theorem eH : wordAbs wHf.toNat = 1 / 2 := by unfold wordAbs wHf; norm_num
private theorem eLo0 : wordAbs (0x0170000000000000#64 : BitVec 64).toNat = 2 ^ (-1000 : ℤ) := by unfold wordAbs; norm_num
private theorem eLo1 : wordAbs (0x23e0000000000000#64 : BitVec 64).toNat = 2 ^ (-449 : ℤ) := by unfold wordAbs; norm_num

private theorem in_range {A B u : BitVec 64} (h : A.toNat ≤ B.toNat) : (u - A).toNat < (B - A).toNat ↔ A.toNat ≤ u.toNat ∧ u.toNat < B.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := A.isLt; have := B.isLt; have := u.isLt
  omega

private theorem val_zero_of_word (fx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) : val x = 0 := by
  have a := val_abs fx
  rw [abs_eq_word, h] at a
  have z : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := Mathri.Special.BesselIn.F64.k0.2
  rw [z] at a
  exact abs_eq_zero.1 a.symm

/-- The word of a positive number is that of its magnitude. -/
private theorem posU (fx : Fin64 x) (h : 0 < val x) : bw x &&& 0x7fffffffffffffff#64 = bw x := by
  apply BitVec.eq_of_toNat_eq
  rw [absU, show (bw x).toNat = ExecFloat.Binary.toNatBits x from sp64_bits x]
  refine Nat.mod_eq_of_lt (not_le.1 fun h' => ?_)
  have := (val_word_sign x fx).2.1 h'
  linarith only [this, h]

private theorem cmpP (fx : Fin64 x) (h : 0 < val x) {c : BitVec 64} (hc : 2 ^ 52 ≤ c.toNat) {q : ℝ} (e : wordAbs c.toNat = q) :
    ((bw x).toNat < c.toNat → val x ≤ q) ∧ (¬ (bw x).toNat < c.toNat → q ≤ val x) := by
  have := cmpW fx hc e
  rwa [posU fx h, abs_of_pos h] at this

private theorem wLo_le (n : ℕ) : (wLo n).toNat ≤ wInf.toNat := by unfold wLo; split_ifs <;> decide

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem two449 : (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) := by rw [zpow_neg, one_div]; norm_cast

/-- `Y_n` on the main path. -/
theorem yA_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 1) (hr : RowsY n D.T) (hf : FarOK (yR n) D)
    (fx : Fin64 x) (h0 : (if n = 0 then 2 ^ (-1000 : ℤ) else 2 ^ (-449 : ℤ)) ≤ val x) : Ok (yA b W n D (bw x) x) (yR n (val x)) := by
  have x0 : 0 < val x := lt_of_lt_of_le (by split_ifs <;> positivity) h0
  obtain ⟨c1, c2⟩ := cmpP fx x0 (c := w44) (by decide) e44
  obtain ⟨t1, t2⟩ := cmpP fx x0 (c := wHf) (by decide) eH
  unfold yA
  by_cases h : (bw x).toNat < wHf.toNat
  · rw [ite_eq_left h]
    interval_cases n
    · rw [ite_eq_left rfl] at h0 ⊢
      exact y0_near_spec b hI fx h0 (t1 h)
    · rw [ite_eq_right one_ne_zero] at h0 ⊢
      exact y1_near_spec b hI fx (by rw [two449]; exact h0) (t1 h)
  · rw [ite_eq_right h]
    by_cases h' : (bw x).toNat < w44.toNat
    · rw [ite_eq_left h']
      obtain ⟨i, hi, e, l, r⟩ := ixY_spec b fx (t2 h) (c1 h')
      unfold rowS
      rw [e, Nat.mod_eq_of_lt (by omega)]
      exact hr i hi b fx l r
    · rw [ite_eq_right h']; exact hf b fx (c2 h')

/-- **`y0`, `y1` at every finite `x > 0`.** -/
theorem yM_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 1) (hr : RowsY n D.T) (hf : FarOK (yR n) D)
    (fx : Fin64 x) (h0 : 0 < val x) : Close64 (yM b W n D x) (yR n (val x)) 0 := by
  have lo : ((bw x).toNat < (wLo n).toNat → val x ≤ if n = 0 then 2 ^ (-1000 : ℤ) else 2 ^ (-449 : ℤ)) ∧
      (¬ (bw x).toNat < (wLo n).toNat → (if n = 0 then 2 ^ (-1000 : ℤ) else 2 ^ (-449 : ℤ)) ≤ val x) := by
    unfold wLo
    split_ifs
    · exact cmpP fx h0 (by decide) eLo0
    · exact cmpP fx h0 (by decide) eLo1
  have f := fin_lt fx
  rw [posU fx h0] at f
  unfold yM
  dsimp only
  by_cases h : (bw x - wLo n).toNat < (wInf - wLo n).toNat
  · rw [ite_eq_left h]
    obtain ⟨g1, -⟩ := (in_range (wLo_le n)).1 h
    obtain ⟨p, q⟩ := yA_spec b hI hn hr hf fx (lo.2 (not_lt.2 g1))
    exact .inl ⟨p, by rw [zpow_zero, one_mul]; exact q⟩
  · rw [ite_eq_right h]
    have l := lo.1 (by rw [in_range (wLo_le n)] at h; omega)
    have z : bw x &&& 0x7fffffffffffffff#64 ≠ 0#64 := fun h => by
      have e := absU x
      rw [h] at e
      have := val_zero_of_word fx e.symm
      linarith only [this, h0]
    unfold coldY
    dsimp only
    rw [ite_eq_right z, ite_eq_right (not_lt.2 f.le), ite_eq_right (fun h => by rw [h] at f; exact lt_irrefl _ f)]
    interval_cases n
    · rw [ite_eq_left rfl] at l ⊢; exact y0_tiny_spec b hI fx h0 l
    · rw [ite_eq_right one_ne_zero] at l ⊢; exact y1_tiny_spec b fx h0 (by rw [two449]; exact l)

end

/-! ## The ends -/

private theorem yM_cold (b : Bool) (W : L64Words) (h : wInf.toNat ≤ (bw x).toNat ∨ (bw x).toNat < (wLo n).toNat) : yM b W n D x = coldY b W n x := by
  unfold yM
  dsimp only
  rw [ite_eq_right (by rw [in_range (wLo_le n)]; omega)]

private theorem coldY_nan (b : Bool) (W : L64Words) (hx : wInf.toNat < (bw x).toNat) (h0 : bw x &&& 0x7fffffffffffffff#64 ≠ 0#64) :
    ExecFloat.Binary.isNaN (coldY b W n x) = true := by
  unfold coldY
  dsimp only
  rw [ite_eq_right h0, ite_eq_left hx]
  exact sp64_isNaN_nan

private theorem nanU (hx : ExecFloat.Binary.isNaN x = true) : wInf.toNat < (bw x).toNat ∧ bw x &&& 0x7fffffffffffffff#64 ≠ 0#64 := by
  have h := nanW hx
  have a := absU x
  have e : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  refine ⟨by omega, fun z => ?_⟩
  rw [z] at h; exact absurd h (by decide)

private theorem negU (fx : Fin64 x) (h : val x < 0) : wInf.toNat < (bw x).toNat ∧ bw x &&& 0x7fffffffffffffff#64 ≠ 0#64 := by
  have e : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have s : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun h' => by
    have := (val_word_sign x fx).1 h'; linarith only [this, h]
  have w : wInf.toNat < 2 ^ 63 := by decide
  refine ⟨by omega, fun z => ?_⟩
  have a := absU x
  rw [z] at a
  have := val_zero_of_word fx a.symm
  linarith only [this, h]

private theorem zeroU (fx : Fin64 x) (h0 : val x = 0) : bw x &&& 0x7fffffffffffffff#64 = 0#64 :=
  BitVec.eq_of_toNat_eq (by rw [absU, sp64_zero fx h0]; rfl)

/-- The values at NaN, `±∞`, `±0` and below 0. -/
theorem yM_ends (b : Bool) (W : L64Words) (n : ℕ) (D : Dt) : YEnds64 (yM b W n D) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
  · obtain ⟨u1, u2⟩ := nanU hx
    rw [yM_cold b W (.inl u1.le)]; exact coldY_nan b W u1 u2
  · have e : bw inf64 = wInf := by decide +kernel
    rw [yM_cold b W (.inl (by rw [e]))]
    unfold coldY
    dsimp only
    rw [e, ite_eq_right (by decide), ite_eq_right (lt_irrefl _), ite_eq_left rfl]; rfl
  · have e : bw ninf64 = 0xfff0000000000000#64 := by decide +kernel
    rw [yM_cold b W (.inl (by rw [e]; decide))]
    exact coldY_nan b W (by rw [e]; decide) (by rw [e]; decide)
  · have z := zeroU fx h0
    have hc : wInf.toNat ≤ (bw x).toNat ∨ (bw x).toNat < (wLo n).toNat := by
      have a := absU x
      rw [z] at a
      have e : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
      have l := (bw x).isLt
      have w : wInf.toNat ≤ 2 ^ 63 := by decide
      have w' : 0 < (wLo n).toNat := by unfold wLo; split_ifs <;> decide
      change 0 = _ at a
      omega
    rw [yM_cold b W hc]
    unfold coldY
    dsimp only
    rw [ite_eq_left z]; rfl
  · obtain ⟨u1, u2⟩ := negU fx h0
    rw [yM_cold b W (.inl u1.le)]; exact coldY_nan b W u1 u2

theorem y_sound (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hn : n ≤ 1) (hr : RowsY n D.T) (hf : FarOK (yR n) D) : YSpec64 n (yM b W n D) 0 :=
  ⟨fun _ fx h0 => yM_spec b hI hn hr hf fx h0, yM_ends b W n D⟩

end Mathri.Special.BesselJ.F64
