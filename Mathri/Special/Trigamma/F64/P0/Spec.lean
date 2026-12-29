/-
The binary64 `trigamma` (`Mathri.Special.Trigamma.F64.Fn`) keeps its promise (`Mathri.Special.Trigamma.TrigammaSpec64`):
within an ulp for every `x > 0`, given the check of its table (`RowsOK`).
-/
module

public import Mathri.Special.Trigamma.F64.Parts
public import Mathri.Special.Trigamma.Spec64
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Trigamma.F64

open Mathri.F64 Mathri.IR Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Digamma.F64 (dK dW)
open Mathri.Special.Digamma (nzero64)

set_option exponentiation.threshold 2000

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

private theorem eqW {a : BitVec 64} {n : ℕ} (hn : n < 2 ^ 64) : a = BitVec.ofNat 64 n ↔ a.toNat = n := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The model by the words. -/
theorem tgF_eq (b : Bool) (T : List (BitVec 64)) (x : Binary64) :
    tgF b T x =
      if 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4030000000000000 then
        (dK b T x (x - dW T x 12)).1 + (dK b T x (x - dW T x 12)).2
      else if 0x3e10000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x43b0000000000000 then
        if ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 then smlF b T x else bigF b x
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 then d64 0x7ff0000000000000
      else if 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x then d64 wNaN64
      else if ExecFloat.Binary.toNatBits x < 0x3e10000000000000 then
        if 0x1ff0000000000000 < ExecFloat.Binary.toNatBits x then tinyF b x else d64 0x7ff0000000000000
      else if ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 then d64 0
      else d64 w1P / x := by
  unfold tgF slowF
  have e : (0x0040000000000000#64) = 0x4030000000000000#64 - 0x3ff0000000000000#64 := by decide
  refine if_congr ?_ rfl (if_congr ?_ (if_congr ?_ rfl rfl) (if_congr ?_ rfl (if_congr ?_ rfl (if_congr ?_
    (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)))))
  · rw [e, subW (by decide), sp64_bits]; exact Iff.rfl
  · rw [subW (by decide), sp64_bits]; exact Iff.rfl
  · rw [sp64_bits]; exact Iff.rfl
  · rw [eqW (n := 0) (by norm_num), sp64_absW]
  · rw [sp64_bits]; exact Iff.rfl
  · rw [sp64_bits]; exact Iff.rfl
  · rw [sp64_bits]; exact Iff.rfl
  · rw [eqW (n := 0x7ff0000000000000) (by norm_num), sp64_bits]

private theorem wa30 : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
private theorem wa0 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa4 : wordAbs 0x4030000000000000 = 16 := by unfold wordAbs; norm_num
private theorem wa60 : wordAbs 0x43b0000000000000 = 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa512 : wordAbs 0x1ff0000000000000 = 2 ^ (-512 : ℤ) := by
  unfold wordAbs
  rw [show ((2 ^ 52 + 0x1ff0000000000000 % 2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  norm_num

/-- **`x > 0`.** -/
theorem pos_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) :
    Close64 (tgF b T x) (psi1 (val x)) 0 := by
  have s := val_word_sign x fx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc; have := s.2.1 (not_lt.1 hc); linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have fl := sp64_fin_lt fx
  have g30 := word_ge fx (c := 0x3e10000000000000) (by norm_num)
  have g0 := word_ge fx (c := 0x3ff0000000000000) (by norm_num)
  have c0 := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).1
  have g4 := word_ge fx (c := 0x4030000000000000) (by norm_num)
  have c4 := (word_cmp fx (c := 0x4030000000000000) (by norm_num)).1
  have g60 := word_ge fx (c := 0x43b0000000000000) (by norm_num)
  have c60 := (word_cmp fx (c := 0x43b0000000000000) (by norm_num)).1
  have c512 := word_cmp fx (c := 0x1ff0000000000000) (by norm_num)
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0.ne' (s.2.2.2 h)
  rw [wa30, abs_of_pos h0, hm] at g30
  rw [wa0, abs_of_pos h0, hm] at g0 c0
  rw [wa4, abs_of_pos h0, hm] at g4 c4
  rw [wa60, abs_of_pos h0, hm] at g60 c60
  rw [wa512, abs_of_pos h0, hm] at c512
  rw [hm] at fl hz
  have ok : ∀ {y : Binary64}, Fin64 y ∧ |val y - psi1 (val x)| ≤ ulp (psi1 (val x)) → Close64 y (psi1 (val x)) 0 :=
    fun h => .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩
  rw [tgF_eq, hm]
  by_cases a1 : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x4030000000000000
  · rw [ite_eq_left a1]
    exact ok (row_spec b hT fx (g0 (not_lt.2 a1.1)) (c4 a1.2))
  rw [ite_eq_right a1]
  by_cases a2 : 0x3e10000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x43b0000000000000
  · rw [ite_eq_left a2]
    by_cases a3 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000
    · rw [ite_eq_left a3]
      exact ok (smlF_spec b hT fx (g30 (not_lt.2 a2.1)) (c0 a3))
    · rw [ite_eq_right a3]
      exact ok (bigF_spec b fx (g4 (by omega)) (c60 a2.2).le)
  rw [ite_eq_right a2, ite_eq_right hz, ite_eq_right (by omega)]
  by_cases a4 : ExecFloat.Binary.toNatBits x < 0x3e10000000000000
  · rw [ite_eq_left a4]
    by_cases a5 : 0x1ff0000000000000 < ExecFloat.Binary.toNatBits x
    · rw [ite_eq_left a5]
      exact tinyF_spec b fx hs (by omega) (by omega)
    · rw [ite_eq_right a5]
      refine ovf_spec h0 ?_
      rcases lt_or_eq_of_le (not_lt.1 a5) with h | h
      · exact (c512.1 h).le
      · exact (c512.2.1 h).le
  · rw [ite_eq_right a4, ite_eq_right (by omega)]
    exact ok (inv_spec fx (g60 (by omega)))

/-- **The binary64 `trigamma`.** -/
theorem tgFn_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) (name : String) : TrigammaSpec64 (tgFn b T name).run 0 := by
  rw [show (tgFn b T name).run = tgF b T from funext (tgFn_run b T name)]
  have nan : ∀ {x : Binary64}, 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 →
      ExecFloat.Binary.isNaN (tgF b T x) = true := by
    intro x h h'
    rw [tgF_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h', ite_eq_left h]
    exact sp64_isNaN_nan
  refine ⟨fun x fx h0 => pos_spec b hT fx h0, ?_, ?_, ?_, fun x fx h0 => ?_, ?_, fun x hx => ?_⟩
  · have e : ExecFloat.Binary.toNatBits zero64 = 0 := toNatBits_ofNatBits_lt _ (by norm_num)
    rw [tgF_eq, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    decide
  · have e : ExecFloat.Binary.toNatBits nzero64 = 0x8000000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    rw [tgF_eq, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    decide
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [tgF_eq, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    decide
  · have s := val_word_sign x fx
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hc; have := s.1 hc; linarith only [this, h0]
    exact nan (by omega) (fun h => h0.ne (s.2.2.2 h))
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    exact nan (by rw [e]; norm_num) (by rw [e]; norm_num)
  · have k := sp64_nan_word hx
    exact nan (by omega) (by omega)

end Mathri.Special.Trigamma.F64
