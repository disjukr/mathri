/-
The models of the binary64 `j0`, `j1` (`jM`) on every binary64: the ranges by the words, the sign of `J₁`, and the values at
NaN, `±∞` and `±0`.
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
open Mathri.Log2 (L64Words)

set_option exponentiation.threshold 2000

variable {x : Binary64} {n : ℕ} {D : Dt}

private theorem e44 : wordAbs w44.toNat = 44 := by unfold wordAbs w44; norm_num
private theorem e60 : wordAbs w60.toNat = 1 / 2 ^ 60 := by unfold wordAbs w60; norm_num

private theorem ofW_abs (x : Binary64) : ofW (bw x &&& 0x7fffffffffffffff#64) = ExecFloat.Binary.abs x := by
  rw [abs_eq_word, ofW, absU]

private theorem sgnU (x : Binary64) : bw x &&& wSgn = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else wSgn :=
  sp64_sign_mask _ (toNatBits_lt64 x)

theorem jR_odd (x : ℝ) : jR 1 (-x) = -jR 1 x := by rw [jR_one, jR_one, neg_sq]; ring

theorem jR_even (x : ℝ) : jR 0 |x| = jR 0 x := by rw [jR_zero, jR_zero, sq_abs]

/-- The sign of `x` on `J₁(|x|)`. -/
private theorem signed (fx : Fin64 x) {v : Binary64} (h : Ok v (jR 1 |val x|)) : Ok (ofW (bw v ^^^ (bw x &&& wSgn))) (jR 1 (val x)) := by
  rw [sgnU]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, BitVec.xor_zero, ofW_bw]
    rwa [abs_of_nonneg ((val_word_sign x fx).1 hs)] at h
  · rw [ite_eq_right hs, show ofW (bw v ^^^ wSgn) = -v from sp64_xor_neg v]
    rw [abs_of_nonpos ((val_word_sign x fx).2.1 (not_lt.1 hs)), jR_odd] at h
    refine ⟨neg_fin h.1, ?_⟩
    rw [val_neg h.1, show -val v - jR 1 (val x) = -(val v - -jR 1 (val x)) by ring, abs_neg, ← ulp_neg]; exact h.2

/-- **`j0`, `j1` at every finite `x`.** -/
theorem jM_spec (b : Bool) (hn : n ≤ 1) (hr : RowsJ n D.T) (hf : FarOK (jR n) D) (fx : Fin64 x) : Ok (jM b n D x) (jR n (val x)) := by
  have va := val_abs fx
  obtain ⟨c1, c2⟩ := cmpW fx (c := w44) (by decide) e44
  obtain ⟨t1, t2⟩ := cmpW fx (c := w60) (by decide) e60
  have A := fun h0 => jA_spec (w := bw x &&& 0x7fffffffffffffff#64) b hr hf (abs_fin fx) (by rw [va]; exact abs_nonneg _) h0
    (by rw [va]; exact c1) (by rw [va]; exact c2)
  rw [va] at A
  unfold jM
  dsimp only
  rw [ofW_abs, ite_eq_left (fin_lt fx)]
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl, ← jR_even]; exact A (.inl rfl)
  · obtain rfl : n = 1 := by omega
    rw [ite_eq_right one_ne_zero]
    by_cases ht : (bw x &&& 0x7fffffffffffffff#64).toNat < w60.toNat
    · rw [ite_eq_left ht]; exact half_spec fx (t1 ht)
    · rw [ite_eq_right ht]; exact signed fx (A (.inr (t2 ht)))

private theorem zeroU (fx : Fin64 x) (h0 : val x = 0) : bw x &&& 0x7fffffffffffffff#64 = 0#64 :=
  BitVec.eq_of_toNat_eq (by rw [absU, sp64_zero fx h0]; rfl)

private theorem zeroR (fx : Fin64 x) (h0 : val x = 0) : x = ofW 0#64 ∨ x = ofW wSgn := by
  have hz := sp64_zero fx h0
  have hl := toNatBits_lt64 x
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have e : ExecFloat.Binary.toNatBits x = 0 := by omega
    exact .inl (by rw [← ofW_bw x, bw, e])
  · have e : ExecFloat.Binary.toNatBits x = 2 ^ 63 := by omega
    exact .inr (by rw [← ofW_bw x, bw, e]; rfl)

/-- Its values at NaN, `±∞` and `±0`. -/
theorem jM_ends (b : Bool) (hn : n ≤ 1) (h1 : n = 0 → jA b D 0#64 (ofW 0#64) = one64) : JEnds64 n (jM b n D) := by
  have I : ∀ s : Binary64, bw s &&& 0x7fffffffffffffff#64 = wInf → jM b n D s = ofW (if n = 0 then 0#64 else bw s &&& wSgn) := by
    intro s hs
    unfold jM coldJ
    dsimp only
    rw [hs, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · have h := nanW hx
    unfold jM coldJ
    dsimp only
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
    exact sp64_isNaN_nan
  · rw [I _ (by decide +kernel)]; interval_cases n <;> decide +kernel
  · rw [I _ (by decide +kernel)]; interval_cases n <;> decide +kernel
  · unfold jM
    dsimp only
    rw [zeroU fx h0, ite_eq_left (by decide)]
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0, ite_eq_left hn0]; exact h1 hn0
    · rw [ite_eq_right hn0, ite_eq_right hn0, ite_eq_left (by decide)]
      rcases zeroR fx h0 with rfl | rfl <;> decide +kernel

theorem j_sound (b : Bool) (hn : n ≤ 1) (hr : RowsJ n D.T) (hf : FarOK (jR n) D) (h1 : n = 0 → jA b D 0#64 (ofW 0#64) = one64) :
    JSpec64 n (jM b n D) 0 :=
  ⟨fun x fx => by rw [zpow_zero, one_mul]; exact jM_spec b hn hr hf fx, jM_ends b hn h1⟩

end Mathri.Special.BesselJ.F64
