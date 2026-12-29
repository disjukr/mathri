/-
The first word of the pair of a row of `jincpi` is not large: the words of a table with small exponents are below `2^11`.
-/
module

public import Mathri.Special.BesselJ.F64.Rows
public import Mathri.Special.Jincpi.F64.Data
import Mathri.F64.TwoSum
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats Mathri.F64 Mathri.IR Mathri.Special.BesselJ.F64

set_option exponentiation.threshold 2000

/-- Every word of `T` is below `2^11`. -/
def smallT (T : List (BitVec 64)) : Bool := T.all fun w => decide (w.toNat / 2 ^ 52 % 2048 < 1034)

private theorem word_small {w : ℕ} (h : w / 2 ^ 52 % 2048 < 1034) (h1 : w < 2 ^ 64) : Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 2 ^ 11 := by
  have e : ExecFloat.Binary.toNatBits (SL.word w) = w := toNatBits_ofNatBits_lt _ h1
  have f : Fin64 (SL.word w) := (fin_iff_word64 _).2 (by rw [e]; omega)
  refine ⟨f, (abs_lt_of_word f (T := 1034) (by norm_num) (by rw [e]; exact h)).le.trans (by norm_num)⟩

private theorem row_small {T : List (BitVec 64)} (h : smallT T = true) (i k : ℕ) :
    Fin64 (SL.word ((rowT16 T i).getD k 0)) ∧ |val (SL.word ((rowT16 T i).getD k 0))| ≤ 2 ^ 11 := by
  rw [List.getD_eq_getElem?_getD]
  cases g : (rowT16 T i)[k]? with
  | none => exact word_small (by norm_num) (by norm_num)
  | some w =>
    have m := List.mem_of_getElem? g
    unfold rowT16 at m
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 m
    have := List.all_eq_true.1 h v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    exact word_small (by simpa using this) v.isLt

theorem rowV_big {T : List (BitVec 64)} (h : smallT T = true) (b : Bool) (i : ℕ) {a : Binary64} (fa : Fin64 a) (ha : |val a| ≤ 16) :
    |val (rowV b T i a).1| ≤ 2 ^ 40 := by
  have hw : ∀ k, wf (rowT16 T i).tail k = SL.word ((rowT16 T i).getD (k + 1) 0) := fun k => by
    unfold wf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]
  have h0 : (rowT16 T i).headD 0 = (rowT16 T i).getD 0 0 := by cases rowT16 T i <;> rfl
  obtain ⟨c1, c2⟩ := row_small h i 0
  obtain ⟨d1, d2⟩ := row_small h i 1
  obtain ⟨e1, e2⟩ := row_small h i 3
  unfold rowV kerV
  rw [hw 0, hw 2, h0]
  generalize SL.word ((rowT16 T i).getD 0 0) = c at *
  generalize SL.word ((rowT16 T i).getD (0 + 1) 0) = d at *
  generalize SL.word ((rowT16 T i).getD (2 + 1) 0) = e at *
  have B : (2 : ℝ) ^ 40 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B' : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 := (one_div_pow_le_one_div_pow_of_le (by norm_num) (Nat.zero_le _)).trans (by norm_num : (1 : ℝ) / 2 ^ 0 ≤ 1)
  have s0 := abs_sub (val a) (val c)
  obtain ⟨f1, -, v1⟩ := op_sub fa c1 (by linarith only [s0, ha, c2, B'])
  have s1 := abs_le_of_sub v1
  have s2 : |val (a - c)| ≤ 2 ^ 12 := by linarith only [s1, s0, ha, c2, z]
  have m : |val (a - c) * val e| ≤ 2 ^ 23 := by
    rw [abs_mul]; exact (mul_le_mul s2 e2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f2, -, v2⟩ := op_mul f1 e1 (m.trans (by linarith only [B']))
  have s3 := abs_le_of_sub v2
  obtain ⟨-, -, t1, -⟩ := t2s_spec d1 f2 (by linarith only [d2, B]) (by linarith only [s3, m, z, B])
  show |val (t2s d ((a - c) * e)).1| ≤ _
  have r := abs_le_of_sub (rerr (val d + val ((a - c) * e)))
  have s4 := abs_add_le (val d) (val ((a - c) * e))
  rw [t1]
  linarith only [r, s4, d2, s3, m, z]

theorem smallJ : smallT Data.T = true := by decide +kernel

end Mathri.Special.Jincpi.F64
