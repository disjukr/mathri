/-
The high half of a binary64 `x` by its word, the low 27 bits cleared (`hi26`, in MathriIR `hi26IR`), exact in
every rounding mode: of a positive normal `x`, `x - hi26 x` is exact and at most `x/2^25`, and the square of
`hi26 x` is exact (`hi26_split`); `hi26` is monotone (`hi26_mono`). The FMA-free programs of every rounding
mode split with it.
-/
module

public import Mathri.IR
public import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Interval
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The bits of the high half. -/
def wHalf26 : BitVec 64 := 0xfffffffff8000000#64

/-- The high half: the low 27 bits of the word cleared. -/
noncomputable def hi26 (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wHalf26).toNat

/-- The high half. -/
def hi26IR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word wHalf26))

/-! ## The halves -/

private theorem and_half (w : BitVec 64) : (w &&& wHalf26).toNat = w.toNat / 2 ^ 27 * 2 ^ 27 := by
  have hm : ∀ i : Fin 64, wHalf26.getLsbD i.val = decide (27 ≤ i.val) := by decide
  have e : w &&& wHalf26 = (w >>> 27) <<< 27 := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hm ⟨i, hi⟩]
    by_cases h : 27 ≤ i
    · simp [h, hi, show ¬ i < 27 by omega, Nat.add_sub_cancel' h]
    · simp [h, show i < 27 by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  have := w.isLt
  omega

/-- **The high half** of a positive normal `x`: with `val x = M·2^E`, it is `⌊M/2^27⌋·2^(E+27)`. -/
theorem hi26_spec {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val x) :
    ∃ (M : ℕ) (E : ℤ), val x = (M : ℝ) * 2 ^ E ∧ 2 ^ 52 ≤ M ∧ M < 2 ^ 53 ∧ -1074 ≤ E ∧ E ≤ 971 ∧
      Fin64 (hi26 x) ∧ val (hi26 x) = ((M / 2 ^ 27 : ℕ) : ℝ) * 2 ^ (E + 27) := by
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨p1, p2, p3, p4⟩ := val_word_sign x fx
  have hw := toNatBits_lt64 x
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hs : w < 2 ^ 63 := by
    by_contra h
    linarith only [p2 (not_lt.1 h), x0]
  have hfin := sp64_fin_lt fx
  rw [← hwd] at hfin
  have hwf : w < 2047 * 2 ^ 52 := by omega
  have vx := val_eq_wordVal fx (by rw [← hwd]; exact hs)
  rw [← hwd] at vx
  have hn : 2 ^ 52 ≤ w := by
    by_contra h
    have : val x ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [vx]
      refine (wordVal_le (not_le.1 h).le).trans (le_of_eq ?_)
      unfold wordVal wordAbs
      norm_num
    have c : (2 : ℝ) ^ (-1022 : ℤ) < 2 ^ (-1000 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, c, h0]
  have ht : (BitVec.ofNat 64 w &&& wHalf26).toNat = w / 2 ^ 27 * 2 ^ 27 := by
    rw [and_half, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have vh : hi26 x = ExecFloat.Binary.ofNatBits (w / 2 ^ 27 * 2 ^ 27) := by
    unfold hi26; rw [← hwd, ht]
  have tb := toNatBits_ofNatBits64 (w / 2 ^ 27 * 2 ^ 27) (by omega)
  have fh : Fin64 (hi26 x) := by
    rw [vh]; unfold Fin64; rw [fin_iff_word64, tb]; omega
  have vh' : val (hi26 x) = wordVal (w / 2 ^ 27 * 2 ^ 27) := by
    rw [val_eq_wordVal fh (by rw [vh, tb]; omega), vh, tb]
  refine ⟨2 ^ 52 + w % 2 ^ 52, ((w / 2 ^ 52 : ℕ) : ℤ) - 1075, ?_, by omega, by omega, by omega,
    by omega, fh, ?_⟩
  · rw [vx, wordVal, ite_eq_right (by omega)]; rfl
  · rw [vh', wordVal, ite_eq_right (by omega), wordAbs,
      show w / 2 ^ 27 * 2 ^ 27 % 2 ^ 52 = w % 2 ^ 52 / 2 ^ 27 * 2 ^ 27 by omega,
      show w / 2 ^ 27 * 2 ^ 27 / 2 ^ 52 = w / 2 ^ 52 by omega,
      show (2 ^ 52 + w % 2 ^ 52) / 2 ^ 27 = 2 ^ 25 + w % 2 ^ 52 / 2 ^ 27 by omega,
      show 2 ^ 52 + w % 2 ^ 52 / 2 ^ 27 * 2 ^ 27 = (2 ^ 25 + w % 2 ^ 52 / 2 ^ 27) * 2 ^ 27 by
        rw [Nat.add_mul, ← pow_add],
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul, mul_assoc,
      show (((2 ^ 27 : ℕ)) : ℝ) = 2 ^ (27 : ℤ) by norm_num, mul_comm ((2 : ℝ) ^ (27 : ℤ))]

/-- The facts of the split: the low half is exact and small, and the square of the high one exact. -/
theorem hi26_split {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-460 : ℤ) ≤ val x)
    (h1 : val x ≤ 2 ^ (510 : ℤ)) :
    Fin64 (hi26 x) ∧ 0 ≤ val (hi26 x) ∧ val (hi26 x) ≤ val x ∧
      val x - val (hi26 x) ≤ val x / 2 ^ 25 ∧ OnGrid (val x - val (hi26 x)) ∧
      OnGrid (val (hi26 x) * val (hi26 x)) := by
  obtain ⟨M, E, vx, m0, m1, e0, e1, fh, vh⟩ := hi26_spec fx
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
  have pE := two_zpow_pos E
  set K := M / 2 ^ 27 with hK
  set R := M % 2 ^ 27 with hR
  have hM : M = 2 ^ 27 * K + R := (Nat.div_add_mod M (2 ^ 27)).symm
  have vh2 : val (hi26 x) = ((2 ^ 27 * K : ℕ) : ℝ) * 2 ^ E := by
    rw [vh, zpow_add₀ (by norm_num), Nat.cast_mul,
      show (((2 ^ 27 : ℕ)) : ℝ) = 2 ^ (27 : ℤ) by norm_num]
    ring
  have vd : val x - val (hi26 x) = (R : ℝ) * 2 ^ E := by
    rw [vx, vh2, hM, Nat.cast_add]; ring
  have hR1 : R < 2 ^ 27 := Nat.mod_lt _ (by norm_num)
  have hE : -513 ≤ E := by
    by_contra c
    have h2 : (M : ℝ) < 2 ^ 53 := by exact_mod_cast m1
    have h3 : val x < 2 ^ 53 * 2 ^ E := by rw [vx]; exact mul_lt_mul_of_pos_right h2 pE
    have h4 : (2 : ℝ) ^ 53 * 2 ^ E ≤ 2 ^ (-460 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [h0, h3, h4]
  have hE1 : E ≤ 458 := by
    by_contra c
    have h2 : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast m0
    have h3 : 2 ^ 52 * 2 ^ E ≤ val x := by rw [vx]; exact mul_le_mul_of_nonneg_right h2 pE.le
    have h4 : (2 : ℝ) ^ (511 : ℤ) ≤ 2 ^ 52 * 2 ^ E := by
      rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h5 : (2 : ℝ) ^ (510 : ℤ) < 2 ^ (511 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h3, h4, h5]
  refine ⟨fh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vh2]; positivity
  · have : 0 ≤ (R : ℝ) * 2 ^ E := by positivity
    linarith only [this, vd]
  · rw [vd, le_div_iff₀ (by positivity), vx]
    have h : R * 2 ^ 25 ≤ M := by omega
    have h' : (R : ℝ) * 2 ^ 25 ≤ M := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' pE.le
    linarith only [this]
  · rw [vd]
    have hr : |((R : ℕ) : ℤ)| < 2 ^ 53 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hR1.trans (by norm_num)
    have := onGrid_of_int (R : ℤ) E hr (by omega)
    simpa using this
  · have hK1 : K < 2 ^ 26 := by omega
    have hKK : K * K < 2 ^ 53 := by
      have := Nat.mul_lt_mul'' hK1 hK1
      omega
    have e : val (hi26 x) * val (hi26 x) = (((K * K : ℕ) : ℤ) : ℝ) * 2 ^ (2 * E + 54) := by
      rw [vh, show 2 * E + 54 = (E + 27) + (E + 27) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)
        (E + 27) (E + 27)]
      push_cast; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hKK

/-- The high halves of `b ≤ a` are in the same order. -/
theorem hi26_mono {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hb : (2 : ℝ) ^ (-1000 : ℤ) ≤ val b)
    (h : val b ≤ val a) : val (hi26 b) ≤ val (hi26 a) := by
  have pos : ∀ {x : Binary64}, Fin64 x → (2 : ℝ) ^ (-1000 : ℤ) ≤ val x →
      ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 ∧
        val x = wordVal (ExecFloat.Binary.toNatBits x) ∧
        val (hi26 x) = wordVal (ExecFloat.Binary.toNatBits x / 2 ^ 27 * 2 ^ 27) := by
    intro x fx h0
    have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
    have hw := toNatBits_lt64 x
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra c
      linarith only [(val_word_sign x fx).2.1 (not_lt.1 c), x0]
    have hfin := sp64_fin_lt fx
    have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wHalf26).toNat =
        ExecFloat.Binary.toNatBits x / 2 ^ 27 * 2 ^ 27 := by
      rw [and_half, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    have vh : hi26 x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x / 2 ^ 27 * 2 ^ 27) := by
      unfold hi26; rw [ht]
    have tb := toNatBits_ofNatBits64 (ExecFloat.Binary.toNatBits x / 2 ^ 27 * 2 ^ 27) (by omega)
    have fh : Fin64 (hi26 x) := by
      rw [vh]; unfold Fin64; rw [fin_iff_word64, tb]; omega
    exact ⟨by omega, val_eq_wordVal fx hs,
      by rw [val_eq_wordVal fh (by rw [vh, tb]; omega), vh, tb]⟩
  obtain ⟨-, va, vha⟩ := pos fa (hb.trans h)
  obtain ⟨-, vb, vhb⟩ := pos fb hb
  rw [vha, vhb]
  have hw : ExecFloat.Binary.toNatBits b ≤ ExecFloat.Binary.toNatBits a ∨
      val (hi26 b) = val (hi26 a) := by
    rcases le_or_gt (ExecFloat.Binary.toNatBits b) (ExecFloat.Binary.toNatBits a) with c | c
    · exact .inl c
    · have : val a ≤ val b := by rw [va, vb]; exact wordVal_le c.le
      have e : val b = val a := le_antisymm h this
      rw [va, vb] at e
      refine .inr ?_
      have e' : ExecFloat.Binary.toNatBits b = ExecFloat.Binary.toNatBits a := by
        rcases lt_trichotomy (ExecFloat.Binary.toNatBits b) (ExecFloat.Binary.toNatBits a) with l | l | l
        · exact absurd (wordVal_lt l) (by rw [e]; exact lt_irrefl _)
        · exact l
        · exact absurd (wordVal_lt l) (by rw [e]; exact lt_irrefl _)
      rw [vhb, vha, e']
  rcases hw with c | c
  · refine wordVal_le (Nat.mul_le_mul_right _ (Nat.div_le_div_right c))
  · rw [← vhb, ← vha]; exact c.le

/-! ## The kernel -/

end Mathri.F64
