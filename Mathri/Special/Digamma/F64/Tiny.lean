/-
The binary64 `digamma` for `|x| < 2^-60`: `-1/x` is within an ulp, and overflows for `|x| ≤ 2^-1024` as `ψ` does.
-/
module

public import Mathri.Special.Digamma.F64.Parts
public import Mathri.F64.Result
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `ψ(x)` against `-1/x`. -/
private theorem psi_tiny {x : ℝ} (h0 : x ≠ 0) (h : |x| ≤ 1 / 2 ^ 60) : |psi x + 1 / x| ≤ 1 := by
  have h' := abs_le.1 h
  have hr : Reg x := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h1 | h1
    · exact h0 (by rw [hn, h1]; simp)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
      linarith only [this, hn, h'.1]
  rw [← psi_step hr]
  have a := abs_le.1 psi1_near.2
  have m2 := psi_mono (x := x + 1) (y := 2) (by linarith only [h'.1]) (by linarith only [h'.2])
  have m1 := psi_mono (x := 1 / 2) (y := x + 1) (by norm_num) (by linarith only [h'.1])
  -- `ψ` moves little next to `1`
  have k := abs_psi_expand_le (c := 1) (h := x) (r := 1 / 2 ^ 60) (by norm_num) h (by norm_num) 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, zero_add] at k
  have z := hz2_le (le_refl (1 : ℝ))
  have z0 := Mathri.Real.hz_nonneg 2 (c := 1) (by norm_num)
  have b := abs_le.1 psi1_near.1
  have e : |x| * (Mathri.Real.hz 2 1 / (1 - 1 / 2 ^ 60 / 1)) ≤ 1 / 16 := by
    refine (mul_le_mul h (div_le_div_of_nonneg_left z0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
      (div_nonneg z0 (by norm_num)) (by positivity)).trans ?_
    norm_num at z ⊢; linarith only [z]
  have k' := abs_le.1 (k.trans e)
  rw [add_comm x 1, abs_le]
  constructor <;> linarith only [k'.1, k'.2, b.1, b.2]

/-- The word of a tiny number. -/
private theorem sub_abs {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
  have h64 := toNatBits_lt64 x
  rw [val_of_word_sub x (by omega), show ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega,
    abs_mul, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), Nat.abs_cast]
  split_ifs <;> simp

/-- `-1/x` is finite above `2^-1024`. -/
private theorem div_fin' {x : Binary64} (fx : Fin64 x) (h : 0x0004000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (d64 wNOne / x) := by
  obtain ⟨fm, vm⟩ := none_spec
  have hx : (2 ^ 50 + 1) * (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| := by
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · rw [sub_abs hs]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((2 ^ 50 + 1 : ℕ) : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) := Nat.cast_le.2 h
      norm_num at this ⊢; exact this
    · have := word_ge fx (c := 2 ^ 52) le_rfl hs
      refine le_trans ?_ this
      rw [show wordAbs (2 ^ 52) = 2 ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) by unfold wordAbs; norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hx0 : 0 < |val x| := lt_of_lt_of_le (by positivity) hx
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee fm fx ?_ ?_
  · cases hz : (ExecFloat.Binary.toModel x).isZero
    · rfl
    · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) (abs_pos.1 hx0)
  · change |val (d64 wNOne) / val x| ≤ (Model.posMaxFinite fmt).toReal
    rw [vm, abs_div, abs_neg, abs_one, posMax_eq, div_le_iff₀ hx0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
    rw [show (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) * ((2 ^ 50 + 1) * 2 ^ (-1074 : ℤ)) =
      9007199254740991 * (2 ^ 50 + 1) * (2 ^ (971 : ℤ) * 2 ^ (-1074 : ℤ)) by ring, ← zpow_add₀ (by norm_num)]
    norm_num

private theorem sgn_word (w : BitVec 64) :
    w &&& 0x8000000000000000#64 = if w.toNat < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
  have hw := w.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : w.toNat < 2 ^ 63
  · rw [ite_eq_left h, Nat.div_eq_of_lt h]; rfl
  · rw [ite_eq_right h, show w.toNat / 2 ^ 63 = 1 by omega]; rfl

/-- **Tiny `x`.** -/
theorem tiny_spec {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000) :
    Close64 (slowF x) (psi (val x)) 0 := by
  have hx : |val x| ≤ 1 / 2 ^ 60 := by
    have := (word_cmp fx (c := 0x3c30000000000000) (by norm_num)).1 h
    rw [show wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 by unfold wordAbs; norm_num] at this
    exact this.le
  have hP := psi_tiny h0 hx
  have hx0 : 0 < |val x| := abs_pos.2 h0
  have hQ : 2 ^ 60 ≤ |1 / val x| := by
    rw [abs_div, abs_one, le_div_iff₀ hx0]; norm_num at hx ⊢; linarith only [hx]
  have t := abs_sub_abs_le_abs_sub (-(1 / val x)) (psi (val x))
  rw [abs_neg, abs_sub_comm, sub_neg_eq_add] at t
  unfold slowF
  rw [sp64_absW, ite_eq_left (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT0.toNat from h)]
  by_cases ht : 0x0004000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left (show wTi.toNat < _ from ht)]
    have f := div_fin' fx ht
    refine .inl ⟨f, ?_⟩
    rw [div_val fx f, none_spec.2, zpow_zero, one_mul]
    refine faithful ?_
    have hu := ulp_ge (psi (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    rw [show -1 / val x - psi (val x) = -(psi (val x) + 1 / val x) by ring, abs_neg]
    linarith only [hP, hu, t, hQ]
  · rw [ite_eq_right (show ¬ wTi.toNat < _ from ht)]
    have hb : |val x| ≤ 2 ^ (-1024 : ℤ) := by
      rw [sub_abs (by omega)]
      have : ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) ≤ ((2 ^ 50 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [show ((2 ^ 50 : ℕ) : ℝ) = 2 ^ (50 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      norm_num
    have hB : (2 : ℝ) ^ (1024 : ℤ) ≤ |1 / val x| := by
      rw [abs_div, abs_one, le_div_iff₀ hx0]
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hu0 := ulp64_ge_min (psi (val x))
    refine .inr ⟨?_, ?_⟩
    · have s := val_word_sign x fx
      have hP' := abs_le.1 hP
      have h64 := toNatBits_lt64 x
      unfold infOf64
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have p : 0 < val x := lt_of_le_of_ne (s.1 hs) (Ne.symm h0)
        have : 0 < 1 / val x := by positivity
        rw [abs_of_pos this] at hQ
        rw [ite_eq_left (by linarith only [hP'.2, hQ])]
        congr 1
        rw [sgn_word (bits64 x), sp64_bits, ite_eq_left hs]; rfl
      · have p : val x < 0 := lt_of_le_of_ne (s.2.1 (not_lt.1 hs)) h0
        have : 1 / val x < 0 := by rw [one_div]; exact inv_lt_zero.2 p
        rw [abs_of_neg this] at hQ
        rw [ite_eq_right (by linarith only [hP'.1, hQ])]
        congr 1
        rw [sgn_word (bits64 x), sp64_bits, ite_eq_right hs]; rfl
    · rw [max64_def, zpow_zero, one_mul]
      have : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
      rw [this] at hB
      have h971 : (2 : ℝ) ≤ 2 ^ 971 := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ 971 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hu1 : 0 ≤ ulp (psi (val x)) := le_trans (by positivity) hu0
      generalize (2 : ℝ) ^ 1024 = A at *
      generalize (2 : ℝ) ^ 971 = B at *
      linarith only [hB, t, hP, h971, hu1]

end Mathri.Special.Digamma.F64
