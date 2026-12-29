/-
**`log1pmx` within one ulp** (`lFn_spec`): the program on every binary64 input.
-/
module

public import Mathri.Special.Log1pmx.F64.Fn
public import Mathri.Special.Log1pmx.Spec
import Mathri.Special.Log1pmx.Real
import Mathri.Special.Log1pmx.F64.NearErr
import Mathri.Special.F64.HalfSq
import Mathri.F64.Exact
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Log1pmx.F64

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

/-- The model by the words. -/
private theorem lF_eq (b : Bool) (W : L64Words) (x : Binary64) :
    lF b W x =
      if 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000 then nearF b x
      else if 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 <
            (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)
        then farF b W x
      else slowF x := by
  unfold lF
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · rw [subW (by decide), sp64_absW]; exact Iff.rfl
  · rw [sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    split_ifs <;> rw [subW (by decide), sp64_absW] <;> exact Iff.rfl

private theorem wa0 : wordAbs 0x3bf0000000000000 = 1 / 2 ^ 64 := by unfold wordAbs; norm_num
private theorem wa1 : wordAbs 0x3fb0000000000000 = 1 / 16 := by unfold wordAbs; norm_num
private theorem wa2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
private theorem wa3 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- `-x` from `2^64` on. -/
private theorem huge {x : ℝ} (h : 2 ^ 64 ≤ x) : |-x - log1pmxR x| ≤ ulp (log1pmxR x) := by
  have hp : 0 < 1 + x := lt_of_lt_of_le (by positivity) (h.trans (by linarith only))
  have k := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0 : ℝ) < 2 ^ 64))
  rw [Real.log_div hp.ne' (by norm_num), Real.log_pow] at k
  have l0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [h, show (0 : ℝ) ≤ 2 ^ 64 by positivity])
  have := Mathri.Real.log2_lt
  have hu := ulp_ge (log1pmxR x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have n := neg_le_abs (log1pmxR x)
  unfold log1pmxR at *
  rw [show -x - (Real.log (1 + x) - x) = -Real.log (1 + x) by ring, abs_neg, abs_of_nonneg l0]
  push_cast at k
  linarith only [k, this, hu, n, h]

/-- **Every finite `x > -1`.** -/
private theorem fin_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h1 : -1 < val x) :
    Fin64 (lF b W x) ∧ |val (lF b W x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  rw [lF_eq]
  have c0 := word_cmp fx (c := 0x3bf0000000000000) (by norm_num)
  have c1 := word_cmp fx (c := 0x3fb0000000000000) (by norm_num)
  have c2 := word_cmp fx (c := 0x43f0000000000000) (by norm_num)
  have g0 := word_ge fx (c := 0x3bf0000000000000) (by norm_num)
  have g1 := word_ge fx (c := 0x3fb0000000000000) (by norm_num)
  have g2 := word_ge fx (c := 0x43f0000000000000) (by norm_num)
  have g3 := word_ge fx (c := 0x3ff0000000000000) (by norm_num)
  have sg := sp64_val_sign fx
  have fl := sp64_fin_lt fx
  have hw := toNatBits_lt64 x
  rw [wa0] at c0 g0
  rw [wa1] at c1 g1
  rw [wa2] at c2 g2
  rw [wa3] at g3
  by_cases a1 : 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000
  · rw [ite_eq_left a1]
    exact near_spec b fx (g0 (by omega)) (c1.1 a1.2).le
  rw [ite_eq_right a1]
  by_cases a2 : 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)
  · rw [ite_eq_left a2]
    refine far_spec b hI fx h1 (g1 (by omega)) ?_
    refine (c2.1 (lt_of_lt_of_le a2.2 ?_)).le
    split_ifs <;> norm_num
  · rw [ite_eq_right a2]
    unfold slowF
    rw [sp64_absW, sp64_bits, show wT0.toNat = 0x3bf0000000000000 from rfl,
      show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl]
    by_cases b1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3bf0000000000000
    · rw [ite_eq_left b1]
      have hs := c0.1 b1
      split_ifs with b2
      · have hz : val x = 0 := by
          have := sp64_absW x
          rw [b2] at this
          exact (zero_of_magword (x := x) this.symm).2
        have hc : log1pmxR 0 = 0 := by unfold log1pmxR; simp
        rw [hz, hc, zero64_spec.2, sub_self, abs_zero]
        exact ⟨zero64_spec.1, le_trans (by positivity) (ulp64_ge_min 0)⟩
      · refine Mathri.Special.F64.halfSq_spec fx (hs.le.trans (by norm_num)) ?_
        refine (sq_near (hs.le.trans (by norm_num))).trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by norm_num at hs ⊢; linarith only [hs]) (sq_nonneg _)
    · rw [ite_eq_right b1]
      by_cases s : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have b3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x43f0000000000000 := by
          rw [ite_eq_left s] at a2; omega
        rw [ite_eq_left (by omega)]
        have v := sg (by omega)
        rw [ite_eq_left s, one_mul] at v
        have h2 := g2 b3
        rw [v, abs_of_pos (wordAbs_pos _), ← v] at h2
        exact ⟨neg_fin fx, by rw [val_neg fx]; exact huge h2⟩
      · exfalso
        have b3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
          rw [ite_eq_right s] at a2; omega
        have v := sg (by omega)
        rw [ite_eq_right s, neg_one_mul] at v
        have h3 := g3 b3
        rw [v, abs_neg, abs_of_pos (wordAbs_pos _)] at h3
        linarith only [v, h3, h1]

/-- The words from `1` on, the sign set. -/
private theorem lF_neg (b : Bool) (W : L64Words) {x : Binary64} (h1 : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    lF b W x = if bits64 x = 0xbff0000000000000#64 then ninf64 else d64 wNaN64 := by
  have hw := toNatBits_lt64 x
  rw [lF_eq, ite_eq_right (by omega), ite_eq_right (by rw [ite_eq_right h2]; omega)]
  unfold slowF
  rw [sp64_absW, sp64_bits, show wT0.toNat = 0x3bf0000000000000 from rfl,
    show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl, ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- `x ≤ -1` by the words. -/
private theorem neg_words {x : Binary64} (fx : Fin64 x) (h : val x ≤ -1) :
    0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
  have c := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
  rw [wa3] at c
  have h1 : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have := (abs_lt.1 (c.1 (not_le.1 hc))).1; linarith only [this, h]
  refine ⟨h1, fun s => ?_⟩
  have v := sp64_val_sign fx (by omega)
  rw [ite_eq_left s, one_mul] at v
  have := wordAbs_pos (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  linarith only [this, v, h]

/-- **`log1pmx` within one ulp** on every binary64 input. -/
theorem lFn_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (name : String) : Spec64 (lFn b W name).run 0 := by
  rw [show (lFn b W name).run = lF b W from funext (lFn_run b W name)]
  refine ⟨fun x fx h1 => ?_, fun x fx h0 => ?_, fun x fx h0 => ?_, fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]; exact fin_spec b hI fx h1
  · have z := sp64_zero fx h0
    rw [lF_eq, z, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    unfold slowF
    rw [sp64_absW, z, ite_eq_left (by decide), ite_eq_left]
    apply BitVec.eq_of_toNat_eq; rw [sp64_absW, z]; rfl
  · obtain ⟨n1, n2⟩ := neg_words fx h0.le
    have c := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa3, h0] at c
    rw [lF_neg b W n1 n2, ite_eq_left]
    have hw := toNatBits_lt64 x
    apply BitVec.eq_of_toNat_eq
    rw [sp64_bits, show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl]
    rcases n1.eq_or_lt with h | h
    · omega
    · have := c.2.2 h; norm_num at this
  · obtain ⟨n1, n2⟩ := neg_words fx h0.le
    rw [lF_neg b W n1 n2, ite_eq_right]
    · exact sp64_isNaN_nan
    · intro h
      have k := congrArg BitVec.toNat h
      rw [sp64_bits, show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at k
      have c := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).2.1 (by omega)
      rw [wa3, abs_of_neg (by linarith only [h0])] at c
      linarith only [c, h0]
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [lF_eq, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    unfold slowF
    rw [sp64_absW, sp64_bits, e, ite_eq_right (by decide), ite_eq_left (by decide)]
    decide
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [lF_neg b W (by rw [e]; norm_num) (by rw [e]; norm_num), ite_eq_right (by decide)]
    exact sp64_isNaN_nan
  · have k := sp64_nan_word hx
    have hw := toNatBits_lt64 x
    by_cases s : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [lF_eq, ite_eq_right (by omega), ite_eq_right (by rw [ite_eq_left s]; omega)]
      unfold slowF
      rw [sp64_absW, sp64_bits, show wT0.toNat = 0x3bf0000000000000 from rfl,
        show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right]
      · exact sp64_isNaN_nan
      · intro h
        have k := congrArg BitVec.toNat h
        rw [sp64_bits, show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at k
        omega
    · rw [lF_neg b W (by omega) s, ite_eq_right]
      · exact sp64_isNaN_nan
      · intro h
        have k := congrArg BitVec.toNat h
        rw [sp64_bits, show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at k
        omega

end Mathri.Special.Log1pmx.F64
