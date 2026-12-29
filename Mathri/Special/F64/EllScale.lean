/-
The scaling of the incomplete elliptic integrals for a large argument: from `2^100` on the program works on `2^-530·φ`
and multiplies the result by `2^530`, exactly or up to overflow (`scP`, `scP_ok`, `final_close`).
-/
module

public import Mathri.F64.Result
public import Mathri.Special.F64.Dq
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.F64.TwoSum
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Special.F64.RootScale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The scale and its inverse. -/
def scP (x : Binary64) : Binary64 × Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) < 0x4630000000000000#64 then (d64 0x3ff0000000000000, d64 0x3ff0000000000000)
  else (d64 0x1ed0000000000000, d64 0x6110000000000000)

/-- `sc = ς = 2^-m` and `is = 2^m`, `m = 0` for `X < 2^100` and `530` from there on. -/
structure ScOK (sc is : Binary64) (ς X : ℝ) : Prop where
  fc : Fin64 sc
  fi : Fin64 is
  vc : val sc = ς
  h : ς = 1 ∧ val is = 1 ∧ X < 2 ^ 100 ∨ ς = 1 / 2 ^ 530 ∧ val is = 2 ^ 530 ∧ 2 ^ 100 ≤ X

theorem ScOK.bounds {sc is : Binary64} {ς X : ℝ} (h : ScOK sc is ς X) : 0 < ς ∧ ς ≤ 1 ∧ ς * val is = 1 := by
  rcases h.h with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b] <;> norm_num

/-- **The choice.** -/
theorem scP_ok {x : Binary64} (fx : Fin64 x) (x0 : 0 < val x) : ∃ ς, ScOK (scP x).1 (scP x).2 ς (val x) ∧ OnGrid (val x * ς) := by
  have o1 := of_decodes (show decodes 0x3ff0000000000000 1 = true by decide +kernel)
  have o2 := of_decodes (show decodes 0x1ed0000000000000 (1 / 2 ^ 530) = true by decide +kernel)
  have o3 := of_decodes (show decodes 0x6110000000000000 (2 ^ 530) = true by decide +kernel)
  have v1 : val (d64 0x3ff0000000000000) = 1 := by have := o1.2; push_cast at this; exact this
  have v2 : val (d64 0x1ed0000000000000) = 1 / 2 ^ 530 := by have := o2.2; push_cast at this; exact this
  have v3 : val (d64 0x6110000000000000) = 2 ^ 530 := by have := o3.2; push_cast at this; exact this
  have lt := toNatBits_lt64 x
  have w := val_word_sign x fx
  have w63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra q; exact absurd (w.2.1 (not_lt.1 q)) (not_le.2 x0)
  unfold scP
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) < 0x4630000000000000#64) ↔ ExecFloat.Binary.toNatBits x < 1123 * 2 ^ 52 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact Iff.rfl
  by_cases h : ExecFloat.Binary.toNatBits x < 1123 * 2 ^ 52
  · rw [ite_eq_left (e.2 h)]
    have := abs_lt_of_word fx (T := 1123) (by norm_num) (by omega)
    rw [abs_of_pos x0] at this
    refine ⟨1, ⟨o1.1, o1.1, v1, .inl ⟨rfl, v1, this.trans_le (by norm_num)⟩⟩, by rw [mul_one]; exact onGrid_val fx⟩
  · rw [ite_eq_right (fun q => h (e.1 q))]
    have g : (2 : ℝ) ^ 100 ≤ val x := by
      have := le_abs_of_word fx (T := 1123) (by norm_num) (by omega)
      rw [abs_of_pos x0] at this
      exact le_trans (le_of_eq (by norm_num)) this.1
    refine ⟨1 / 2 ^ 530, ⟨o2.1, o3.1, v2, .inr ⟨rfl, v3, g⟩⟩, ?_⟩
    have := RootFaithful.onGrid_scale_down (onGrid_val fx) (k := 100) (m := -530) (by rw [abs_of_pos x0]; exact le_trans (by norm_num) g) (by norm_num)
    rwa [show (2 : ℝ) ^ (-530 : ℤ) = 1 / 2 ^ 530 by norm_num] at this

/-- **The last sum and the scaling back.** -/
theorem final_close {sc is p L : Binary64} {ς X Φ : ℝ} (h : ScOK sc is ς X) (fp : Fin64 p) (fL : Fin64 L) (X0 : 1 / 2 ^ 30 ≤ X) (X1 : X ≤ 2 ^ 1024) (XΦ : X / 100 ≤ Φ)
    (Φ1 : Φ ≤ 1024 * (X + 1))
    (e : |val p + val L - ς * Φ| ≤ 4999 / 10000 / 2 ^ 53 * (ς * Φ)) : Close64 ((p + L) * is) Φ 0 := by
  obtain ⟨ς0, ς1, ςi⟩ := h.bounds
  have Φ0 : 0 < Φ := lt_of_lt_of_le (by positivity) ((div_le_div_of_nonneg_right X0 (by norm_num)).trans XΦ)
  have v0 : 0 < ς * Φ := mul_pos ς0 Φ0
  have lo : (1 : ℝ) / 2 ^ 600 ≤ ς * Φ ∧ ς * Φ ≤ 2 ^ 900 := by
    rcases h.h with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · refine ⟨by rw [a, one_mul]; exact le_trans (by norm_num) ((div_le_div_of_nonneg_right X0 (by norm_num)).trans XΦ), ?_⟩
      rw [a, one_mul]
      have : (1024 : ℝ) * (2 ^ 100 + 1) ≤ 2 ^ 900 := by norm_num
      linarith only [this, c, Φ1]
    · rw [a]
      constructor
      · have := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right c (by norm_num : (0 : ℝ) ≤ 100)).trans XΦ) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact le_trans (by norm_num) this
      · have := mul_le_mul_of_nonneg_left (Φ1.trans (mul_le_mul_of_nonneg_left (add_le_add_left X1 1) (by norm_num))) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact this.trans (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v, v = ς * Φ := ⟨_, rfl⟩
  have Φv : Φ = v * val is := by rw [hv]; linear_combination -Φ * ςi
  rw [← hv] at e lo v0
  have e1 := abs_le.1 e
  have k0 : (4999 : ℝ) / 10000 / 2 ^ 53 * v ≤ 1 / 2 ^ 53 * v / 2 := by linarith only [v0]
  have big : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 1000 := by norm_num
  have fs : Fin64 (p + L) := add_fin fp fL (by
    rw [abs_le]
    have : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (1000 : ℕ) by norm_cast] at this
    constructor <;> linarith only [e1.1, e1.2, k0, v0, lo.2, big, this])
  have vs := add_val fs
  have u1 := ulp_ge v
  rw [abs_of_pos v0] at u1
  have near : |val (p + L) - v| ≤ ulp v := by
    rw [vs]
    exact faithful (e.trans (by rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1; linarith only [k0, u1]))
  have pos : 0 < val (p + L) := by
    have r := abs_le.1 (rerr (val p + val L))
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 600) := by norm_num
    have y0 : 0 < val p + val L := by linarith only [e1.1, k0, v0]
    rw [abs_of_pos y0] at r
    rw [vs]; linarith only [r.1, t, lo.1, e1.1, k0, v0, y0]
  have n0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 600 := by norm_num
  -- the scaling
  have ⟨m, m0, hm⟩ : ∃ m : ℕ, m ≤ 530 ∧ val is = 2 ^ (m : ℤ) := by
    rcases h.h with ⟨-, b, -⟩ | ⟨-, b, -⟩
    · exact ⟨0, by norm_num, by rw [b]; norm_num⟩
    · exact ⟨530, le_rfl, by rw [b]; norm_cast⟩
  have i0 : 1 ≤ val is := by rw [hm]; exact one_le_zpow₀ (by norm_num) (by positivity)
  have U : ulp Φ = ulp v * val is := by
    rw [Φv, hm]
    refine ulp_mul_two_zpow _ (by rw [abs_of_pos v0]; exact n0.trans lo.1) ?_
    rw [← hm, abs_of_pos (mul_pos v0 (by linarith only [i0]))]
    exact (n0.trans lo.1).trans (le_mul_of_one_le_right v0.le i0)
  have near' : |val (p + L) * val is - Φ| ≤ ulp Φ := by
    rw [U, Φv, ← sub_mul, abs_mul, abs_of_pos (show 0 < val is by linarith only [i0])]
    exact mul_le_mul_of_nonneg_right near (by linarith only [i0])
  have g : OnGrid (val (p + L) * val is) := by rw [hm]; exact RootFaithful.onGrid_scale_up (onGrid_val fs) (by positivity)
  rcases mul_ovf fs h.fi (mul_pos pos (by linarith only [i0])) with ⟨f, w⟩ | ⟨w, l⟩
  · refine .inl ⟨f, ?_⟩
    rw [w, roundAt_of_onGrid g, zpow_zero, one_mul]; exact near'
  · refine .inr ⟨?_, ?_⟩
    · rw [w]; unfold infOf64; rw [ite_eq_right (not_lt.2 Φ0.le)]
    · rw [abs_of_pos Φ0, zpow_zero, one_mul, max64_def]
      rw [posMax_eq] at l
      have : (2 : ℝ) ^ 1024 - 2 ^ 971 = 9007199254740991 * 2 ^ (971 : ℤ) := by norm_num
      linarith only [this, l, (abs_le.1 near').2]

end Mathri.Special.F64
