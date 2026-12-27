/-
The end of `cosh` and `sinh` from `690` up (`Mathri.Sinh.shNfHuge`) in the directed modes: half the square
of `e^(a/2)`, faithful to `(e^a + c)/2` for `|c| ≤ 1` below the overflow threshold, `+∞` above
(`shNfHuge_spec`). No TMD axiom is used.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.Fn
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Core
import Mathri.Expm1.F64.AnyMode.NoFma.Big
import Mathri.Real.Exp2
import Mathri.Real.Exp
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.Expm1.F64.AnyMode.Spec

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Expm1 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem exp1025 : Real.exp (1025 * Real.log 2) = 2 ^ (1025 : ℤ) := by
  rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
  congr 1
  have : Real.log 2 ≠ 0 := by linarith only [Real.log_two_gt_d9]
  field_simp
  norm_num

private theorem wordNf_topH : wordAbs 0x408633ce8fb9f87d = 6249411755243645 / 2 ^ 43 := by
  unfold wordAbs; norm_num

private theorem wordNf_nextH : wordAbs 0x408633ce8fb9f87e = 6249411755243646 / 2 ^ 43 := by
  unfold wordAbs; norm_num

theorem shNfHuge_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h0 : 690 ≤ val a) :
    (Real.exp (val a) + 1 < 2 ^ (1025 : ℤ) ∧ ∀ c : ℝ, |c| ≤ 1 → Fin64 (shNfHuge m a) ∧
        |val (shNfHuge m a) - (Real.exp (val a) + c) / 2| ≤ ulp ((Real.exp (val a) + c) / 2)) ∨
      (2 ^ (1025 : ℤ) + 1 ≤ Real.exp (val a) ∧ shNfHuge m a = inf64) := by
  have hw := toNatBits_lt64 a
  have hpos : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign a ha).2.1 (not_lt.1 h)
    linarith only [this, h0]
  have hmod : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
    Nat.mod_eq_of_lt hpos
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat =
      ExecFloat.Binary.toNatBits a := word64_toNat a
  have va : |val a| = val a := abs_of_nonneg (by linarith only [h0])
  unfold shNfHuge
  rw [hux, show wNfTopH.toNat = 0x408633ce8fb9f87d from rfl]
  split_ifs with hv
  · right
    have hn := (abs_cmp ha (c := 0x408633ce8fb9f87e) (by norm_num) wordNf_nextH).2 (by
      rw [hmod]; omega)
    rw [va] at hn
    refine ⟨?_, emNfOvf_eq m⟩
    have h2 := (Mathri.Real.ln2_mem).2
    have : (1025 : ℝ) * Mathri.Real.ln2Hi + 1 / 2 ^ 45 ≤ 6249411755243646 / 2 ^ 43 := by
      norm_num [Mathri.Real.ln2Hi]
    have hge : 1025 * Real.log 2 + 1 / 2 ^ 45 ≤ val a := by linarith only [hn, h2, this]
    have p : Real.exp (1025 * Real.log 2) * Real.exp (1 / 2 ^ 45) ≤ Real.exp (val a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 hge
    rw [exp1025] at p
    have q := Real.add_one_le_exp (1 / 2 ^ 45 : ℝ)
    have r := (mul_le_mul_of_nonneg_left q (two_zpow_pos 1025).le).trans p
    have e3 : (2 : ℝ) ^ (45 : ℤ) ≤ 2 ^ (1025 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (45 : ℤ) = 2 ^ 45 by norm_num] at e3
    generalize (2 : ℝ) ^ (1025 : ℤ) = P at r e3 ⊢
    linarith only [r, e3]
  · left
    have c := word_cmp ha (c := 0x408633ce8fb9f87d) (by norm_num)
    have hle : val a ≤ 6249411755243645 / 2 ^ 43 := by
      refine (le_abs_self _).trans ?_
      rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits a % 2 ^ 63 ≤ 0x408633ce8fb9f87d by
        omega) with d | d
      · exact wordNf_topH ▸ (c.1 d).le
      · exact wordNf_topH ▸ (c.2.1 d).le
    have htop : val a + 1 / 2 ^ 44 ≤ 1025 * Real.log 2 := by
      have h2 := (Mathri.Real.ln2_mem).1
      have : (6249411755243645 : ℝ) / 2 ^ 43 + 1 / 2 ^ 44 ≤ 1025 * Mathri.Real.ln2Lo := by
        norm_num [Mathri.Real.ln2Lo]
      linarith only [hle, h2, this]
    have e1 : Real.exp (val a) ≤ 2 ^ (1025 : ℤ) * (1 - 1 / 2 ^ 45) := by
      have p : Real.exp (val a) ≤
          Real.exp (1025 * Real.log 2) * Real.exp (-(1 / 2 ^ 44)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [htop])
      have r : Real.exp (-(1 / 2 ^ 44)) ≤ 1 - 1 / 2 ^ 45 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        have := Real.add_one_le_exp (1 / 2 ^ 44 : ℝ)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
        norm_num
      rw [exp1025] at p
      exact p.trans (mul_le_mul_of_nonneg_left r (two_zpow_pos _).le)
    have h1025 : Real.exp (val a) + 1 < 2 ^ (1025 : ℤ) := by
      have e3 : (2 : ℝ) ^ (46 : ℤ) ≤ 2 ^ (1025 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (2 : ℝ) ^ (46 : ℤ) = 2 ^ 46 by norm_num] at e3
      generalize (2 : ℝ) ^ (1025 : ℤ) = P at e1 e3 ⊢
      linarith only [e1, e3]
    refine ⟨h1025, fun k hk => ?_⟩
    have h711 : val a ≤ 711 :=
      hle.trans (by norm_num)
    obtain ⟨ie, W, i1, i2, ft, vt, fy, w0, w5, wv, ey, ey'⟩ :=
      sqNf_core hm ha h0 h711 (c := k) (hk.trans one_le_two) rfl
    obtain ⟨fH, vH⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
      obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    set two := powW (armK (acKerNf m (ExecFloat.Binary.mul a (d64 wNfHalf) m)).2.2) with htwo
    have hhalf : (2 : ℝ) ^ ie * (1 / 2) = 2 ^ (ie - (1 : ℕ)) := by
      rw [Nat.cast_one, zpow_sub_one₀ two_ne_zero, one_div]
    have big : (2 : ℝ) ^ (600 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨ft', vt'⟩ := mulM_exact m ft fH (by
      rw [vt, vH, hhalf, abs_of_pos (two_zpow_pos _)]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans big)
      (by
        rw [vt, vH, hhalf]
        have := onGrid_of_int 1 (ie - (1 : ℕ)) (by norm_num) (by omega)
        rwa [Int.cast_one, one_mul] at this)
    rw [vt, vH, hhalf] at vt'
    have htop' : (Real.exp (val a) + k) / 2 ^ 1 ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by
      have e2 : (2 : ℝ) ^ (1025 : ℤ) = 2 * 2 ^ (1024 : ℤ) := by
        rw [show (1025 : ℤ) = 1024 + 1 by norm_num, zpow_add_one₀ two_ne_zero, mul_comm]
      have e3 : (2 : ℝ) ^ 60 ≤ 2 ^ (1024 : ℤ) := by
        rw [show (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hk' := (abs_le.1 hk).2
      rw [e2] at e1
      rw [pow_one, div_le_iff₀ two_pos]
      generalize (2 : ℝ) ^ (1024 : ℤ) = P at e1 e3 ⊢
      linarith only [e1, e3, hk']
    have H := sqNf_end m (j := 1) le_rfl i1 i2 ft vt ft' vt' fy w0 w5 wv ey ey' htop'
    rw [pow_one] at H
    exact H

end Mathri.Sinh
