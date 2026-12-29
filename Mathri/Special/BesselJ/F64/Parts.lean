/-
The parts of the binary64 `j0`, `j1`: the rows and the far path together (`jA`), and `x/2` for tiny `x`.
-/
module

public import Mathri.Special.BesselJ.F64.Idx
public import Mathri.Special.BesselJ.F64.Spec
import Mathri.Special.BesselIn.F64.Range
import Mathri.Special.Jincpi.Real
import Mathri.F64.Near
import Mathri.F64.Exact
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

/-! ## The parts -/

/-- `v` is finite and within an ulp of `r`. -/
def Ok (v : Binary64) (r : ℝ) : Prop := Fin64 v ∧ |val v - r| ≤ ulp r

/-- The far path is good for `F`. -/
def FarOK (F : ℝ → ℝ) (D : Dt) : Prop := ∀ (b : Bool) {a : Binary64}, Fin64 a → 44 ≤ val a → Ok (farR b D.D.toC D.cs D.off a) (F (val a))

/-- The rows of `J_n`; the row 0 from `2^-60` on where it has a zero. -/
def RowsJ (n : ℕ) (T : List (BitVec 64)) : Prop :=
  (∀ i, 1 ≤ i → i < 113 → RowOK (jR n) T i (bJ i)) ∧
  ∀ (f : Bool) {a : Binary64}, Fin64 a → 0 ≤ val a → val a ≤ (bJ 0).2 → (n = 0 ∨ 1 / 2 ^ 60 ≤ val a) →
    Ok ((rowV f T 0 a).1 + (rowV f T 0 a).2) (jR n (val a))

/-- `J_n(a)` from the tables and the far path. -/
theorem jA_spec (b : Bool) (hr : RowsJ n D.T) (hf : FarOK (jR n) D) {a : Binary64} {w : BitVec 64} (fa : Fin64 a) (h0 : 0 ≤ val a)
    (hn : n = 0 ∨ 1 / 2 ^ 60 ≤ val a) (h1 : w.toNat < w44.toNat → val a ≤ 44) (h2 : ¬ w.toNat < w44.toNat → 44 ≤ val a) :
    Ok (jA b D w a) (jR n (val a)) := by
  unfold jA
  by_cases h : w.toNat < w44.toNat
  · rw [ite_eq_left h]
    obtain ⟨i, hi, e, l, r⟩ := ixJ_spec b fa h0 (h1 h)
    unfold rowS
    rw [e, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact hr.2 b fa h0 r hn
    · exact hr.1 i hp hi b fa l r
  · rw [ite_eq_right h]; exact hf b fa (h2 h)

private theorem tsHalf {A : ℝ} (hA : OnGrid A) (h : 2 ^ (-1021 : ℤ) ≤ |A|) : OnGrid (A / 2) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hA
  rcases eq_or_lt_of_le he with rfl | he'
  · exfalso
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-1074 : ℤ) by positivity)] at h
    have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (-1074 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e2] at h
    have := le_of_mul_le_mul_right h (by positivity)
    rw [← Int.cast_abs] at this
    have : (2 : ℤ) ^ 53 ≤ |m| := by exact_mod_cast this
    omega
  · refine ⟨m, e - 1, ?_, hm, by omega⟩
    rw [zpow_sub_one₀ (by norm_num)]; ring

/-- `x/2` for tiny `x`. -/
theorem half_spec (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 60) : Ok (x * d64 0x3fe0000000000000) (jR 1 (val x)) := by
  obtain ⟨fH, vH⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vH
  have vH : val (d64 0x3fe0000000000000) = 1 / 2 := vH
  have x1 : |val x| ≤ 1 := h.trans (by norm_num)
  obtain ⟨f, v⟩ := mul_ok fx fH (by rw [vH, abs_mul]; norm_num; linarith only [x1])
  refine ⟨f, ?_⟩
  -- `J₁` next to `x/2`
  have hJ : |jR 1 (val x) - val x / 2| ≤ |val x| / 2 ^ 56 := by
    have e : ∀ t : ℝ, jR 1 t = t / 2 * E (ic 1) (-(|t| ^ 2 / 4)) := fun t => by rw [sq_abs]; exact jR_one t
    rcases eq_or_ne (val x) 0 with z | z
    · rw [e, z]; norm_num
    · have p := abs_pos.2 z
      have g := Mathri.Special.Jincpi.jinc_one p (h.trans (by norm_num))
      rw [Mathri.Special.Jincpi.jR_div p] at g
      rw [e, show val x / 2 * E (ic 1) (-(|val x| ^ 2 / 4)) - val x / 2 = val x / 2 * (E (ic 1) (-(|val x| ^ 2 / 4)) - 1) by ring, abs_mul]
      refine (mul_le_mul_of_nonneg_left g (abs_nonneg _)).trans (le_of_eq ?_)
      rw [abs_div, abs_two]; ring
  rw [vH, show val x * (1 / 2) = val x / 2 by ring] at v
  by_cases hs : |val x| < 2 ^ (-1021 : ℤ)
  · have r := rnd_half (z := val x / 2) (-1021) le_rfl (by
      rw [abs_div, abs_two]; exact (half_le_self (abs_nonneg _)).trans_lt hs)
    rw [← v] at r
    refine le_trans ?_ (ulp64_ge_min _)
    have k : |val x| / 2 ^ 56 ≤ 2 ^ (-1075 : ℤ) := by
      rw [div_le_iff₀ (by positivity)]
      refine hs.le.trans ?_
      rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have t : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) := by rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]; ring
    rw [show (-1021 : ℤ) - 54 = -1075 by norm_num] at r
    rw [t, show val (x * d64 0x3fe0000000000000) - jR 1 (val x) = (val (x * d64 0x3fe0000000000000) - val x / 2) - (jR 1 (val x) - val x / 2) by ring]
    exact (abs_sub _ _).trans (add_le_add r (hJ.trans k))
  · rw [v, roundAt_of_onGrid (tsHalf (onGrid_val fx) (not_lt.1 hs)), abs_sub_comm]
    refine hJ.trans (le_trans ?_ (ulp_ge _))
    have a := abs_sub_abs_le_abs_sub (val x / 2) (jR 1 (val x))
    rw [abs_sub_comm (val x / 2), abs_div, abs_two] at a
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_cast]
    have p := abs_nonneg (val x)
    norm_num at hJ a ⊢
    linarith only [hJ, a, p]

end Mathri.Special.BesselJ.F64
