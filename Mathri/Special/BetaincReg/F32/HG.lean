/-
Stirling's correction `1/G(z) = e^-(log Γ(z) - (z - 1/2)·log z + z - log(2π)/2)` for `z ≥ 8` in binary64, a polynomial in `1/z` (`hF_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.RgData
public import Mathri.Special.GammaInc.F32.Fn
public import Mathri.Special.GammaInc.LoopsErr
public import Mathri.Special.GammaInc.GStar
import Mathri.Special.GammaInc.Words
import Mathri.Real.TaylorModel
import Mathri.Real.StirlingK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32
open Mathri.Erf (dq)

/-- The polynomial at `u = 1/z`. -/
def hF (U : Binary64) : Binary64 := estF (sqs U 3) (cs64 wH)

private theorem chk : wsOK 1 wH = true ∧ wH ≠ [] ∧ wH.length ≤ 2 ^ 3 ∧ pabs (wH.map dq) (1 / 8) ≤ 2 ∧ pabs (pshift stL (1 / 16)) (1 / 16) + 0 ≤ 1 ∧
    pabs (padd (tmExp (1 / 16) 14 60 8 ⟨pshift stL (1 / 16), 0⟩).p (psmul (-1) (pshift (wH.map dq) (1 / 16)))) (1 / 16) +
      (tmExp (1 / 16) 14 60 8 ⟨pshift stL (1 / 16), 0⟩).e ≤ 1 / 2 ^ 37 := by
  decide +kernel

private theorem stir_near {z : ℝ} (hz : 8 ≤ z) :
    |stirEK 5 z| ≤ 1 / 2 ^ 36 ∧ lnG z = -pv stL (1 / z) + stirEK 5 z ∧ |pv stL (1 / z)| ≤ 1 / 90 := by
  have a0 : 0 < z := by linarith only [hz]
  have hu : |1 / z| ≤ ((1 / 8 : ℚ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]; push_cast; exact one_div_le_one_div_of_le (by norm_num) hz
  -- the remainder of Stirling's series
  have hE : |stirEK 5 z| ≤ 1 / 2 ^ 36 := by
    refine (abs_stirEK_le (K := 5) (by norm_num) a0).trans ?_
    have hD : stirDK 5 ≤ 1 / 60 := by
      unfold stirDK
      rw [div_le_iff₀ (by positivity)]
      have h6 : (6.283 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
      have := pow_le_pow_left₀ (by norm_num) h6 (2 * 5)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
      norm_num [Nat.factorial]
    have h9 := pow_le_pow_left₀ (by norm_num) hz 9
    norm_num at h9 ⊢
    rw [div_le_iff₀ (by positivity)]
    linarith only [hD, h9]
  have hl : lnG z = -pv stL (1 / z) + stirEK 5 z := by
    have : stirEK 5 z = lnG z - stirCorrK 5 z := by unfold stirEK lnG; ring
    rw [this, corr5]; ring
  have k3 := (abs_pv_le hu stL).trans (show ((pabs stL (1 / 8) : ℚ) : ℝ) ≤ 1 / 90 by
    have : pabs stL (1 / 8) ≤ 1 / 90 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; exact this)
  exact ⟨hE, hl, k3⟩

theorem lnG_abs {z : ℝ} (hz : 8 ≤ z) : |lnG z| ≤ 1 / 80 := by
  obtain ⟨hE, hl, k3⟩ := stir_near hz
  rw [hl]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; norm_num at hE; linarith only [hE, k3]

attribute [local irreducible] tmExp pabs padd pshift psmul wH stL

/-- **Stirling's correction.** -/
theorem hF_near {U : Binary64} {z : ℝ} (hz : 8 ≤ z) (hU : Ab 3 U (1 / z) (1 / z)) :
    Fin64 (hF U) ∧ |val (hF U) * Real.exp (lnG z) - 1| ≤ 1 / 2 ^ 35 := by
  have a0 : 0 < z := by linarith only [hz]
  have u0 : 0 ≤ 1 / z := by positivity
  have u1 : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hz
  have hu : |1 / z| ≤ ((1 / 8 : ℚ) : ℝ) := by rw [abs_of_nonneg u0]; push_cast; exact u1
  obtain ⟨o1, o2, o3, o4, c2, c1⟩ := chk
  have P := est_words (l := 3) (W := 1 / 8) o1 o2 o3 (hU.mono (m := 3) le_rfl (by push_cast; exact u1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num)
  rw [show estC 3 0 3 = 31 by decide] at P
  change Ab 31 (hF U) _ _ at P
  refine ⟨P.1, ?_⟩
  have hu' : |1 / z - 1 / 16| ≤ ((1 / 16 : ℚ) : ℝ) := by push_cast; rw [abs_le]; constructor <;> linarith only [u0, u1]
  have o4' := (Rat.cast_le (K := ℝ)).2 o4
  have h1 := tm_exp (f := pv (pshift stL (1 / 16))) (A := ⟨pshift stL (1 / 16), 0⟩) (r := 1 / 16) (fun x _ => by simp) 14 60 8 (by norm_num) c2 (1 / z - 1 / 16) hu'
  have h2 := abs_pv_le hu' (padd (tmExp (1 / 16) 14 60 8 ⟨pshift stL (1 / 16), 0⟩).p (psmul (-1) (pshift (wH.map dq) (1 / 16))))
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have sh : ((1 / 16 : ℚ) : ℝ) + (1 / z - 1 / 16) = 1 / z := by push_cast; ring
  rw [pv_padd, pv_psmul, pv_pshift, sh] at h2
  beta_reduce at h1
  rw [pv_pshift, sh] at h1
  set T := pv (tmExp (1 / 16) 14 60 8 ⟨pshift stL (1 / 16), 0⟩).p (1 / z - 1 / 16)
  push_cast at h2 c1' o4'
  obtain ⟨hE, hl, k3⟩ := stir_near hz
  set S := pv stL (1 / z)
  -- the polynomial and `e^S`
  have e1 : |val (hF U) - Real.exp S| ≤ 1 / 2 ^ 37 + 1 / 2 ^ 45 := by
    have t := abs_sub_le (val (hF U)) (pv (wH.map dq) (1 / z)) (Real.exp S)
    have t2 := abs_sub_le (Real.exp S) T (pv (wH.map dq) (1 / z))
    rw [abs_sub_comm (pv (wH.map dq) (1 / z)) (Real.exp S)] at t
    rw [show T + -1 * pv (wH.map dq) (1 / z) =
      T - pv (wH.map dq) (1 / z) by ring] at h2
    have p := P.2.2.trans (mul_le_mul_of_nonneg_left o4' (by positivity))
    norm_num at p t t2 h1 h2 c1' ⊢; linarith only [p, t, t2, h1, h2, c1']
  have x0 := Real.exp_pos S
  have x1 : Real.exp (-S) ≤ 11 / 10 := by
    have := Real.abs_exp_sub_one_le (x := -S) (by rw [abs_neg]; linarith only [k3])
    rw [abs_neg] at this
    have := (abs_le.1 this).2; linarith only [this, k3]
  have q := Real.abs_exp_sub_one_le (x := stirEK 5 z) (hE.trans (by norm_num))
  have e2 : val (hF U) * Real.exp (lnG z) = (1 + (val (hF U) - Real.exp S) * Real.exp (-S)) * Real.exp (stirEK 5 z) := by
    rw [hl, Real.exp_add, ← mul_assoc]; congr 1
    have : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination this
  have m := mul_le_mul e1 x1 (Real.exp_pos _).le (by norm_num)
  rw [← abs_of_pos (Real.exp_pos (-S)), ← abs_mul] at m
  rw [e2]
  set α := (val (hF U) - Real.exp S) * Real.exp (-S)
  set β := Real.exp (stirEK 5 z) - 1 with hβ
  have a := abs_add_three α β (α * β)
  rw [show α + β + α * β = (1 + α) * Real.exp (stirEK 5 z) - 1 by rw [hβ]; ring, abs_mul α β] at a
  -- `|e^s - 1| ≤ |s| + s²`
  have q2 : |β| ≤ 1 / 2 ^ 36 + 1 / 2 ^ 60 := by
    have r := Real.abs_exp_sub_one_sub_id_le (x := stirEK 5 z) (hE.trans (by norm_num))
    have t := abs_add_le (Real.exp (stirEK 5 z) - 1 - stirEK 5 z) (stirEK 5 z)
    rw [sub_add_cancel] at t
    have s := pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [sq_abs] at s
    norm_num at s hE ⊢; linarith only [r, t, s, hE]
  have ab := mul_le_mul m q2 (abs_nonneg _) (by norm_num)
  norm_num at a ab m q2 ⊢; linarith only [a, ab, m, q2]

end Mathri.Special.BetaincReg.F32
