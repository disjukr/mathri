/-
The head of the row's sum near `x = n` is at most `2^10` (`head_le`).
-/
module

public import Mathri.Special.BesselN.F64.TurnAir
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)
open Mathri.Special.RiemannZeta (wz wordsOK)

private def headX : IV := ⟨-(27 * 2 ^ 121 + 2 ^ 91), 27 * 2 ^ 121 + 2 ^ 91, 0⟩

private def headOK (i : ℕ) : Bool :=
  match airRow i with
  | a0 :: _ :: a2 :: _ => decodes a0 (mkRat (wz 128 a0) (2 ^ 128)) && decodes a2 (mkRat (wz 128 a2) (2 ^ 128)) &&
    match mulI 128 headX (wI 128 a2) with
    | some q => match addI 128 (wI 128 a0) q with
      | some s => Nat.ble (mg s.lo s.hi + s.e) (2 ^ 138)
      | none => false
    | none => false
  | _ => false

private theorem heads : ∀ i < 63, headOK i = true := by decide +kernel

theorem head_le (b : Bool) {i : ℕ} (hi : i < 63) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 27 / 128 + 1 / 2 ^ 38) : |val (arV b ((airRow i).map dw) w).1| ≤ 2 ^ 10 := by
  have H := heads i hi
  rw [headOK] at H
  split at H
  · rename_i a0 a1 a2 l e
    rw [Bool.and_eq_true, Bool.and_eq_true] at H
    obtain ⟨⟨d0, d2⟩, H⟩ := H
    have p : (0 : ℝ) < 2 ^ 128 := by positivity
    have gx : headX.Good 128 w (val w) := by
      obtain ⟨h0, h1⟩ := abs_le.1 hw
      have h0 := mul_le_mul_of_nonneg_right h0 p.le
      have h1 := mul_le_mul_of_nonneg_right h1 p.le
      refine ⟨fw, ?_, ?_, by simp [headX]⟩
      · refine le_trans ?_ h0; rw [headX]; push_cast; norm_num
      · refine h1.trans ?_; rw [headX]; push_cast; norm_num
    split at H
    · rename_i q hq
      split at H
      · rename_i s hs
        have gs := addI_ok (by norm_num) hs (wI_good d0) (mulI_ok (by norm_num) hq gx (wI_good d2))
        have m := mg_bd gs.lo gs.hi
        have h : ((mg s.lo s.hi : ℕ) : ℝ) + s.e ≤ 2 ^ 138 := by exact_mod_cast Nat.le_of_ble_eq_true H
        rw [abs_mul, abs_of_pos p] at m
        have t := mul_le_mul_of_nonneg_right (abs_add_le (val (dw a0 + w * dw a2) - (val (dw a0) + val w * val (dw a2))) (val (dw a0) + val w * val (dw a2))) p.le
        rw [sub_add_cancel, add_mul] at t
        have e' : (arV b ((airRow i).map dw) w).1 = dw a0 + w * dw a2 := by rw [e]; rfl
        rw [e']
        refine le_of_mul_le_mul_right ?_ p
        have g := gs.e
        change |val (dw a0 + w * dw a2) - (val (dw a0) + val w * val (dw a2))| * 2 ^ 128 ≤ s.e at g
        change |val (dw a0) + val w * val (dw a2)| * 2 ^ 128 ≤ _ at m
        linarith only [t, g, m, h]
      · exact Bool.noConfusion H
    · exact Bool.noConfusion H
  · exact Bool.noConfusion H

end Mathri.Special.BesselN.F64
