/-
The coefficients of the arguments of the polynomials for `a ≥ 1` (`Mathri.Special.GammaInc.MobArg`), with their errors.
-/
module

public import Mathri.Special.GammaInc.MobArg
public import Mathri.IR.SL
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem cst {w : ℕ} {r : ℚ} (h : decodes w r = true) : Fin64 (SL.word w) ∧ val (SL.word w) = r := of_decodes h
private theorem pw {q : Binary64} {k : ℤ} (h : val q = 2 ^ k ∨ val q = -2 ^ k) (hk : -4 ≤ k) : (0 : ℝ) = 1 ∨ (0 : ℝ) = 0 ∧ (val q = 0 ∨ ∃ k : ℤ, -4 ≤ k ∧ (val q = 2 ^ k ∨ val q = -2 ^ k)) :=
  .inr ⟨rfl, .inr ⟨k, hk, h⟩⟩

theorem cf18 : Cf (SL.word 4610785298501913805) (9 / 5) (1 / 4) 1 := by
  obtain ⟨f, v⟩ := cst (w := 4610785298501913805) (r := 8106479329266893 / 4503599627370496) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inl rfl⟩

theorem cfm02 : Cf (SL.word 13819745816549104026) (-1 / 5) (1 / 2) 1 := by
  obtain ⟨f, v⟩ := cst (w := 13819745816549104026) (r := -3602879701896397 / 18014398509481984) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inl rfl⟩

theorem cfm05 : Cf (SL.word 13826050856027422720) (-1 / 2) (0) 0 := by
  obtain ⟨f, v⟩ := cst (w := 13826050856027422720) (r := -1 / 2) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], pw (k := -1) (.inr (by rw [v]; push_cast; norm_num)) (by norm_num)⟩

theorem cf05 : Cf (SL.word 4602678819172646912) (1 / 2) (0) 0 := by
  obtain ⟨f, v⟩ := cst (w := 4602678819172646912) (r := 1 / 2) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], pw (k := -1) (.inl (by rw [v]; push_cast; norm_num)) (by norm_num)⟩

theorem cfm025 : Cf (SL.word 13821547256400052224) (-1 / 4) (0) 0 := by
  obtain ⟨f, v⟩ := cst (w := 13821547256400052224) (r := -1 / 4) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], pw (k := -2) (.inr (by rw [v]; push_cast; norm_num)) (by norm_num)⟩

theorem cf025 : Cf (SL.word 4598175219545276416) (1 / 4) (0) 0 := by
  obtain ⟨f, v⟩ := cst (w := 4598175219545276416) (r := 1 / 4) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], pw (k := -2) (.inl (by rw [v]; push_cast; norm_num)) (by norm_num)⟩

theorem cf25 : Cf (SL.word 4612811918334230528) (5 / 2) (0) 1 := by
  obtain ⟨f, v⟩ := cst (w := 4612811918334230528) (r := 5 / 2) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inl rfl⟩

theorem cf2 : Cf (SL.word 4611686018427387904) (2) (0) 0 := by
  obtain ⟨f, v⟩ := cst (w := 4611686018427387904) (r := 2) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], pw (k := 1) (.inl (by rw [v]; push_cast; norm_num)) (by norm_num)⟩

theorem cf0 : Cf (SL.word 0) (0) (0) 0 := by
  obtain ⟨f, v⟩ := cst (w := 0) (r := 0) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inr ⟨rfl, .inl (by rw [v]; push_cast; norm_num)⟩⟩

theorem cf19 : Cf (SL.word 4611235658464650854) (19 / 10) (9 / 20) 1 := by
  obtain ⟨f, v⟩ := cst (w := 4611235658464650854) (r := 4278419646001971 / 2251799813685248) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inl rfl⟩

theorem cfm01 : Cf (SL.word 13815242216921733530) (-1 / 10) (1 / 2) 1 := by
  obtain ⟨f, v⟩ := cst (w := 13815242216921733530) (r := -3602879701896397 / 36028797018963968) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inl rfl⟩

theorem cf175 : Cf (SL.word 4610560118520545280) (7 / 4) (0) 1 := by
  obtain ⟨f, v⟩ := cst (w := 4610560118520545280) (r := 7 / 4) (by decide +kernel)
  exact ⟨f, by norm_num [abs_le], by norm_num, by norm_num, by rw [v]; push_cast; norm_num [abs_le], .inl rfl⟩

end Mathri.Special.GammaInc

