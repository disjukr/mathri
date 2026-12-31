/-
The start as a binary32 (`zF_ok`): whatever it was, `zF` is a point of 24 bits (`Zp`) once it is not above 1/2.
-/
module

public import Mathri.Special.BetaincInv.F32.Pt
public import Mathri.Special.BetaincInv.F32.HotF
import Mathri.F32.EFT
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- What is between two finite numbers is one. -/
theorem fin_of_btw {x l u : Binary64} (hl : Fin64 l) (hu : Fin64 u) (h1 : l < x) (h2 : ¬ u < x) : Fin64 x := by
  have f1 : Model.isFinite (ExecFloat.Binary.toModel l) = true := hl
  have f2 : Model.isFinite (ExecFloat.Binary.toModel u) = true := hu
  have n1 := Model.isNaN_eq_false_of_isFinite_eq_true _ f1
  have i1 := Model.isInfinite_eq_false_of_isFinite_eq_true _ f1
  have n2 := Model.isNaN_eq_false_of_isFinite_eq_true _ f2
  have i2 := Model.isInfinite_eq_false_of_isFinite_eq_true _ f2
  rw [ExecFloat.Binary.lt_iff_compare_eq_lt] at h1 h2
  change Model.isFinite (ExecFloat.Binary.toModel x) = true
  generalize ExecFloat.Binary.toModel x = m at *
  generalize ExecFloat.Binary.toModel l = p at *
  generalize ExecFloat.Binary.toModel u = q at *
  by_contra c
  by_cases k : Model.isNaN m = true
  · simp [Model.compare, k] at h1
  · rw [Bool.not_eq_true] at k
    rw [Model.compare_eq_some_compareNonNaN _ _ n1 k] at h1
    rw [Model.compare_eq_some_compareNonNaN _ _ n2 k] at h2
    have i : m.isInfinite = true := by
      by_contra i
      exact c (Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ k (by simpa using i))
    simp [Model.compareNonNaN, i1, i] at h1
    simp [Model.compareNonNaN, i2, i, h1] at h2

/-- A binary32 that is a finite number as a binary64 is one. -/
theorem fin_of_ext {y : Binary32} (h : Fin64 (extF y)) : F32.Fin32 y :=
  Model.isFinite_of_isFinite_cast (dst := FloatFormat.binary64) (mode := .nearest) (by decide)
    ((congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).symm.trans h)

theorem w149_val : Fin64 (c64 w149) ∧ val (c64 w149) = 1 / 2 ^ 149 := by
  obtain ⟨f, v⟩ := of_decodes (w := w149) (q := 1 / 2 ^ 149) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
theorem wHalf_val : Fin64 (c64 wHalf) ∧ val (c64 wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The start.** -/
theorem zF_ok {X Y : Binary64} (h : ¬ c64 wHalf < zF X Y) : Zp (zF X Y) (val (zF X Y)) := by
  obtain ⟨fl, vl⟩ := w149_val
  obtain ⟨fh, vh⟩ := wHalf_val
  unfold zF at h ⊢
  simp only at h ⊢
  generalize rndF (if c64 wHalf < X then Y else X) = y at *
  by_cases c : c64 w149 < extF y
  · rw [ite_eq_left c] at h ⊢
    have f := fin_of_btw fl fh c h
    have f' := fin_of_ext f
    rw [lt_iff fl f, vl] at c
    rw [lt_iff fh f, vh, not_lt] at h
    refine ⟨f, rfl, ?_, c.le, h⟩
    rw [(ext_spec f').2]
    obtain ⟨m, e, h1, h2, h3⟩ := F32.onGrid_val f'
    exact ⟨m, e, h1, h2.le.trans (by norm_num), by omega⟩
  · rw [ite_eq_right c] at h ⊢
    refine ⟨fl, rfl, ⟨1, -149, by rw [vl]; norm_num, by norm_num, by norm_num⟩, vl.ge, by rw [vl]; norm_num⟩

end Mathri.Special.BetaincInv.F32
