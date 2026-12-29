/-
A binary64 value within `3/2·2^-26` relatively of a real of size at most 2, rounded once to binary32, is within an ulp of it
(`rnd_far`): `Mathri.F64.rnd_close26` for a coarser value.
-/
module

public import Mathri.Pow.Spec
public import Mathri.F64.Cvt
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

private theorem rnd_eq (x : Model FloatFormat.binary64) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary64 FloatFormat.binary32 x = Model.roundDyadic FloatFormat.binary32 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem far_half {z v : ℝ} (h : |z - v| ≤ 3 / 2 / 2 ^ 26 * |v| + 1 / 2 ^ 152) : |z - v| ≤ F32.ulp v / 2 := by
  have h1 := F32.ulp_ge v
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  have h3 : (1 : ℝ) / 2 ^ 152 ≤ 1 / 8 * (1 / 2 ^ 149) := by norm_num
  linarith only [h, h1, h2, h3]

theorem rnd_far {y : Binary64} {v : ℝ} (fy : Fin64 y) (hv : |v| ≤ 2) (h : |val y - v| ≤ 3 / 2 / 2 ^ 26 * |v| + 1 / 2 ^ 152) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - v| ≤ F32.ulp v := by
  obtain ⟨d, hd, hc⟩ := rnd_eq (ExecFloat.Binary.toModel y) fy
  have e0 : val y = d.toReal := hd.symm
  have hy : |val y| ≤ 4 := by
    have a := abs_sub_abs_le_abs_sub (val y) v
    have t : (1 : ℝ) / 2 ^ 152 ≤ 1 / 2 := by norm_num
    norm_num at a h t ⊢; linarith only [a, h, hv, t]
  have hb : |Model.roundAt F32.fmt d.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [← e0]
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    rcases le_total 0 (val y) with h0 | h0
    · exact round32_le_max h0 (by linarith only [y2])
    · have := round32_le_max (v := -val y) (by linarith only [h0]) (by linarith only [y1])
      rwa [Model.roundAt_neg_nearest, abs_neg] at this
  obtain ⟨h1, h2⟩ := (Model.roundDyadic_spec F32.fmt d).1 hb
  have e : F32.val (rndF y) = Model.roundAt F32.fmt (val y) := by
    unfold rndF F32.val
    refine (ExecFloat.Binary.toReal_ofModel _).trans ?_
    rw [hc, e0]; exact h2
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans (by rw [hc]; exact h1), ?_⟩
  rw [e]
  exact F32.faithful (far_half h)

end Mathri.F64
