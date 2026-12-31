/-
The words of the finite positive binary32, of the zeros, and of what is not in `[0, 1]`: for the ends of the inverses of distribution functions.
-/
module

public import Mathri.F32.Special
public import Mathri.Special.BetaincReg.Spec
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.InTiny
import Mathri.F32.Word
import Mathri.F32.Dual
import Mathri.F32.Directed
import Mathri.F32.Decode
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.F32

open Mathri FloatLib.Floats
open Mathri.Special.Beta (Pos32 Zero32 Neg32)
open Mathri.Special.GammaInc (one32)

theorem min_le {x : Binary32} (h : Pos32 x) : 1 / 2 ^ 149 ≤ F32.val x := by
  have := F32.min_le_abs_val h.1 h.2.ne'
  rw [abs_of_pos h.2] at this
  refine le_trans (le_of_eq ?_) this; norm_num

theorem pos_w {x : Binary32} (h : Pos32 x) : 0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨f, h0⟩ := h
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x f
  have h1 := F32.word_fin f
  have h2 := F32.word_nonzero f h0.ne'
  have h3 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := hs2 (by omega)
    linarith only [this, h0]
  omega

theorem word_pos {a : Binary32} (h1 : 0 < ExecFloat.Binary.toNatBits a) (h2 : ExecFloat.Binary.toNatBits a < 0x7f800000) : Pos32 a := by
  have f : F32.Fin32 a := F32.fin_of_magword (by omega)
  obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign a f
  refine ⟨f, lt_of_le_of_ne (hs1 (by omega)) fun h => ?_⟩
  have := F32.word_zero f h.symm
  omega

theorem zero_w {x : Binary32} (h : Zero32 x) : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by
  have h1 := F32.word_zero h.1 h.2
  have h2 := F32.bits32_lt x
  omega

private theorem wa_one : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

theorem one_w : ExecFloat.Binary.toNatBits one32 = 0x3f800000 := by decide

theorem lt_one_w {q : Binary32} (hq : Pos32 q) (h1 : F32.val q < 1) : ExecFloat.Binary.toNatBits q < 0x3f800000 := by
  have w := pos_w hq
  obtain ⟨-, c1, c2⟩ := F32.word_cmp32 hq.1 (c := 0x3f800000) (by norm_num)
  rw [wa_one, abs_of_pos hq.2] at c1 c2
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with k | k
  · have := c1 (by omega); linarith only [this, h1]
  · have := c2 (by omega); linarith only [this, h1]

/-- NaN, negative, infinite or above 1. -/
theorem out_w {q : Binary32} (h : ExecFloat.Binary.isNaN q = true ∨ Neg32 q ∨ q = F32.inf32 ∨ F32.Fin32 q ∧ 1 < F32.val q) :
    0x3f800000 < ExecFloat.Binary.toNatBits q ∧ ExecFloat.Binary.toNatBits q ≠ 0x80000000 := by
  rcases h with h | (rfl | ⟨f, h⟩) | rfl | ⟨f, h⟩
  · have h1 := F32.nan_ax h
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h1
    omega
  · decide
  · obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign q f
    have h1 := F32.word_nonzero f h.ne
    have h3 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits q := by
      by_contra hc
      have := hs1 (by omega)
      linarith only [this, h]
    omega
  · decide
  · obtain ⟨c0, c1, -⟩ := F32.word_cmp32 f (c := 0x3f800000) (by norm_num)
    have w := pos_w ⟨f, by linarith only [h]⟩
    rw [wa_one, abs_of_pos (by linarith only [h])] at c0 c1
    refine ⟨?_, by omega⟩
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with k | k
    · have := c1 (by omega); linarith only [this, h]
    · have := c0 (by omega); linarith only [this, h]

end Mathri.Special.F32
