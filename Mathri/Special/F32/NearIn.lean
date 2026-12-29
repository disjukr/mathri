/-
The strict enclosure of a value `S ≥ 2^-149` from the binary32 `c` nearest to it and the side of `S`
(`cathetusf_in`, `hypot3f_in`): `[c⁻, c]`, `[c, c]` or `[c, c⁺]`.
-/
module

public import Mathri.F32.Ends
public import Mathri.F32.EndsX
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Special.NearIn

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32

set_option exponentiation.threshold 2000

/-- The word of a binary32. -/
def word32 (c : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)

/-- The binary32 below a positive one. -/
def down (c : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (word32 c - 1#32).toNat

/-- The binary32 above a positive one. -/
def up (c : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (word32 c + 1#32).toNat

variable {c : Binary32} {S : ℝ}

private theorem word32_pos (hc : Fin32 c) (c0 : 0 < val c) :
    (word32 c).toNat = ExecFloat.Binary.toNatBits c ∧ 0 < ExecFloat.Binary.toNatBits c ∧
      ExecFloat.Binary.toNatBits c < 0x7f800000 := by
  obtain ⟨h0, h1⟩ := word_pos hc c0
  refine ⟨?_, h0, h1⟩
  rw [word32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt c)]

theorem down_eq (hc : Fin32 c) (c0 : 0 < val c) :
    down c = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) := by
  obtain ⟨e, h0, h1⟩ := word32_pos hc c0
  unfold down
  rw [BitVec.toNat_sub, e, show (1#32).toNat = 1 from rfl]
  congr 1
  omega

theorem up_eq (hc : Fin32 c) (c0 : 0 < val c) :
    up c = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) := by
  obtain ⟨e, h0, h1⟩ := word32_pos hc c0
  unfold up
  rw [BitVec.toNat_add, e, show (1#32).toNat = 1 from rfl]
  congr 1
  omega

private theorem ne_of_rn (hr : Model.roundAt fmt S = val c) (h : S ≠ val c) :
    ∀ z : Binary32, Fin32 z → val z ≠ S := fun z hz e =>
  h (by rw [← hr, ← e, roundAt_of_onGrid (onGrid_val hz)])

private theorem tiny_lt (hr : Model.roundAt fmt S = val c) (hS : (2 : ℝ) ^ (-149 : ℤ) ≤ S)
    (h : S ≠ val c) : (2 : ℝ) ^ (-149 : ℤ) < S := by
  rcases eq_or_lt_of_le hS with e | e
  · have g : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using onGrid_of_int 1 (-149) (by norm_num) le_rfl
    rw [← e, roundAt_of_onGrid g, e] at hr
    exact absurd hr h
  · exact e

theorem enclX_down (hc : Fin32 c) (c0 : 0 < val c) (hr : Model.roundAt fmt S = val c)
    (hS : (2 : ℝ) ^ (-149 : ℤ) ≤ S) (hlt : S < val c) : EnclX (down c) c S := by
  obtain ⟨fP, -, lP, -⟩ := prev_spec (.inl ⟨hc, c0⟩)
  have h2 : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ≤ S := by
    by_contra h
    have := Model.roundAt_mono fmt (not_le.1 h).le
    rw [hr, roundAt_of_onGrid (onGrid_val fP)] at this
    exact absurd (lP hc) (not_lt.2 this)
  rw [down_eq hc c0]
  exact enclX_pos (encl_prev hc c0 hlt.le h2) (tiny_lt hr hS hlt.ne) (fun _ => ne_of_rn hr hlt.ne)

theorem enclX_up (hc : Fin32 c) (c0 : 0 < val c) (hr : Model.roundAt fmt S = val c)
    (hS : (2 : ℝ) ^ (-149 : ℤ) ≤ S) (hlt : val c < S) : EnclX c (up c) S := by
  obtain ⟨a1, a2⟩ := next_spec hc c0
  have h2 : ∀ z : Binary32, Fin32 z → val c < val z → S ≤ val z := by
    intro z hz hcz
    by_contra h
    have := Model.roundAt_mono fmt (not_le.1 h).le
    rw [hr, roundAt_of_onGrid (onGrid_val hz)] at this
    exact absurd hcz (not_lt.2 this)
  rw [up_eq hc c0]
  exact enclX_pos (encl_up hc a1 a2 hlt.le h2) (tiny_lt hr hS hlt.ne') (fun _ => ne_of_rn hr hlt.ne')

end Mathri.Special.NearIn
