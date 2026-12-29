/-
The words of a double in the binary64 `shi` and `chi`: ranges by one comparison (`subW`), the magnitude and the sign.
-/
module

public import Mathri.Special.Expint.F64.Fn
public import Mathri.Special.Shi.F64.Body
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.F64 Mathri.Special.Expint.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

theorem bwn (x : Binary64) : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x

theorem ofW_bw (x : Binary64) : ofW (bw x) = x := by
  unfold ofW; rw [bwn, ExecFloat.Binary.ofNatBits_toNatBits]

theorem absU (x : Binary64) : (bw x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x

theorem absB (x : Binary64) : bw x &&& 0x7fffffffffffffff#64 = bw (ExecFloat.Binary.abs x) :=
  BitVec.eq_of_toNat_eq (by rw [absU, bwn, toNatBits_abs64])

theorem sgnU (x : Binary64) : bw x &&& wSgn = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else wSgn :=
  sp64_sign_mask _ (toNatBits_lt64 x)

theorem ofW_xor0 (r : Binary64) : ofW (bw r ^^^ 0#64) = r := by rw [BitVec.xor_zero, ofW_bw]

theorem ofW_xorS (r : Binary64) : ofW (bw r ^^^ wSgn) = -r := sp64_xor_neg r

theorem waQ : wordAbs 0x3fd0000000000000 = 1 / 4 := by unfold wordAbs; norm_num
theorem wa8 : wordAbs 0x4020000000000000 = 8 := by unfold wordAbs; norm_num
theorem wa22 : wordAbs 0x4036000000000000 = 22 := by unfold wordAbs; norm_num
theorem wa718 : wordAbs 0x4086700000000000 = 718 := by unfold wordAbs; norm_num
theorem waMin : wordAbs 0x0010000000000000 = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num

end Mathri.Special.Shi.F64
