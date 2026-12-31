/-
The rows of the table are those of `RatData.lean`, `RatDataU.lean` and `RatDataT.lean`, and fit for `rat_near` (`RatErr.lean`): 22 checks by the kernel.
-/
module

public import Mathri.Special.GammaIncInv.F32.RatErr
public import Mathri.Special.GammaIncInv.RatDataT
public import Mathri.Special.GammaIncInv.RatDataU
public import Mathri.Special.GammaIncInv.RatData

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

theorem row0 : rowOK RatData.F0 0#32 = true := by decide +kernel
theorem row1 : rowOK RatData.F1 64#32 = true := by decide +kernel
theorem row2 : rowOK RatData.F2 128#32 = true := by decide +kernel
theorem row3 : rowOK RatData.F3 192#32 = true := by decide +kernel
theorem row4 : rowOK RatData.F4 256#32 = true := by decide +kernel
theorem row5 : rowOK RatData.F5 320#32 = true := by decide +kernel
theorem row6 : rowOK RatDataU.F6 384#32 = true := by decide +kernel
theorem row7 : rowOK RatDataU.F7 448#32 = true := by decide +kernel
theorem row8 : rowOK RatDataU.F8 512#32 = true := by decide +kernel
theorem row9 : rowOK RatDataT.F9 576#32 = true := by decide +kernel
theorem row10 : rowOK RatDataT.F10 640#32 = true := by decide +kernel

theorem rb0 : rowB RatData.F0 = true := by decide +kernel
theorem rb1 : rowB RatData.F1 = true := by decide +kernel
theorem rb2 : rowB RatData.F2 = true := by decide +kernel
theorem rb3 : rowB RatData.F3 = true := by decide +kernel
theorem rb4 : rowB RatData.F4 = true := by decide +kernel
theorem rb5 : rowB RatData.F5 = true := by decide +kernel
theorem rb6 : rowB RatDataU.F6 = true := by decide +kernel
theorem rb7 : rowB RatDataU.F7 = true := by decide +kernel
theorem rb8 : rowB RatDataU.F8 = true := by decide +kernel
theorem rb9 : rowB RatDataT.F9 = true := by decide +kernel
theorem rb10 : rowB RatDataT.F10 = true := by decide +kernel

end Mathri.Special.GammaIncInv.F32
