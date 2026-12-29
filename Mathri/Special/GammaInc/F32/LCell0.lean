/-
The cells 0 to 2 of `L(a) = log(Γ(1 + a))/a`, checked by the kernel (`Mathri.Special.GammaInc.F32.LCell`).
Kernel certificates: the exception to the 10 s of compile time applies.
-/
module

public import Mathri.Special.GammaInc.F32.LCell

@[expose] public section

namespace Mathri.Special.GammaInc.F32

theorem lc0 : lErr0 (1 / 256) ≤ 1 / 2 ^ 36 := by decide +kernel
theorem lc1 : lOK (3 / 512) (1 / 512) = true := by decide +kernel
theorem lc2 : lOK (3 / 256) (1 / 256) = true := by decide +kernel

end Mathri.Special.GammaInc.F32
