/-
The cells 3 to 5 of `L(a) = log(Γ(1 + a))/a`, checked by the kernel (`Mathri.Special.GammaInc.F32.LCell`).
Kernel certificates: the exception to the 10 s of compile time applies.
-/
module

public import Mathri.Special.GammaInc.F32.LCell

@[expose] public section

namespace Mathri.Special.GammaInc.F32

theorem lc3 : lOK (3 / 128) (1 / 128) = true := by decide +kernel
theorem lc4 : lOK (3 / 64) (1 / 64) = true := by decide +kernel
theorem lc5 : lOK (3 / 32) (1 / 32) = true := by decide +kernel

end Mathri.Special.GammaInc.F32
