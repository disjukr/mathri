/-
The cells 6 to 8 of `L(a) = log(Γ(1 + a))/a`, checked by the kernel (`Mathri.Special.GammaInc.F32.LCell`).
Kernel certificates: the exception to the 10 s of compile time applies.
-/
module

public import Mathri.Special.GammaInc.F32.LCell

@[expose] public section

namespace Mathri.Special.GammaInc.F32

theorem lc6 : lOK (3 / 16) (1 / 16) = true := by decide +kernel
theorem lc7 : lOK (5 / 16) (1 / 16) = true := by decide +kernel
theorem lc8 : lOK (7 / 16) (1 / 16) = true := by decide +kernel

end Mathri.Special.GammaInc.F32
