/-
The cells 9 to 12 of `L(a) = log(Γ(1 + a))/a`, checked by the kernel (`Mathri.Special.GammaInc.F32.LCell`).
Kernel certificates: the exception to the 10 s of compile time applies.
-/
module

public import Mathri.Special.GammaInc.F32.LCell

@[expose] public section

namespace Mathri.Special.GammaInc.F32

theorem lc9 : lOK (9 / 16) (1 / 16) = true := by decide +kernel
theorem lc10 : lOK (11 / 16) (1 / 16) = true := by decide +kernel
theorem lc11 : lOK (13 / 16) (1 / 16) = true := by decide +kernel
theorem lc12 : lOK (15 / 16) (1 / 16) = true := by decide +kernel

end Mathri.Special.GammaInc.F32
