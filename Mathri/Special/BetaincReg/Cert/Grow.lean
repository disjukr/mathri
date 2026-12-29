/-
The kernel's checks of `Mathri.Special.BetaincReg.Grow` on the boxes of `Mathri.Special.BetaincReg.Boxes`.
-/
module

public import Mathri.Special.BetaincReg.Grow

@[expose] public section

namespace Mathri.Special.BetaincReg

theorem gwB1 : (bu bB 1 2 1).grow 480 56 15 = true := by decide +kernel
theorem gwB2 : (bu bB 2 4 1).grow 480 56 15 = true := by decide +kernel
theorem gwB3 : (bu bB 4 8 1).grow 480 56 15 = true := by decide +kernel
theorem gwB4 : (ub bB' 8 1 2).grow 480 56 56 = true := by decide +kernel
theorem gwB5 : (ub bB' 8 2 4).grow 480 56 56 = true := by decide +kernel
theorem gwB6 : (ub bB' 8 4 8).grow 480 56 56 = true := by decide +kernel
theorem gwC1 : (bb bC 1 4 0 1).grow 480 56 56 = true := by decide +kernel
theorem gwC2 : (ub bC 4 0 1).grow 480 56 56 = true := by decide +kernel
theorem gwD1 : (bb bD 0 2 0 2).grow 480 42 42 = true := by decide +kernel
theorem gwD2 : (bb bD 2 4 0 1).grow 480 42 42 = true := by decide +kernel
theorem gwA : (uu bA 8 8).grow 480 56 15 = true := by decide +kernel
theorem gwS : eS.grow 480 56 15 = true := by decide +kernel

theorem bwB1 : (bu bB 1 2 1).beta 200 16 16 = true := by decide +kernel
theorem bwB2 : (bu bB 2 4 1).beta 200 16 16 = true := by decide +kernel
theorem bwB3 : (bu bB 4 8 1).beta 200 16 16 = true := by decide +kernel
theorem bwB4 : (ub bB' 8 1 2).beta 200 16 16 = true := by decide +kernel
theorem bwB5 : (ub bB' 8 2 4).beta 200 16 16 = true := by decide +kernel
theorem bwB6 : (ub bB' 8 4 8).beta 200 16 16 = true := by decide +kernel
theorem bwC1 : (bb bC 1 4 0 1).beta 200 16 16 = true := by decide +kernel
theorem bwC2 : (ub bC 4 0 1).beta 200 16 16 = true := by decide +kernel
theorem bwD1 : (bb bD 0 2 0 2).beta 200 16 16 = true := by decide +kernel
theorem bwD2 : (bb bD 2 4 0 1).beta 200 16 16 = true := by decide +kernel
theorem bwA : (uu bA 8 8).beta 200 16 16 = true := by decide +kernel
theorem bwS : eS.beta 200 16 16 = true := by decide +kernel

end Mathri.Special.BetaincReg
