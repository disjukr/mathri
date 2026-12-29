/-
The checks of `Mathri.Special.BetaincReg.UniCheck` by the kernel, on the boxes `w ∈ (-1/3, 0]` (a little more for `y`), `m ∈ [0, 1)` or `(-1, 0]`,
`c ∈ [0, 1/7)` or `(1/8, 1/4]`.
-/
module

public import Mathri.Special.BetaincReg.UniCheck

@[expose] public section

namespace Mathri.Special.BetaincReg

def iw : Iv := ⟨0, -1, 1, 3⟩
/-- `(-43/128, 0]`. -/
def iy : Iv := ⟨0, -43, 1, 128⟩
def ip : Iv := ⟨0, 1, 1, 1⟩
def im : Iv := ⟨0, -1, 1, 1⟩
def ic1 : Iv := ⟨0, 1, 1, 7⟩
def ic2 : Iv := ⟨1, 1, 4, 8⟩
def iz : Iv := ⟨0, 0, 1, 0⟩

theorem ky1 : yBox 6400 ⟨600, 80, 80, iy, ip, iz⟩ = true := by decide +kernel
theorem ky2 : yBox 6400 ⟨600, 80, 80, iy, im, iz⟩ = true := by decide +kernel
theorem ks1 : sBox 16000 ⟨500, 40, 40, iw, ip, ic1⟩ = true := by decide +kernel
theorem ks2 : sBox 16000 ⟨500, 40, 40, iw, im, ic1⟩ = true := by decide +kernel
theorem ks3 : sBox 16000 ⟨500, 40, 40, iw, ip, ic2⟩ = true := by decide +kernel
theorem ks4 : sBox 16000 ⟨500, 40, 40, iw, im, ic2⟩ = true := by decide +kernel
theorem ke : eBox 7200 ⟨900, 72, 100, ⟨1, 0, 4, 1⟩, ⟨-1, 1, 1, 1⟩, ⟨-1, 0, 3, 0⟩⟩ = true := by decide +kernel

end Mathri.Special.BetaincReg
