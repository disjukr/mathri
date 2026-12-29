/-
The steps of the table `gamP` (`Mathri.Special.BesselJV.gamOK`), in the kernel.
-/
module

public import Mathri.Special.BesselJV.SmallChk
public import Mathri.Special.BesselJV.BaseData

@[expose] public section

namespace Mathri.Special.BesselJV

theorem gamP_ok : gamOK 1 (2 ^ 24) 0 gamP = true := by decide +kernel

end Mathri.Special.BesselJV
