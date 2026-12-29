/-
The data of the binary32 `j0`, `j1`, `y0` and `y1` are good (`GoodJ`, `GoodY`): the certificates together.
-/
module

public import Mathri.Special.BesselJ.F32.Spec
public import Mathri.Special.BesselJ.F32.Data
import Mathri.Special.BesselJ.F32.Cert.FarJ0
import Mathri.Special.BesselJ.F32.Cert.RowJ0
import Mathri.Special.BesselJ.F32.Cert.FarJ1
import Mathri.Special.BesselJ.F32.Cert.RowJ1
import Mathri.Special.BesselJ.F32.Cert.FarY0
import Mathri.Special.BesselJ.F32.Cert.RowY0
import Mathri.Special.BesselJ.F32.Cert.FarY1
import Mathri.Special.BesselJ.F32.Cert.RowY1

@[expose] public section

namespace Mathri.Special.BesselJ.F32

theorem good_j0 : GoodJ 0 Data.J0 := ⟨Cert.RowJ0.len, Cert.RowJ0.zero, Cert.RowJ0.ok, Cert.FarJ0.ok⟩
theorem good_j1 : GoodJ 1 Data.J1 := ⟨Cert.RowJ1.len, Cert.RowJ1.zero, Cert.RowJ1.ok, Cert.FarJ1.ok⟩
theorem good_y0 : GoodY 0 Data.Y0 := ⟨Cert.RowY0.small, Cert.RowY0.ok, Cert.FarY0.ok⟩
theorem good_y1 : GoodY 1 Data.Y1 := ⟨Cert.RowY1.small, Cert.RowY1.ok, Cert.FarY1.ok⟩

end Mathri.Special.BesselJ.F32
