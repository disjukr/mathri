/-
The quadrant `quadP` as the part that `Mathri.Special.Ellint3.F64.Shell` asks for.
-/
module

public import Mathri.Special.Ellint3.F64.Shell
public import Mathri.Special.Ellint3.F64.Quad
import Mathri.Special.Ellint3.F64.QuadOk

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Log2 (L64Words L64Inst)

theorem quad_qfn {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : QFn (quadP b W) where
  ok fk fn k0 k1 n0 n1 h hs hc hz hw := quadP_ok b hI fk fn k0 k1 n0 n1 h hs hc hz hw
  fin fk fn k0 k1 n0 n1 h hs hc hz := quadP_fin b hI fk fn k0 k1 n0 n1 h hs hc hz
  big fk fn k0 k1 n0 n1 h hs hc hz := quadP_big b hI fk fn k0 k1 n0 n1 h hs hc hz

end Mathri.Special.Ellint3.F64
