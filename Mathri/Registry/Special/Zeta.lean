/-
The registration of `zetaf` and `zeta`, the Hurwitz zeta function (`Mathri.Registry.Base`), with FMA and without,
within one ulp.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Zeta.Promise
public import Mathri.Special.Zeta.F32.P0.Gen
public import Mathri.Special.Zeta.F32.P0.NoFma.Gen
public import Mathri.Special.Zeta.Promise64
public import Mathri.Special.Zeta.F64.P0.Gen
public import Mathri.Special.Zeta.F64.P0.NoFma.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_zetaf_*`. -/
def zetaf : Fam where
  F := Zeta.zetaf
  ladder := [prog Zeta.ofZetaf Zeta.F32.P0.Gen.certified]
  ladderNoFma := [prog Zeta.ofZetaf Zeta.F32.P0.NoFma.Gen.certified]

/-- `mathri_zeta_*`. -/
def zeta : Fam where
  F := Zeta.zeta
  ladder := [prog Zeta.ofZeta Zeta.F64.P0.Gen.certified]
  ladderNoFma := [prog Zeta.ofZeta Zeta.F64.P0.NoFma.Gen.certified]

/-- `zetaf` and `zeta`. -/
def zetaEntries : Entries where
  fams := [zetaf, zeta]

end Mathri.Registry
