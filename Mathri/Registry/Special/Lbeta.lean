/-
The certified programs of `lbeta` and `lbetaf` (docs/lbeta.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Lbeta.Promise
public import Mathri.Special.Lbeta.F32.P0.Gen
public import Mathri.Special.Lbeta.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_lbetaf_*`. -/
def lbetaf : Fam where
  F := Lbeta.lbetaf
  ladder := [prog Lbeta.ofLbetaf Lbeta.F32.P0.Gen.p0]
  ladderNoFma := [prog Lbeta.ofLbetaf Lbeta.F32.P0.Gen.p0NoFma]

/-- `mathri_lbeta_*`. -/
def lbeta : Fam where
  F := Lbeta.lbeta
  ladder := [prog Lbeta.ofLbeta Lbeta.F64.P0.Gen.p0]
  ladderNoFma := [prog Lbeta.ofLbeta Lbeta.F64.P0.Gen.p0NoFma]

def lbetaEntries : Entries where
  fams := [lbetaf, lbeta]

end Mathri.Registry
