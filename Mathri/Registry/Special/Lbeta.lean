/-
The certified programs of `lbeta` and `lbetaf` (docs/lbeta.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Lbeta.Promise
public import Mathri.Special.Lbeta.F32.P0K.Gen
public import Mathri.Special.Lbeta.F64.P0K.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_lbetaf_*k`. -/
def lbetaf : Fam where
  F := Lbeta.lbetaf
  ladder := [prog Lbeta.ofLbetaf Lbeta.F32.P0K.Gen.p0]
  ladderNoFma := [prog Lbeta.ofLbetaf Lbeta.F32.P0K.Gen.p0NoFma]
  unit := .cond

/-- `mathri_lbeta_*k`. -/
def lbeta : Fam where
  F := Lbeta.lbeta
  ladder := [prog Lbeta.ofLbeta Lbeta.F64.P0K.Gen.p0]
  ladderNoFma := [prog Lbeta.ofLbeta Lbeta.F64.P0K.Gen.p0NoFma]
  unit := .cond

def lbetaEntries : Entries where
  fams := [lbetaf, lbeta]

end Mathri.Registry
