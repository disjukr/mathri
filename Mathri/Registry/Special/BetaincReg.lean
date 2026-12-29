/-
The `betainc_regf` family (docs/betainc_reg.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BetaincReg.Promise
public import Mathri.Special.BetaincReg.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_betainc_regf_*`. -/
def betaincRegf : Fam where
  F := BetaincReg.betainc_regf
  ladder := [prog BetaincReg.of32 BetaincReg.F32.P0.Gen.p0]
  ladderNoFma := [prog BetaincReg.of32 BetaincReg.F32.P0.Gen.p0NoFma]

def betaincRegEntries : Entries where
  fams := [betaincRegf]

end Mathri.Registry
