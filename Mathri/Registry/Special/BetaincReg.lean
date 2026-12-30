/-
The `betainc_reg` families (docs/betainc_reg.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BetaincReg.Promise
public import Mathri.Special.BetaincReg.F32.P0.Gen
public import Mathri.Special.BetaincReg.Promise64
public import Mathri.Special.BetaincReg.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_betainc_regf_*`. -/
def betaincRegf : Fam where
  F := BetaincReg.betainc_regf
  ladder := [prog BetaincReg.of32 BetaincReg.F32.P0.Gen.p0]
  ladderNoFma := [prog BetaincReg.of32 BetaincReg.F32.P0.Gen.p0NoFma]

/-- `mathri_betainc_reg_*`. -/
def betaincReg : Fam where
  F := BetaincReg.betainc_reg
  ladder := [prog BetaincReg.of64 BetaincReg.F64.P3.Gen.p3]
  ladderNoFma := [prog BetaincReg.of64 BetaincReg.F64.P3.Gen.p3NoFma]
  minP := 3

def betaincRegEntries : Entries where
  fams := [betaincRegf, betaincReg]

end Mathri.Registry
