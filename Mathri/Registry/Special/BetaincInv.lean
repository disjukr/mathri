/-
The `betainc_reg_invf` and `betaincc_reg_invf` families (docs/betainc_reg_inv.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BetaincInv.Promise
public import Mathri.Special.BetaincInv.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_betainc_reg_invf_*`. -/
def betaincRegInvf : Fam where
  F := BetaincInv.betainc_reg_invf
  ladder := [prog BetaincInv.of32 BetaincInv.F32.P0.Gen.p0]
  ladderNoFma := [prog BetaincInv.of32 BetaincInv.F32.P0.Gen.p0NoFma]

/-- `mathri_betaincc_reg_invf_*`. -/
def betainccRegInvf : Fam where
  F := BetaincInv.betaincc_reg_invf
  ladder := [prog BetaincInv.ofc32 BetaincInv.F32.P0.Gen.c]
  ladderNoFma := [prog BetaincInv.ofc32 BetaincInv.F32.P0.Gen.cNoFma]

def betaincInvEntries : Entries where
  fams := [betaincRegInvf, betainccRegInvf]

end Mathri.Registry
