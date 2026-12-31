/-
The `gamma_pf`, `gamma_qf`, `gamma_p` and `gamma_q` families (docs/gammainc.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.GammaInc.Promise
public import Mathri.Special.GammaInc.Promise64
public import Mathri.Special.GammaInc.F32.P0.Gen
public import Mathri.Special.GammaInc.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_gamma_pf_*`: one program with FMA and one without. -/
def gammaPf : Fam where
  F := GammaInc.gamma_pf
  ladder := [prog GammaInc.ofP32 GammaInc.F32.P0.Gen.p]
  ladderNoFma := [prog GammaInc.ofP32 GammaInc.F32.P0.Gen.pNoFma]

/-- `mathri_gamma_qf_*`: likewise. -/
def gammaQf : Fam where
  F := GammaInc.gamma_qf
  ladder := [prog GammaInc.ofQ32 GammaInc.F32.P0.Gen.q]
  ladderNoFma := [prog GammaInc.ofQ32 GammaInc.F32.P0.Gen.qNoFma]

/-- `mathri_gamma_p_*`. -/
def gammaP : Fam where
  F := GammaInc.gamma_p
  ladder := [prog GammaInc.ofP64 GammaInc.F64.P3.Gen.p]
  ladderNoFma := [prog GammaInc.ofP64 GammaInc.F64.P3.Gen.pNoFma]
  minP := 3

/-- `mathri_gamma_q_*`. -/
def gammaQ : Fam where
  F := GammaInc.gamma_q
  ladder := [prog GammaInc.ofQ64 GammaInc.F64.P3.Gen.q]
  ladderNoFma := [prog GammaInc.ofQ64 GammaInc.F64.P3.Gen.qNoFma]
  minP := 3

def gammaIncEntries : Entries where
  fams := [gammaPf, gammaQf, gammaP, gammaQ]

end Mathri.Registry
