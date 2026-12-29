/-
The `powm1f` and `powm1` families (docs/powm1.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Powm1.Promise
public import Mathri.Special.Powm1.F32.P0.Gen
public import Mathri.Special.Powm1.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_powm1f_*`. -/
def powm1f : Fam where
  F := Powm1.powm1f
  ladder := [prog Powm1.ofPowm1f Powm1.F32.P0.Gen.p0]
  ladderNoFma := [prog Powm1.ofPowm1f Powm1.F32.P0.Gen.p0NoFma]

/-- `mathri_powm1_*`. -/
def powm1 : Fam where
  F := Powm1.powm1
  ladder := [prog Powm1.ofPowm1 Powm1.F64.P0.Gen.p0]
  ladderNoFma := [prog Powm1.ofPowm1 Powm1.F64.P0.Gen.p0NoFma]

def powm1Entries : Entries where
  fams := [powm1f, powm1]

end Mathri.Registry
