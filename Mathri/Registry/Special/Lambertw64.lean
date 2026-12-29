/-
The binary64 `lambertw0` and `lambertwm1` families (docs/lambertw0.md, docs/lambertwm1.md); binary32 is in
`Mathri.Registry.Special.Lambertw0` and `….Lambertwm1`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Lambertw0.Promise64
public import Mathri.Special.Lambertw0.F64.P0.Gen
public import Mathri.Special.Lambertwm1.Promise64
public import Mathri.Special.Lambertwm1.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_lambertw0_*`. -/
def lambertw0 : Fam where
  F := Lambertw0.lambertw0
  ladder := [prog Lambertw0.ofLambertw0 Lambertw0.F64.P0.Gen.p0]
  ladderNoFma := [prog Lambertw0.ofLambertw0 Lambertw0.F64.P0.Gen.p0NoFma]

/-- `mathri_lambertwm1_*`. -/
def lambertwm1 : Fam where
  F := Lambertwm1.lambertwm1
  ladder := [prog Lambertwm1.ofLambertwm1 Lambertwm1.F64.P0.Gen.p0]
  ladderNoFma := [prog Lambertwm1.ofLambertwm1 Lambertwm1.F64.P0.Gen.p0NoFma]

def lambertw64Entries : Entries where
  fams := [lambertw0, lambertwm1]

end Mathri.Registry
