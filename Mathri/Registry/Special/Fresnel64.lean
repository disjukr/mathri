/-
The certified programs of the binary64 `fresnel_s` and `fresnel_c` (docs/fresnel.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Fresnel.Promise64
public import Mathri.Special.Fresnel.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_fresnel_s_*`. -/
def fresnelS64 : Fam where
  F := Fresnel.fresnel64 false
  ladder := [prog (Fresnel.ofFresnel64 false) Fresnel.F64.P0.Gen.s]
  ladderNoFma := [prog (Fresnel.ofFresnel64 false) Fresnel.F64.P0.Gen.sNoFma]

/-- `mathri_fresnel_c_*`. -/
def fresnelC64 : Fam where
  F := Fresnel.fresnel64 true
  ladder := [prog (Fresnel.ofFresnel64 true) Fresnel.F64.P0.Gen.c]
  ladderNoFma := [prog (Fresnel.ofFresnel64 true) Fresnel.F64.P0.Gen.cNoFma]

def fresnel64Entries : Entries where
  fams := [fresnelS64, fresnelC64]

end Mathri.Registry
