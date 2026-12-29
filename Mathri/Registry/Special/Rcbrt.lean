/-
The `rcbrtf` and `rcbrt` families (docs/rcbrt.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Rcbrt.Promise
public import Mathri.Special.Rcbrt.F32.P0.Gen
public import Mathri.Special.Rcbrt.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_rcbrtf_*`. -/
def rcbrtf : Fam where
  F := Rcbrt.rcbrtf
  ladder := [prog Rcbrt.ofRcbrtf Rcbrt.F32.P0.Gen.p0]
  ladderNoFma := [prog Rcbrt.ofRcbrtf Rcbrt.F32.P0.Gen.p0NoFma]

/-- `mathri_rcbrt_*`. -/
def rcbrt : Fam where
  F := Rcbrt.rcbrt
  ladder := [prog Rcbrt.ofRcbrt Rcbrt.F64.P0.Gen.p0]
  ladderNoFma := [prog Rcbrt.ofRcbrt Rcbrt.F64.P0.Gen.p0NoFma]

def rcbrtEntries : Entries where
  fams := [rcbrtf, rcbrt]

end Mathri.Registry
