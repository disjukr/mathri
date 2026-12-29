/-
The certified programs of the binary64 `dilog` (docs/dilog.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Dilog.Promise64
public import Mathri.Special.Dilog.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_dilog_*`. -/
def dilog64 : Fam where
  F := Dilog.dilog64
  ladder := [prog Dilog.ofDilog64 Dilog.F64.P0.Gen.p0]
  ladderNoFma := [prog Dilog.ofDilog64 Dilog.F64.P0.Gen.p0NoFma]

def dilog64Entries : Entries where
  fams := [dilog64]

end Mathri.Registry
