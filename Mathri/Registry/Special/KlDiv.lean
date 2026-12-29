/-
The certified programs of `kl_divf` and `kl_div`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.KlDiv.Promise
public import Mathri.Special.KlDiv.F32.P0.Gen
public import Mathri.Special.KlDiv.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def kl_divf : Fam where
  F := KlDiv.kl_divf
  ladder := [prog KlDiv.ofKl_divf KlDiv.F32.P0.Gen.certified]
  ladderNoFma := [prog KlDiv.ofKl_divf KlDiv.F32.P0.Gen.noFma]

def kl_div : Fam where
  F := KlDiv.kl_div
  ladder := [prog KlDiv.ofKl_div KlDiv.F64.P0.Gen.certified]
  ladderNoFma := [prog KlDiv.ofKl_div KlDiv.F64.P0.Gen.noFma]

def klDivEntries : Entries where
  fams := [kl_divf, kl_div]

end Mathri.Registry
