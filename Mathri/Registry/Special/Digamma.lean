/-
The `digammaf` and `digamma` families (docs/digamma.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Digamma.Promise
public import Mathri.Special.Digamma.F32.P0.Gen
public import Mathri.Special.Digamma.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_digammaf_*`. -/
def digammaf : Fam where
  F := Digamma.digammaf
  ladder := [prog Digamma.ofDigammaf Digamma.F32.P0.Gen.p0]
  ladderNoFma := [prog Digamma.ofDigammaf Digamma.F32.P0.Gen.p0NoFma]

/-- `mathri_digamma_*`. -/
def digamma : Fam where
  F := Digamma.digamma
  ladder := [prog Digamma.ofDigamma Digamma.F64.P0.Gen.p0]
  ladderNoFma := [prog Digamma.ofDigamma Digamma.F64.P0.Gen.p0NoFma]

def digammaEntries : Entries where
  fams := [digammaf, digamma]

end Mathri.Registry
