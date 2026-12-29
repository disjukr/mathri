/-
The registration of `riemann_zetaf` and `riemann_zeta` (`Mathri.Registry.Base`), with FMA and without,
within one ulp.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.RiemannZeta.Promise
public import Mathri.Special.RiemannZeta.F32.P0.Gen
public import Mathri.Special.RiemannZeta.F32.P0.NoFma.Gen
public import Mathri.Special.RiemannZeta.F64.P0.Gen
public import Mathri.Special.RiemannZeta.F64.P0.NoFma.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_riemann_zetaf_*`. -/
def riemannZetaf : Fam where
  F := RiemannZeta.riemannZetaf
  ladder := [prog RiemannZeta.ofRiemannZetaf RiemannZeta.F32.P0.Gen.certified]
  ladderNoFma := [prog RiemannZeta.ofRiemannZetaf RiemannZeta.F32.P0.NoFma.Gen.certified]

/-- `mathri_riemann_zeta_*`. -/
def riemannZeta : Fam where
  F := RiemannZeta.riemannZeta
  ladder := [prog RiemannZeta.ofRiemannZeta RiemannZeta.F64.P0.Gen.certified]
  ladderNoFma := [prog RiemannZeta.ofRiemannZeta RiemannZeta.F64.P0.NoFma.Gen.certified]

/-- `riemann_zetaf` and `riemann_zeta`. -/
def riemannZetaEntries : Entries where
  fams := [riemannZetaf, riemannZeta]

end Mathri.Registry
