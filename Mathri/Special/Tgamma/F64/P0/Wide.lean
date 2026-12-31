/-
`tgamma_p0`, with FMA and without, with its long paths split into C functions, for the functions of `Mathri.Special`
that run it on many lanes.
-/
module

public import Mathri.Tgamma.F64.P0.GenFree

@[expose] public section

namespace Mathri.Tgamma.F64.P0.GenFree

/-- `p0` or, without FMA (`nf`), `p0NoFma` for binary32 functions, which run it on 16 lanes: there the stack frame of the reflection
exceeds a page unless its parts are functions of their own (`Mathri.Emit.Vec.isFramed`). -/
def wide (nf : Bool) : CertifiedTgamma :=
  let sfx := if nf then "_nofma" else ""
  mk nf sfx "Mathri.Tgamma.F64.P0.GenFree.wide" fun part => some (part ++ "_frame" ++ sfx)

/-- Without FMA. -/
def p0Wide : CertifiedTgamma := wide true

end Mathri.Tgamma.F64.P0.GenFree
