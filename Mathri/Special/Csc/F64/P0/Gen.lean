/-
`mathri_csc_p0` (docs/csc.md): the binary64 `csc` within one ulp at every input, with no axiom
(`Mathri.Special.Cot.F64.P0.Spec`), a pair kernel and a double-double quotient. With FMA (`certified`)
the reductions of `mathri_sin_p0` and the kernel of `trig64_quick`; without (`noFma`) the reductions and
the pair kernel of `mathri_tan_p0` without FMA.
-/
module

public import Mathri.Special.Cot.F64.P0.Spec
public import Mathri.Special.Csc.Spec

@[expose] public section

namespace Mathri.Special.Csc.F64.P0.Gen

open Mathri.Special.Cot

/-- With FMA. -/
def certified : Mathri.Special.Cot.CertifiedPole Mathri.Special.Csc.cscR where
  fn := fn64F .csc "csc_kernel" "mathri_csc_p0"
  p := 0
  theorem_ := "Mathri.Special.Csc.F64.P0.Gen.certified"
  sound := fn64F_pole (k := .csc) rfl _ _

/-- Without FMA. -/
def noFma : Mathri.Special.Cot.CertifiedPole Mathri.Special.Csc.cscR where
  fn := fn64 .csc "csc_nf_kernel" "mathri_csc_p0"
  p := 0
  theorem_ := "Mathri.Special.Csc.F64.P0.Gen.noFma"
  sound := fn64_pole (k := .csc) rfl _ _

end Mathri.Special.Csc.F64.P0.Gen
