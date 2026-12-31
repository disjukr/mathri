/-
`mathri_sec_p0` (docs/sec.md): the binary64 `sec` within one ulp at every input, with no axiom
(`Mathri.Special.Cot.F64.P0.Spec`), a pair kernel and a double-double quotient. With FMA (`certified`)
the reductions of `mathri_sin_p0` and the kernel of `trig64_quick`; without (`noFma`) the reductions and
the pair kernel of `mathri_tan_p0` without FMA.
-/
module

public import Mathri.Special.Cot.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Sec.F64.P0.Gen

open Mathri.Special.Cot

/-- With FMA. -/
def certified : Mathri.Special.Sec.CertifiedSec where
  fn := fn64F .sec "sec_kernel" "mathri_sec_p0"
  p := 0
  theorem_ := "Mathri.Special.Sec.F64.P0.Gen.certified"
  sound := fn64F_sec _ _

/-- Without FMA. -/
def noFma : Mathri.Special.Sec.CertifiedSec where
  fn := fn64 .sec "sec_nf_kernel" "mathri_sec_p0"
  p := 0
  theorem_ := "Mathri.Special.Sec.F64.P0.Gen.noFma"
  sound := fn64_sec _ _

end Mathri.Special.Sec.F64.P0.Gen
