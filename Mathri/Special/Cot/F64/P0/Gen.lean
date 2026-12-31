/-
`mathri_cot_p0` (docs/cot.md): the binary64 `cot` within one ulp at every input, with no axiom
(`Mathri.Special.Cot.F64.P0.Spec`), a pair kernel and a double-double quotient. With FMA (`certified`)
the reductions of `mathri_sin_p0` and the kernel of `trig64_quick`; without (`noFma`) the reductions and
the pair kernel of `mathri_tan_p0` without FMA.
-/
module

public import Mathri.Special.Cot.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Cot.F64.P0.Gen

open Mathri.Special.Cot

/-- With FMA. -/
def certified : Mathri.Special.Cot.CertifiedPole Real.cot where
  fn := fn64F .cot "cot_kernel" "mathri_cot_p0"
  p := 0
  theorem_ := "Mathri.Special.Cot.F64.P0.Gen.certified"
  sound := (funext fun x => (Real.cot_eq_cos_div_sin x).symm : Kind.cot.F = Real.cot) ▸ fn64F_pole rfl _ _

/-- Without FMA. -/
def noFma : Mathri.Special.Cot.CertifiedPole Real.cot where
  fn := fn64 .cot "cot_nf_kernel" "mathri_cot_p0"
  p := 0
  theorem_ := "Mathri.Special.Cot.F64.P0.Gen.noFma"
  sound := (funext fun x => (Real.cot_eq_cos_div_sin x).symm : Kind.cot.F = Real.cot) ▸ fn64_pole rfl _ _

end Mathri.Special.Cot.F64.P0.Gen
