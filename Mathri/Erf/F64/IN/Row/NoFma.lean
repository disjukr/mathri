/-
`mathri_erf_in` without FMA, the strict enclosure of the binary64 `erf`: the rows of `mathri_erf_cr`'s
first stage with the neighbour test (`Mathri.Erf.erfRowInFn`), for a tiny `x` the ends of `2/√π·x`
(`Mathri.Erf.erfTinyIn`), and the program of
`Mathri.Erf.F64.IN.Gen` as the slow path, which alone needs the axiom `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erf.F64.IN.Gen
public import Mathri.Erf.F64.IN.Row.Fn
public import Mathri.Erf.F64.IN.Tiny
public import Mathri.Erf.F64.Row.Cert

@[expose] public section

namespace Mathri.Erf.F64.IN.Row.NoFma

open Mathri.Erf Mathri.Erf.F64.Row

/-- `mathri_erf_in` without FMA. -/
def erf_inNoFma : CertifiedErfIn where
  fn := erfTinyIn (erfRowInFn false Data.T IN.Gen.fn "erf_in_nf_full" "mathri_erf_in")
  theorem_ := "Mathri.Erf.F64.IN.Row.NoFma.erf_inNoFma"
  sound := erfTinyIn_sound (erfRowInFn_spec false Cert.ok IN.Gen.erf_inNoFma.sound _ _)

end Mathri.Erf.F64.IN.Row.NoFma
