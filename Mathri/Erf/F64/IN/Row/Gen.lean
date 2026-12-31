/-
`mathri_erf_in` with FMA, the strict enclosure of the binary64 `erf`: the rows of `mathri_erf_cr`'s
first stage with the neighbour test (`Mathri.Erf.erfRowInFn`), for a tiny `x` the ends of `2/√π·x`
(`Mathri.Erf.erfTinyIn`), and the program of
`Mathri.Erf.F64.IN.GenFma` as the slow path, which alone needs the axiom `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erf.F64.IN.GenFma
public import Mathri.Erf.F64.IN.Row.Fn
public import Mathri.Erf.F64.IN.Tiny
public import Mathri.Erf.F64.Row.Cert

@[expose] public section

namespace Mathri.Erf.F64.IN.Row.Gen

open Mathri.Erf Mathri.Erf.F64.Row

/-- `mathri_erf_in` with FMA. -/
def erf_in : CertifiedErfIn where
  fn := erfTinyIn (erfRowInFn true Data.T GenFma.fn "erf_in_full" "mathri_erf_in")
  theorem_ := "Mathri.Erf.F64.IN.Row.Gen.erf_in"
  sound := erfTinyIn_sound (erfRowInFn_spec true Cert.ok GenFma.erf_in.sound _ _)

end Mathri.Erf.F64.IN.Row.Gen
