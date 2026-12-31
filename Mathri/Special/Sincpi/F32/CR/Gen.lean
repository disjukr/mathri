/-
`mathri_sincpif_cr` with FMA: the binary32 `sin(πx)/(πx)` correctly rounded on the row kernel of `sinpif`
(`Mathri.Special.Sincpi.F32.CR.srowFn`), under `Mathri.TMD.sincpif_tmd`, with the FMA-free program as its slow path.
The listed inputs are run, in the kernel (`hard_ok`).
-/
module

public import Mathri.Special.Sincpi.F32.CR.Row
public import Mathri.Special.Sincpi.F32.CR.NoFma

@[expose] public section

namespace Mathri.Special.Sincpi.F32.CR.Gen

/-- The listed inputs. -/
theorem hard_ok : rowHard Mathri.TMD.sincpifHard = true := by decide +kernel

/-- The certified function. -/
def certified : CertifiedSincpi32CR where
  fn := srowFn "mathri_sincpif_cr" "sincpif_cr_slow" NoFma.certified.fn
  theorem_ := "Mathri.Special.Sincpi.F32.CR.Gen.certified"
  sound := by
    rw [srowFn_run]
    exact srowF_spec NoFma.certified.sound Mathri.TMD.sincpif_tmd hard_ok

end Mathri.Special.Sincpi.F32.CR.Gen
