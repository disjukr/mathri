/-
`mathri_sincpif_in` with FMA: the strict enclosure of the binary32 `sin(πx)/(πx)` on the row kernel of `sinpif`
(`Mathri.Special.Sincpi.F32.IN.rowInFn`), under `Mathri.TMD.sincpif_in_tmd`, whose listed inputs are the
exceptions, with the FMA-free program as its slow path.
-/
module

public import Mathri.Special.Sincpi.F32.IN.Row
public import Mathri.Special.Sincpi.F32.IN.NoFma

@[expose] public section

namespace Mathri.Special.Sincpi.F32.IN.Gen

open Mathri.F32 (inHardOK)

/-- The exceptions of the fast range, `|x| < 2^16`. -/
def ex : List (BitVec 32 × BitVec 32) := NoFma.ex.filter fun p => p.1.toNat < 0x47800000

theorem ex_ok : ex.all (fun p => (Mathri.TMD.sincpifInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

private abbrev hardFrom (i : ℕ) : List (ℕ × ℕ × ℕ) := (Mathri.TMD.sincpifInHard.drop i).take 5

private theorem hard1 : inHardOK false (rowInF NoFma.certified.fn.run ex) (hardFrom 0) = true := by decide +kernel
private theorem hard2 : inHardOK false (rowInF NoFma.certified.fn.run ex) (hardFrom 5) = true := by decide +kernel
private theorem hard3 : inHardOK false (rowInF NoFma.certified.fn.run ex) (hardFrom 10) = true := by decide +kernel
private theorem hard4 : inHardOK false (rowInF NoFma.certified.fn.run ex) (Mathri.TMD.sincpifInHard.drop 15) = true := by
  decide +kernel

/-- The listed inputs, of both signs, checked in parts, in parallel. -/
theorem hard_ok : inHardOK false (rowInF NoFma.certified.fn.run ex) Mathri.TMD.sincpifInHard = true := by
  refine NoFma.inHardOK_parts 5 hard1 (NoFma.inHardOK_parts 5 ?_ (NoFma.inHardOK_parts 5 ?_ ?_))
  · exact hard2
  · rw [List.drop_drop]; exact hard3
  · rw [List.drop_drop, List.drop_drop]; exact hard4

/-- No listed input is an integer. -/
theorem noZero_ok : noZeroRow Mathri.TMD.sincpifInHard = true := by decide +kernel

/-- The certified function. -/
def certified : CertifiedSincpi32In where
  fn := rowInFn "mathri_sincpif_in" "sincpif_in_slow" NoFma.certified.fn ex .empty
  theorem_ := "Mathri.Special.Sincpi.F32.IN.Gen.certified"
  sound := rowInFn_spec NoFma.certified.sound _ _ NoFma.words_ok ex_ok Mathri.TMD.sincpif_in_tmd
    noZero_ok hard_ok

end Mathri.Special.Sincpi.F32.IN.Gen
