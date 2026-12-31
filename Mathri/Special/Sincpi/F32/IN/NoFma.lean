/-
The FMA-free `mathri_sincpif_in`: the strict enclosure of the binary32 `sin(πx)/(πx)`, from the body of the FMA-free
`mathri_sincpi_p0`, under `Mathri.TMD.sincpif_in_tmd` (in the weaker form `sincpif_in_wide`), whose listed inputs are the
exceptions. It is also the slow path of the program with FMA (`Mathri.Special.Sincpi.F32.IN.Gen`).
-/
module

public import Mathri.Special.Sincpi.F32.IN.Fn
public import Mathri.Special.Sincpi.F32.CR.TMD
public import Mathri.Special.Sincpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Sincpi.F32.IN.NoFma

open Mathri.F32 (hardWords inHardOK)
open FloatLib.Floats

/-- The binary64 `sincpi` within an ulp. -/
abbrev p0 : CertifiedSincpi64 := Mathri.Special.Sincpi.F64.P0.Gen.certified

/-- The exceptions, by the word of `|x|`. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.sincpifInHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem words_ok : hardWords Mathri.TMD.sincpifInHard = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.sincpifInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- `inHardOK` in parts, which Lean checks in parallel. -/
theorem inHardOK_parts {odd : Bool} {S : Binary32 → Mathri.F32.Ends32} {l : List (ℕ × ℕ × ℕ)} (n : ℕ)
    (h1 : inHardOK odd S (l.take n) = true) (h2 : inHardOK odd S (l.drop n) = true) :
    inHardOK odd S l = true := by
  rw [← List.take_append_drop n l]
  unfold Mathri.F32.inHardOK Mathri.F32.signHard at *
  simp only [List.map_append, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

private abbrev hardFrom (i : ℕ) : List (ℕ × ℕ × ℕ) := (Mathri.TMD.sincpifInHard.drop i).take 5

private theorem hard1 : inHardOK false (spcInF p0.fn.run ex) (hardFrom 0) = true := by decide +kernel
private theorem hard2 : inHardOK false (spcInF p0.fn.run ex) (hardFrom 5) = true := by decide +kernel
private theorem hard3 : inHardOK false (spcInF p0.fn.run ex) (hardFrom 10) = true := by decide +kernel
private theorem hard4 : inHardOK false (spcInF p0.fn.run ex) (Mathri.TMD.sincpifInHard.drop 15) = true := by
  decide +kernel

/-- The listed inputs, of both signs. -/
theorem hard_ok : inHardOK false (spcInF p0.fn.run ex) Mathri.TMD.sincpifInHard = true := by
  refine inHardOK_parts 5 hard1 (inHardOK_parts 5 ?_ (inHardOK_parts 5 ?_ ?_))
  · exact hard2
  · rw [List.drop_drop]; exact hard3
  · rw [List.drop_drop, List.drop_drop]; exact hard4

/-- No listed input is an integer. -/
theorem noZero_ok : noZero p0.fn.run Mathri.TMD.sincpifInHard = true := by decide +kernel

/-- The certified function. -/
def certified : CertifiedSincpi32In where
  fn := spcInFn "mathri_sincpif_in" "sincpi_p0_nf_frame" p0.fn ex .empty
  theorem_ := "Mathri.Special.Sincpi.F32.IN.NoFma.certified"
  sound := spcInFn_spec p0.sound _ _ words_ok ex_ok Mathri.TMD.sincpif_in_wide
    noZero_ok hard_ok

end Mathri.Special.Sincpi.F32.IN.NoFma
