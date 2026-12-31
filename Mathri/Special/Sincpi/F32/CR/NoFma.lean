/-
The FMA-free `mathri_sincpif_cr`: the binary32 `sin(πx)/(πx)` correctly rounded, from the body of the FMA-free
`mathri_sincpi_p0`, under `Mathri.TMD.sincpif_tmd` (in the weaker form `sincpif_wide`). The listed inputs are run, in
the kernel (`hard_ok`). It is also the slow path of the program with FMA (`Mathri.Special.Sincpi.F32.CR.Gen`); the
directed modes take the ends of `mathri_sincpif_in`.
-/
module

public import Mathri.Special.Sincpi.F32.CR.Fn
public import Mathri.Special.Sincpi.F32.CR.TMD
public import Mathri.Special.Sincpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Sincpi.F32.CR.NoFma

open Mathri.F64 FloatLib.Floats

/-- The binary64 `sincpi` within an ulp. -/
abbrev p0 : CertifiedSincpi64 := Mathri.Special.Sincpi.F64.P0.Gen.certified

private abbrev HardAt (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l,
  ExecFloat.Binary.toNatBits (rndF (spcrY p0.fn.run (BitVec.ofNat 32 p.1) (ExecFloat.Binary.ofNatBits p.1))) =
    p.2 ∧
  ExecFloat.Binary.toNatBits
    (rndF (spcrY p0.fn.run (BitVec.ofNat 32 p.1) (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31)))) = p.2 ∧
  F32.Fin32 (ExecFloat.Binary.ofNatBits p.2 : Binary32)

-- in parts, which Lean checks in parallel
private theorem hard1 : HardAt (Mathri.TMD.sincpifHard.take 4) := by decide +kernel
private theorem hard2 : HardAt ((Mathri.TMD.sincpifHard.drop 4).take 4) := by decide +kernel
private theorem hard3 : HardAt ((Mathri.TMD.sincpifHard.drop 8).take 4) := by decide +kernel
private theorem hard4 : HardAt (Mathri.TMD.sincpifHard.drop 12) := by decide +kernel

/-- The listed inputs, of both signs. -/
theorem hard_ok : HardOK p0.fn.run Mathri.TMD.sincpifHard := by
  refine ⟨by decide +kernel, fun p hp => ?_⟩
  rw [← List.take_append_drop 4 Mathri.TMD.sincpifHard, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hard1 p hp
  rw [← List.take_append_drop 4 (Mathri.TMD.sincpifHard.drop 4), List.mem_append, List.drop_drop] at hp
  rcases hp with hp | hp
  · exact hard2 p hp
  rw [← List.take_append_drop 4 (Mathri.TMD.sincpifHard.drop (4 + 4)), List.mem_append, List.drop_drop] at hp
  rcases hp with hp | hp
  exacts [hard3 p hp, hard4 p hp]

/-- The certified function. -/
def certified : CertifiedSincpi32CR where
  fn := spcrFn "mathri_sincpif_cr" "sincpi_p0_nf_frame" p0.fn
  theorem_ := "Mathri.Special.Sincpi.F32.CR.NoFma.certified"
  sound := by
    rw [spcrFn_run]
    exact spcrF_spec p0.sound Mathri.TMD.sincpif_wide hard_ok

end Mathri.Special.Sincpi.F32.CR.NoFma
