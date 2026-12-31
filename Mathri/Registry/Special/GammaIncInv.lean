/-
The `gamma_p_invf` and `gamma_q_invf` families (docs/gamma_p_inv.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.GammaIncInv.Promise
public import Mathri.Special.GammaIncInv.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_gamma_p_invf_*`: one program, with no FMA. -/
def gammaPInvf : Fam where
  F := GammaIncInv.gamma_p_invf
  ladder := [prog GammaIncInv.ofP32 GammaIncInv.F32.P0.Gen.p]
  ladderNoFma := [prog GammaIncInv.ofP32 GammaIncInv.F32.P0.Gen.p]

/-- `mathri_gamma_q_invf_*`: likewise. -/
def gammaQInvf : Fam where
  F := GammaIncInv.gamma_q_invf
  ladder := [prog GammaIncInv.ofQ32 GammaIncInv.F32.P0.Gen.q]
  ladderNoFma := [prog GammaIncInv.ofQ32 GammaIncInv.F32.P0.Gen.q]

def gammaIncInvEntries : Entries where
  fams := [gammaPInvf, gammaQInvf]

end Mathri.Registry
