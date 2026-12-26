/-
The correctly rounded binary32 `pow`, `powr` and `pown` on the clamped kernel of `Mathri.Pow.F32.ClampCR`, with
FMA (cold call: the slow programs of `Mathri.Pow.F32.CR.Fma.Inst`) and without (`NoFma`, cold call: those of
`Mathri.Pow.F32.NoFma`, which compute a subnormal result without a spurious underflow; the slow program of
`Mathri.Pow.F32.Inst` raises it on an exact subnormal), under the same C names. No axiom but those
of the programs they call cold.
-/
module

public import Mathri.Pow.F32.ClampCR
public import Mathri.Pow.F32.CR.Fma.Inst
public import Mathri.Pow.F32.NoFma
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F32.ClampCRInst

open Mathri.Pow Mathri.Pow.F32.Clamp

def powf_cr : CertifiedPowfCR :=
  powfCRc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powf_cr" "powf_cr_acc"
    "Mathri.Pow.F32.ClampCRInst.powf_cr" CR.Fma.Inst.powfSlow

def powrf_cr : CertifiedPowrfCR :=
  powrfCRc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powrf_cr" "powrf_cr_acc"
    "Mathri.Pow.F32.ClampCRInst.powrf_cr" CR.Fma.Inst.powrfSlow

def pownf_cr : CertifiedPownfCR :=
  pownfCRc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_pownf_cr" "pownf_cr_acc"
    "Mathri.Pow.F32.ClampCRInst.pownf_cr" CR.Fma.Inst.pownfSlow

end Mathri.Pow.F32.ClampCRInst

namespace Mathri.Pow.F32.ClampCRInst.NoFma

open Mathri.Pow Mathri.Pow.F32.Clamp

def powf_cr : CertifiedPowfCR :=
  powfCRc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powf_cr" "powf_cr_nofma_acc"
    "Mathri.Pow.F32.ClampCRInst.NoFma.powf_cr" F32.NoFma.powf_cr true

def powrf_cr : CertifiedPowrfCR :=
  powrfCRc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powrf_cr" "powrf_cr_nofma_acc"
    "Mathri.Pow.F32.ClampCRInst.NoFma.powrf_cr" F32.NoFma.powrf_cr true

def pownf_cr : CertifiedPownfCR :=
  pownfCRc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_pownf_cr" "pownf_cr_nofma_acc"
    "Mathri.Pow.F32.ClampCRInst.NoFma.pownf_cr" F32.NoFma.pownf_cr true

end Mathri.Pow.F32.ClampCRInst.NoFma
