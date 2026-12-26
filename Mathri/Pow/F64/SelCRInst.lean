/-
`mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` without unpredictable branches, for the SPMD versions,
with FMA and without (`SelCRInst.NoFma`): the programs of `Mathri.Pow.F64.SelCRFns`. Their cold calls are
those of the programs they replace (`Mathri.Pow.F64.CR.LnInst`, `Mathri.Pow.F64.NoFma`): no axiom beyond
those.
-/
module

public import Mathri.Pow.F64.SelCRFns
public import Mathri.Pow.F64.CR.LnInst
public import Mathri.Pow.F64.SelP0Inst
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.SelCRInst

open Mathri.Pow Mathri.Pow.F64.Sel Mathri.Pow.F64.CR

def pow_cr : CertifiedPowCR :=
  powCRs "mathri_pow_cr" "pow_cr_slow" "Mathri.Pow.F64.SelCRInst.pow_cr"
    (LnInst.dd.pow "pow_cr_acc" "Mathri.Pow.F64.CR.LnInst.pow_cr" LnInst.powSlow) false
    DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK SelP0Inst.tabZ

def powr_cr : CertifiedPowrCR :=
  powrCRs "mathri_powr_cr" "powr_cr_slow" "Mathri.Pow.F64.SelCRInst.powr_cr"
    (LnInst.dd.powr "powr_cr_acc" "Mathri.Pow.F64.CR.LnInst.powr_cr" LnInst.powrSlow) false
    DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK SelP0Inst.tabZ

def pown_cr : CertifiedPownCR :=
  pownCRs "mathri_pown_cr" "pown_cr_slow" "Mathri.Pow.F64.SelCRInst.pown_cr"
    (LnInst.dd.pown "pown_cr_acc" "Mathri.Pow.F64.CR.LnInst.pown_cr" LnInst.pownSlow) false
    DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK SelP0Inst.tabZ

namespace NoFma

def pow_cr : CertifiedPowCR :=
  powCRs "mathri_pow_cr" "pow_cr_nofma_full" "Mathri.Pow.F64.SelCRInst.NoFma.pow_cr" Inst.pow_crNoFma true
    DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK SelP0Inst.tabZ

def powr_cr : CertifiedPowrCR :=
  powrCRs "mathri_powr_cr" "powr_cr_nofma_full" "Mathri.Pow.F64.SelCRInst.NoFma.powr_cr" Inst.powr_crNoFma true
    DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK SelP0Inst.tabZ

def pown_cr : CertifiedPownCR :=
  pownCRs "mathri_pown_cr" "pown_cr_nofma_full" "Mathri.Pow.F64.SelCRInst.NoFma.pown_cr" Inst.pown_crNoFma true
    DdData.ok Exp2.F64.P0.Data.tab256OK DdData.expOK SelP0Inst.tabZ

end NoFma

end Mathri.Pow.F64.SelCRInst
