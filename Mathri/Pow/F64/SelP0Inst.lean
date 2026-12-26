/-
`mathri_pow_p0`, `mathri_powr_p0` and `mathri_pown_p0` without unpredictable branches, with FMA and without
(`SelP0Inst.NoFma`): the programs of `Mathri.Pow.F64.SelP0Fns`, with `Mathri.Pow.F64.P0.FsInst` and `NoFma`
in the cold call. No axiom.
-/
module

public import Mathri.Pow.F64.SelP0Fns
public import Mathri.Pow.F64.P0.FsInst
public import Mathri.Pow.F64.NoFma
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.SelP0Inst

open Mathri.Pow Mathri.Pow.F64.Sel

set_option exponentiation.threshold 2000

theorem tabZ : TabZ Exp2.F64.P0.Data.T256 := by unfold TabZ; decide +kernel

def pow_p0 : CertifiedPow :=
  powP0 false 0 le_rfl "mathri_pow_p0" "pow_p0_cold" "Mathri.Pow.F64.SelP0Inst.pow_p0" P0.FsInst.pow_p0 le_rfl
    CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabZ

def powr_p0 : CertifiedPowr :=
  powrP0 false 0 le_rfl "mathri_powr_p0" "powr_p0_cold" "Mathri.Pow.F64.SelP0Inst.powr_p0" P0.FsInst.powr_p0 le_rfl
    CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabZ

def pown_p0 : CertifiedPown :=
  pownP0 false 0 le_rfl "mathri_pown_p0" "pown_p0_cold" "Mathri.Pow.F64.SelP0Inst.pown_p0" P0.FsInst.pown_p0 le_rfl
    CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabZ

namespace NoFma

def pow_p0 : CertifiedPow :=
  powP0 true 0 le_rfl "mathri_pow_p0" "pow_p0_nofma_cold" "Mathri.Pow.F64.SelP0Inst.NoFma.pow_p0"
    F64.NoFma.pow_p0 le_rfl CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabZ

def powr_p0 : CertifiedPowr :=
  powrP0 true 0 le_rfl "mathri_powr_p0" "powr_p0_nofma_cold" "Mathri.Pow.F64.SelP0Inst.NoFma.powr_p0"
    F64.NoFma.powr_p0 le_rfl CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabZ

def pown_p0 : CertifiedPown :=
  pownP0 true 0 le_rfl "mathri_pown_p0" "pown_p0_nofma_cold" "Mathri.Pow.F64.SelP0Inst.NoFma.pown_p0"
    F64.NoFma.pown_p0 le_rfl CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabZ

end NoFma

end Mathri.Pow.F64.SelP0Inst
