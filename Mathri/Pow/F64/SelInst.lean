/-
`mathri_pow_p12`, `mathri_powr_p12`, `mathri_pown_p12` and the `p25` ones without unpredictable branches,
with FMA and without (`SelInst.NoFma`): the kernel of `Mathri.Pow.F64.SelKer`, and in a cold call the programs of
`Mathri.Pow.F64.P12.LiteInst`, `P25.Inst` and `NoFma`, for the arguments that the gate leaves out and for
`lim ≤ |t| < 1080`. `lim` is `768` for `p12` (`640` without FMA), `1020` for `p25`. No axiom.
-/
module

public import Mathri.Pow.F64.SelFns
public import Mathri.Pow.F64.LiteTier
public import Mathri.Pow.F64.P12.LiteInst
public import Mathri.Pow.F64.P25.Inst
public import Mathri.Pow.F64.NoFma
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.SelInst

open Mathri.Pow Mathri.Pow.F64.Lite Mathri.Pow.F64.Sel

set_option exponentiation.threshold 2000

theorem xe_f : xe false = 0 := rfl
theorem xe_t : xe true = 161 / 100 / 2 ^ 53 := rfl

theorem word768 : Mathri.F64.wordAbs (0x4088000000000000#64).toNat = 768 := by
  change Mathri.F64.wordAbs 0x4088000000000000 = 768; unfold Mathri.F64.wordAbs; norm_num

theorem word640 : Mathri.F64.wordAbs (0x4084000000000000#64).toNat = 640 := by
  change Mathri.F64.wordAbs 0x4084000000000000 = 640; unfold Mathri.F64.wordAbs; norm_num

theorem word1020 : Mathri.F64.wordAbs (0x408fe00000000000#64).toNat ≤ 1020 := by
  change Mathri.F64.wordAbs 0x408fe00000000000 ≤ 1020; unfold Mathri.F64.wordAbs; norm_num

/-- `p12` below `768`, `n` rounded to binary64. -/
def sel12 : SelTier 12 where
  S := p12
  nf := false
  lim := 0x4088000000000000#64
  spec := ⟨26 / 10 / 2 ^ 53, 0, 102 / 100 / 2 ^ 53, 1 / 2 ^ 55 + 3 / 1024 / 2 ^ 52, 1 / 2 ^ 45 + 1 / 2 ^ 61, {
    ok := Tier.one_ok (Ar := 768) (e2 := 26 / 10 / 2 ^ 53) (by norm_num) (by norm_num) (fun _ => rfl) p12_ok
      (by positivity) (by norm_num) (by norm_num) (by rw [xe_f, add_zero]) (by positivity) (by norm_num)
      (by norm_num) (by positivity) (by norm_num) (by decide) (by decide) word768 (by norm_num)
      (by refine ⟨by positivity, by norm_num, by norm_num, by norm_num⟩) (fun h => absurd h (by decide))
    hl := by decide
    hS := p12_ok
    hκ0 := by positivity
    hκ := by norm_num
    he := le_rfl
    hd := le_rfl
    hw := by norm_num
    hwn := le_rfl
    hlim0 := by decide
    hlim := by rw [word768]; norm_num
    hp30 := by norm_num }⟩
  nofail _ := rfl
  nofailS _ := rfl
  nofailL _ := rfl

/-- `p12` without FMA, below `640`. -/
def sel12n : SelTier 12 where
  S := p12n
  nf := true
  lim := 0x4084000000000000#64
  spec := ⟨26 / 10 / 2 ^ 53, 0, 102 / 100 / 2 ^ 53, 1 / 2 ^ 55 + 3 / 1024 / 2 ^ 52, 1 / 2 ^ 45 + 1 / 2 ^ 61, {
    ok := Tier.one_ok (Ar := 640) (e2 := 421 / 100 / 2 ^ 53) (by norm_num) (by norm_num) (fun _ => rfl) p12n_ok
      (by positivity) (by norm_num) (by norm_num) (by rw [xe_t]; norm_num) (by positivity) (by norm_num)
      (by norm_num) (by positivity) (by norm_num) (by decide) (by decide) word640 (by norm_num)
      (by refine ⟨by positivity, by norm_num, by norm_num, by norm_num⟩) (fun h => absurd h (by decide))
    hl := by decide
    hS := p12n_ok
    hκ0 := by positivity
    hκ := by norm_num
    he := le_rfl
    hd := le_rfl
    hw := by norm_num
    hwn := le_rfl
    hlim0 := by decide
    hlim := by rw [word640]; norm_num
    hp30 := by norm_num }⟩
  nofail _ := rfl
  nofailS _ := rfl
  nofailL _ := rfl

/-- `p25`, below `1020`. -/
def sel25 : SelTier 25 where
  S := p25
  nf := false
  lim := 0x408fe00000000000#64
  spec := ⟨1 / 2 ^ 43, 520 / 2 ^ 53, 102 / 100 / 2 ^ 53, 37 / 10 ^ 13 + 3 / 1024 / 2 ^ 52, 1 / 2 ^ 33 + 1 / 2 ^ 61, {
    ok := tier25_ok
    hl := by decide
    hS := p25_ok
    hκ0 := by positivity
    hκ := by norm_num
    he := by norm_num
    hd := by positivity
    hw := by norm_num
    hwn := le_rfl
    hlim0 := by decide
    hlim := word1020
    hp30 := by norm_num }⟩
  nofail _ := rfl
  nofailS _ := rfl
  nofailL _ := rfl

/-- `p25` without FMA. -/
def sel25n : SelTier 25 where
  S := p25n
  nf := true
  lim := 0x408fe00000000000#64
  spec := ⟨1 / 2 ^ 43, 520 / 2 ^ 53, 102 / 100 / 2 ^ 53, 37 / 10 ^ 13 + 3 / 1024 / 2 ^ 52, 1 / 2 ^ 33 + 1 / 2 ^ 61, {
    ok := tier25n_ok
    hl := by decide
    hS := p25n_ok
    hκ0 := by positivity
    hκ := by norm_num
    he := by norm_num
    hd := by positivity
    hw := by norm_num
    hwn := le_rfl
    hlim0 := by decide
    hlim := word1020
    hp30 := by norm_num }⟩
  nofail _ := rfl
  nofailS _ := rfl
  nofailL _ := rfl

theorem tabOne : TabOne Exp2.F64.P0.Data.T256 := by unfold TabOne; decide +kernel

def pow_p12 : CertifiedPow :=
  powS sel12 (by norm_num) "mathri_pow_p12" "pow_p12_cold" "Mathri.Pow.F64.SelInst.pow_p12" P12.LiteInst.pow_p12
    le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def powr_p12 : CertifiedPowr :=
  powrS sel12 (by norm_num) "mathri_powr_p12" "powr_p12_cold" "Mathri.Pow.F64.SelInst.powr_p12" P12.LiteInst.powr_p12
    le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def pown_p12 : CertifiedPown :=
  pownS sel12 (by norm_num) "mathri_pown_p12" "pown_p12_cold" "Mathri.Pow.F64.SelInst.pown_p12" P12.LiteInst.pown_p12
    le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def pow_p25 : CertifiedPow :=
  powS sel25 (by norm_num) "mathri_pow_p25" "pow_p25_cold" "Mathri.Pow.F64.SelInst.pow_p25" P25.Inst.pow_p25
    le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def powr_p25 : CertifiedPowr :=
  powrS sel25 (by norm_num) "mathri_powr_p25" "powr_p25_cold" "Mathri.Pow.F64.SelInst.powr_p25" P25.Inst.powr_p25
    le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def pown_p25 : CertifiedPown :=
  pownS sel25 (by norm_num) "mathri_pown_p25" "pown_p25_cold" "Mathri.Pow.F64.SelInst.pown_p25" P25.Inst.pown_p25
    le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

namespace NoFma

def pow_p12 : CertifiedPow :=
  powS sel12n (by norm_num) "mathri_pow_p12" "pow_p12_nofma_cold" "Mathri.Pow.F64.SelInst.NoFma.pow_p12"
    F64.NoFma.pow_p12 le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def powr_p12 : CertifiedPowr :=
  powrS sel12n (by norm_num) "mathri_powr_p12" "powr_p12_nofma_cold" "Mathri.Pow.F64.SelInst.NoFma.powr_p12"
    F64.NoFma.powr_p12 le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def pown_p12 : CertifiedPown :=
  pownS sel12n (by norm_num) "mathri_pown_p12" "pown_p12_nofma_cold" "Mathri.Pow.F64.SelInst.NoFma.pown_p12"
    F64.NoFma.pown_p12 le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def pow_p25 : CertifiedPow :=
  powS sel25n (by norm_num) "mathri_pow_p25" "pow_p25_nofma_cold" "Mathri.Pow.F64.SelInst.NoFma.pow_p25"
    F64.NoFma.pow_p25 le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def powr_p25 : CertifiedPowr :=
  powrS sel25n (by norm_num) "mathri_powr_p25" "powr_p25_nofma_cold" "Mathri.Pow.F64.SelInst.NoFma.powr_p25"
    F64.NoFma.powr_p25 le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

def pown_p25 : CertifiedPown :=
  pownS sel25n (by norm_num) "mathri_pown_p25" "pown_p25_nofma_cold" "Mathri.Pow.F64.SelInst.NoFma.pown_p25"
    F64.NoFma.pown_p25 le_rfl CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK tabOne

end NoFma

end Mathri.Pow.F64.SelInst
