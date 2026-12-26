/-
The programs of the binary64 `exp` with the trivial results in front of their slow paths
(`Mathri.Exp.expQuick`): those of its FMA ladder and of its FMA-free ladder under their C names, and, for the
`pN`, the entries that run them outside round-to-nearest as the programs of `Mathri.Exp.F64.AnyMode.Inst`.
-/
module

public import Mathri.Exp.F64.Quick
public import Mathri.Exp.F64.AnyMode.Inst
public import Mathri.Exp.F64.CR.Gen
public import Mathri.Exp.F64.CR.NoFma
public import Mathri.Exp.F64.PnInst
public import Mathri.Exp.F64.P30.Gen
public import Mathri.Exp.F64.P49.Gen
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Exp.F64.QuickInst

open Mathri.IR Mathri.F64

/-- `c` with the trivial results in front of its slow path: a program whose first test leaves the tiny `x`
to it already. -/
def ofRange (c : CertifiedExp) (f : Bool) (hp : 0 ≤ c.p) (thm : String) : CertifiedExp :=
  ⟨c.fn.quick (expQuick f), c.p, thm, expQuick_sound (c.fn.quick_or _ _) (a := .p c.p) hp c.sound⟩

/-- `c` with the trivial results, its fast path (`|x|` below the word `H`) from the word of the tiny `x`
up. -/
def ofBelow (c : CertifiedExp) (f : Bool) (H : ℕ) (hp : 0 ≤ c.p) (hH : wQSe < H ∧ H < 2 ^ 63)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary64),
      c.fn.body.testM m pool (.cons x .nil) = some ((F64.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedExp :=
  ⟨c.fn.quickAt (F64.rangeE wQSe H) (expQuick f), c.p, thm,
    expQuick_sound (F64.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

/-- `c`, correctly rounded, with the trivial results. -/
def ofCR (c : CertifiedExpCR) (f : Bool) (thm : String) : CertifiedExpCR :=
  ⟨c.fn.quick (expQuick f), thm, expQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def p49 : CertifiedExp :=
  ofBelow P49.Gen.p49 true 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p49"
def p30 : CertifiedExp :=
  ofBelow P30.Gen.p30 true 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p30"
def p4 : CertifiedExp :=
  ofBelow PnInst.p4 true 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p4"
def p1 : CertifiedExp :=
  ofBelow PnInst.p1 true 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p1"
def p0 : CertifiedExp :=
  ofRange PnInst.p0 true (by decide) "Mathri.Exp.F64.QuickInst.p0"
def cr : CertifiedExpCR :=
  ofCR CR.Gen.certified true "Mathri.Exp.F64.QuickInst.cr"
def p49NoFma : CertifiedExp :=
  ofBelow P49.Gen.p49NoFma false 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p49NoFma"
def p30NoFma : CertifiedExp :=
  ofBelow P30.Gen.p30NoFma false 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p30NoFma"
def p4NoFma : CertifiedExp :=
  ofBelow PnInst.p4NoFma false 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p4NoFma"
def p1NoFma : CertifiedExp :=
  ofBelow Inst.p1NoFma false 0x4085e00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp.F64.QuickInst.p1NoFma"
def p0NoFma : CertifiedExp :=
  ofRange PnInst.p0NoFma false (by decide) "Mathri.Exp.F64.QuickInst.p0NoFma"
def crNoFma : CertifiedExpCR :=
  ofCR CR.NoFma.cr false "Mathri.Exp.F64.QuickInst.crNoFma"

/-! ## Outside round-to-nearest -/

def p49Alt : AltMode64 :=
  altExp p49 (by decide) (AnyMode.Inst.any "mathri_exp_p49_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp.F64.QuickInst.p49Alt"
def p30Alt : AltMode64 :=
  altExp p30 (by decide) (AnyMode.Inst.any "mathri_exp_p30_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp.F64.QuickInst.p30Alt"
def p4Alt : AltMode64 :=
  altExp p4 (by decide) (AnyMode.Inst.any "mathri_exp_p4_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp.F64.QuickInst.p4Alt"
def p1Alt : AltMode64 :=
  altExp p1 zero_le_one (AnyMode.Inst.any "mathri_exp_p1_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp.F64.QuickInst.p1Alt"
def p0Alt : AltMode64 :=
  altExp p0 le_rfl (AnyMode.Inst.any "mathri_exp_p0_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp.F64.QuickInst.p0Alt"
def p49NoFmaAlt : AltMode64 :=
  altExp p49NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp_p49_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp.F64.QuickInst.p49NoFmaAlt"
def p30NoFmaAlt : AltMode64 :=
  altExp p30NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp_p30_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp.F64.QuickInst.p30NoFmaAlt"
def p4NoFmaAlt : AltMode64 :=
  altExp p4NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp_p4_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp.F64.QuickInst.p4NoFmaAlt"
def p1NoFmaAlt : AltMode64 :=
  altExp p1NoFma zero_le_one (AnyMode.Inst.anyNoFma "mathri_exp_p1_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp.F64.QuickInst.p1NoFmaAlt"
def p0NoFmaAlt : AltMode64 :=
  altExp p0NoFma le_rfl (AnyMode.Inst.anyNoFma "mathri_exp_p0_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp.F64.QuickInst.p0NoFmaAlt"

end Mathri.Exp.F64.QuickInst
