/-
The programs of the binary64 `exp10` with the trivial results in front of their slow paths
(`Mathri.Exp10.exp10Quick`): those of its FMA ladder and of its FMA-free ladder under their C names, and, for the
`pN`, the entries that run them outside round-to-nearest as the programs of `Mathri.Exp10.F64.AnyMode.Inst`.
-/
module

public import Mathri.Exp10.F64.Quick
public import Mathri.Exp10.F64.AnyMode.Inst
public import Mathri.Exp10.F64.CR.Gen
public import Mathri.Exp10.F64.CR.NoFma
public import Mathri.Exp10.F64.PnInst
public import Mathri.Exp10.F64.P30.Gen
public import Mathri.Exp10.F64.P49.Gen
public import Mathri.Exp10.F64.P1.NoFma

@[expose] public section

namespace Mathri.Exp10.F64.QuickInst

open Mathri.IR Mathri.F64

/-- `c` with the trivial results in front of its slow path: a program whose first test leaves the tiny `x`
to it already. -/
def ofRange (c : CertifiedExp10) (f : Bool) (hp : 0 ≤ c.p) (thm : String) : CertifiedExp10 :=
  ⟨c.fn.quick (exp10Quick f), c.p, thm, exp10Quick_sound (c.fn.quick_or _ _) (a := .p c.p) hp c.sound⟩

/-- `c` with the trivial results, its fast path (`|x|` below the word `H`) from the word of the tiny `x`
up. -/
def ofBelow (c : CertifiedExp10) (f : Bool) (H : ℕ) (hp : 0 ≤ c.p) (hH : wQS10 < H ∧ H < 2 ^ 63)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary64),
      c.fn.body.testM m pool (.cons x .nil) = some ((F64.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedExp10 :=
  ⟨c.fn.quickAt (F64.rangeE wQS10 H) (exp10Quick f), c.p, thm,
    exp10Quick_sound (F64.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

/-- `c`, correctly rounded, with the trivial results. -/
def ofCR (c : CertifiedExp10CR) (f : Bool) (thm : String) : CertifiedExp10CR :=
  ⟨c.fn.quick (exp10Quick f), thm, exp10Quick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def p49 : CertifiedExp10 :=
  ofBelow P49.Gen.p49 true 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p49"
def p30 : CertifiedExp10 :=
  ofBelow P30.Gen.p30 true 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p30"
def p4 : CertifiedExp10 :=
  ofBelow PnInst.p4 true 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p4"
def p1 : CertifiedExp10 :=
  ofBelow PnInst.p1 true 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p1"
def p0 : CertifiedExp10 :=
  ofRange PnInst.p0 true (by decide) "Mathri.Exp10.F64.QuickInst.p0"
def cr : CertifiedExp10CR :=
  ofCR CR.Gen.cr true "Mathri.Exp10.F64.QuickInst.cr"
def p49NoFma : CertifiedExp10 :=
  ofBelow P49.Gen.p49NoFma false 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p49NoFma"
def p30NoFma : CertifiedExp10 :=
  ofBelow P30.Gen.p30NoFma false 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p30NoFma"
def p4NoFma : CertifiedExp10 :=
  ofBelow PnInst.p4NoFma false 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p4NoFma"
def p1NoFma : CertifiedExp10 :=
  ofBelow P1.NoFma.certified false 0x4073000000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp10.F64.QuickInst.p1NoFma"
def p0NoFma : CertifiedExp10 :=
  ofRange PnInst.p0NoFma false (by decide) "Mathri.Exp10.F64.QuickInst.p0NoFma"
def crNoFma : CertifiedExp10CR :=
  ofCR CR.NoFma.cr false "Mathri.Exp10.F64.QuickInst.crNoFma"

/-! ## Outside round-to-nearest -/

def p49Alt : AltMode64 :=
  altExp10 p49 (by decide) (AnyMode.Inst.any "mathri_exp10_p49_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp10.F64.QuickInst.p49Alt"
def p30Alt : AltMode64 :=
  altExp10 p30 (by decide) (AnyMode.Inst.any "mathri_exp10_p30_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp10.F64.QuickInst.p30Alt"
def p4Alt : AltMode64 :=
  altExp10 p4 (by decide) (AnyMode.Inst.any "mathri_exp10_p4_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp10.F64.QuickInst.p4Alt"
def p1Alt : AltMode64 :=
  altExp10 p1 zero_le_one (AnyMode.Inst.any "mathri_exp10_p1_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp10.F64.QuickInst.p1Alt"
def p0Alt : AltMode64 :=
  altExp10 p0 le_rfl (AnyMode.Inst.any "mathri_exp10_p0_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp10.F64.QuickInst.p0Alt"
def p49NoFmaAlt : AltMode64 :=
  altExp10 p49NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp10_p49_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp10.F64.QuickInst.p49NoFmaAlt"
def p30NoFmaAlt : AltMode64 :=
  altExp10 p30NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp10_p30_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp10.F64.QuickInst.p30NoFmaAlt"
def p4NoFmaAlt : AltMode64 :=
  altExp10 p4NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp10_p4_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp10.F64.QuickInst.p4NoFmaAlt"
def p1NoFmaAlt : AltMode64 :=
  altExp10 p1NoFma zero_le_one (AnyMode.Inst.anyNoFma "mathri_exp10_p1_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp10.F64.QuickInst.p1NoFmaAlt"
def p0NoFmaAlt : AltMode64 :=
  altExp10 p0NoFma le_rfl (AnyMode.Inst.anyNoFma "mathri_exp10_p0_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp10.F64.QuickInst.p0NoFmaAlt"

end Mathri.Exp10.F64.QuickInst
