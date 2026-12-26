/-
The programs of the binary64 `exp2` with the trivial results in front of their slow paths
(`Mathri.Exp2.exp2Quick`): those of its FMA ladder and of its FMA-free ladder under their C names, and, for the
`pN`, the entries that run them outside round-to-nearest as the programs of `Mathri.Exp2.F64.AnyMode.Inst`.
-/
module

public import Mathri.Exp2.F64.Quick
public import Mathri.Exp2.F64.AnyMode.Inst
public import Mathri.Exp2.F64.CR.Gen
public import Mathri.Exp2.F64.CR.NoFma
public import Mathri.Exp2.F64.PnInst
public import Mathri.Exp2.F64.P30.Gen
public import Mathri.Exp2.F64.P49.Gen
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2.F64.QuickInst

open Mathri.IR Mathri.F64

/-- `c` with the trivial results in front of its slow path: a program whose first test leaves the tiny `x`
to it already. -/
def ofRange (c : CertifiedExp2) (f : Bool) (hp : 0 ≤ c.p) (thm : String) : CertifiedExp2 :=
  ⟨c.fn.quick (exp2Quick f), c.p, thm, exp2Quick_sound (c.fn.quick_or _ _) (a := .p c.p) hp c.sound⟩

/-- `c` with the trivial results, its fast path (`|x|` below the word `H`) from the word of the tiny `x`
up. -/
def ofBelow (c : CertifiedExp2) (f : Bool) (H : ℕ) (hp : 0 ≤ c.p) (hH : wQS2 < H ∧ H < 2 ^ 63)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary64),
      c.fn.body.testM m pool (.cons x .nil) = some ((F64.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedExp2 :=
  ⟨c.fn.quickAt (F64.rangeE wQS2 H) (exp2Quick f), c.p, thm,
    exp2Quick_sound (F64.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

/-- `c`, correctly rounded, with the trivial results. -/
def ofCR (c : CertifiedExp2CR) (f : Bool) (thm : String) : CertifiedExp2CR :=
  ⟨c.fn.quick (exp2Quick f), thm, exp2Quick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def p49 : CertifiedExp2 :=
  ofBelow P49.Gen.p49 true 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p49"
def p30 : CertifiedExp2 :=
  ofBelow P30.Gen.p30 true 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p30"
def p4 : CertifiedExp2 :=
  ofBelow PnInst.p4 true 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p4"
def p1 : CertifiedExp2 :=
  ofBelow PnInst.p1 true 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p1"
def p0 : CertifiedExp2 :=
  ofBelow Inst.p0 true 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p0"
def cr : CertifiedExp2CR :=
  ofCR CR.Gen.certified true "Mathri.Exp2.F64.QuickInst.cr"
def p49NoFma : CertifiedExp2 :=
  ofBelow P49.Gen.p49NoFma false 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p49NoFma"
def p4NoFma : CertifiedExp2 :=
  ofBelow PnInst.p4NoFma false 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p4NoFma"
def p1NoFma : CertifiedExp2 :=
  ofBelow Inst.p1NoFma false 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p1NoFma"
def p0NoFma : CertifiedExp2 :=
  ofBelow Inst.p0NoFma false 0x408fa00000000000 (by decide) (by decide) (fun _ _ _ => rfl)
    "Mathri.Exp2.F64.QuickInst.p0NoFma"
def crNoFma : CertifiedExp2CR :=
  ofCR CR.NoFma.cr false "Mathri.Exp2.F64.QuickInst.crNoFma"

/-! ## Outside round-to-nearest -/

def p49Alt : AltMode64 :=
  altExp2 p49 (by decide) (AnyMode.Inst.any "mathri_exp2_p49_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp2.F64.QuickInst.p49Alt"
def p30Alt : AltMode64 :=
  altExp2 p30 (by decide) (AnyMode.Inst.any "mathri_exp2_p30_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp2.F64.QuickInst.p30Alt"
def p4Alt : AltMode64 :=
  altExp2 p4 (by decide) (AnyMode.Inst.any "mathri_exp2_p4_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp2.F64.QuickInst.p4Alt"
def p1Alt : AltMode64 :=
  altExp2 p1 zero_le_one (AnyMode.Inst.any "mathri_exp2_p1_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp2.F64.QuickInst.p1Alt"
def p0Alt : AltMode64 :=
  altExp2 p0 le_rfl (AnyMode.Inst.any "mathri_exp2_p0_any") (AnyMode.Inst.any_spec _)
    "Mathri.Exp2.F64.QuickInst.p0Alt"
def p49NoFmaAlt : AltMode64 :=
  altExp2 p49NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp2_p49_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp2.F64.QuickInst.p49NoFmaAlt"
def p4NoFmaAlt : AltMode64 :=
  altExp2 p4NoFma (by decide) (AnyMode.Inst.anyNoFma "mathri_exp2_p4_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp2.F64.QuickInst.p4NoFmaAlt"
def p1NoFmaAlt : AltMode64 :=
  altExp2 p1NoFma zero_le_one (AnyMode.Inst.anyNoFma "mathri_exp2_p1_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp2.F64.QuickInst.p1NoFmaAlt"
def p0NoFmaAlt : AltMode64 :=
  altExp2 p0NoFma le_rfl (AnyMode.Inst.anyNoFma "mathri_exp2_p0_any") (AnyMode.Inst.anyNoFma_spec _)
    "Mathri.Exp2.F64.QuickInst.p0NoFmaAlt"

end Mathri.Exp2.F64.QuickInst
