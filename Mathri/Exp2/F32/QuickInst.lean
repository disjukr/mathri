/-
The programs of `exp2f` with the trivial results in front of their slow paths (`Mathri.Exp2.exp2fQuick`):
the scalar `mathri_exp2f_cr`, and the scalar programs of the `pN` tiers, whose fast path now starts at `2^-26`. The
SPMD versions keep their programs: with the block they are slower (their slow path has few branches).
-/
module

public import Mathri.Exp2.F32.Quick
public import Mathri.Exp2.F32.CR.GenTab
public import Mathri.Exp2.F32.CR.NoFma
public import Mathri.Exp2.F32.P0.GenTab
public import Mathri.Exp2.F32.P6.Gen
public import Mathri.Exp2.F32.P16.Gen
public import Mathri.Exp2.F32.P20.Gen

@[expose] public section

namespace Mathri.Exp2.F32.QuickInst

open Mathri.IR

/-- `c` with the trivial results, correctly rounded as it is; `thm` names the theorem. -/
def ofCR (c : CertifiedExp2fCR) (thm : String) : CertifiedExp2fCR :=
  ⟨c.fn.quick exp2fQuick, thm, exp2fQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def cr : CertifiedExp2fCR := ofCR CR.GenTab.cr "Mathri.Exp2.F32.QuickInst.cr"
/-- For scalar code only: the SPMD versions of `CR.NoFma.cr` run its slow path on vectors, and gain nothing. -/
def crNoFma : CertifiedExp2fCR :=
  ⟨CR.NoFma.cr.fn.quick exp2fQuick (CR.NoFma.cr.fn.name ++ "_scalar"), "Mathri.Exp2.F32.QuickInst.crNoFma",
    exp2fQuick_sound (CR.NoFma.cr.fn.quick_or _ _) (a := .cr) trivial CR.NoFma.cr.sound⟩

theorem cr_spec (m : Mode) : Exp2Spec32RM m (cr.fn.runM m) :=
  exp2fQuick_RM (Fn1.quick_or _ _ _) (CR.GenTab.spec m)
theorem crNoFma_spec (m : Mode) : Exp2Spec32RM m (crNoFma.fn.runM m) :=
  exp2fQuick_RM (Fn1.quick_or _ _ _) (CR.NoFma.spec m)

/-- The scalar program of a `pN`, its fast path (`|x|` below the word `H`) from `2^-26` up. -/
def ofPN (c : CertifiedExp2f) (H : ℕ) (hp : 0 ≤ c.p) (hH : wCPNear < H ∧ H < 2 ^ 31)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary32),
      c.fn.body.testM m pool (.cons x .nil) = some ((F32.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedExp2f :=
  ⟨c.fn.quickAt (F32.rangeE wCPNear H) exp2fQuick (c.fn.name ++ "_scalar"), c.p, thm,
    exp2fQuick_sound (F32.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

def p0 : CertifiedExp2f := ofPN P0.GenTab.certified 0x43160000 (by decide) (by decide) (fun _ _ _ => rfl)
  "Mathri.Exp2.F32.QuickInst.p0"
def p6 : CertifiedExp2f := ofPN P6.Gen.p6 0x42fa0000 (by decide) (by decide) (fun _ _ _ => rfl)
  "Mathri.Exp2.F32.QuickInst.p6"
def p16 : CertifiedExp2f := ofPN P16.Gen.p16 0x42fa0000 (by decide) (by decide) (fun _ _ _ => rfl)
  "Mathri.Exp2.F32.QuickInst.p16"
def p20 : CertifiedExp2f := ofPN P20.Gen.p20 0x42fa0000 (by decide) (by decide) (fun _ _ _ => rfl)
  "Mathri.Exp2.F32.QuickInst.p20"

end Mathri.Exp2.F32.QuickInst
