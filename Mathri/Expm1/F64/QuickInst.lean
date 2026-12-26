/-
The programs of the binary64 `expm1` with the trivial results in front of their slow paths
(`Mathri.Expm1.expm1Quick`). Their fast paths start above `2^-55` and are as they were.
-/
module

public import Mathri.Expm1.F64.Trivial
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Expm1.F64.P9.Gen
public import Mathri.Expm1.F64.CR.Gen

@[expose] public section

namespace Mathri.Expm1.F64.QuickInst

open Mathri.IR

/-- A `pN` with the trivial results. -/
def ofPN (c : CertifiedExpm1) (hp : 0 ≤ c.p) (thm : String) : CertifiedExpm1 :=
  ⟨c.fn.quick expm1Quick, c.p, thm, expm1Quick_sound (c.fn.quick_or _ _) (a := .p c.p) hp c.sound⟩

def p9 : CertifiedExpm1 := ofPN P9.Gen.certified (by decide) "Mathri.Expm1.F64.QuickInst.p9"
def p9NoFma : CertifiedExpm1 := ofPN P9.Gen.noFma (by decide) "Mathri.Expm1.F64.QuickInst.p9NoFma"
def p0 : CertifiedExpm1 := ofPN P0.Gen.certified (by decide) "Mathri.Expm1.F64.QuickInst.p0"
def p0NoFma : CertifiedExpm1 := ofPN P0.Gen.noFma (by decide) "Mathri.Expm1.F64.QuickInst.p0NoFma"

/-- `c` with the trivial results, correctly rounded as it is; `thm` names the theorem. -/
def ofCR (c : CertifiedExpm1CR) (thm : String) : CertifiedExpm1CR :=
  ⟨c.fn.quick expm1Quick, thm, expm1Quick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def cr : CertifiedExpm1CR := ofCR CR.Gen.certified "Mathri.Expm1.F64.QuickInst.cr"
def crNoFma : CertifiedExpm1CR := ofCR CR.Gen.noFma "Mathri.Expm1.F64.QuickInst.crNoFma"

end Mathri.Expm1.F64.QuickInst
