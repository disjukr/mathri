/-
The programs of the binary64 `cosh`, `sinh` and `tanh` with the trivial results in front of their slow paths
(`Mathri.Sinh.coshQuick`, `sinhQuick`, `tanhQuick`). Where the fast path takes the small `x` too, it now starts
at the small bound of the trivial results; where it starts above it, it stays as it was.
-/
module

public import Mathri.Sinh.F64.Quick
public import Mathri.Sinh.F64.P2.Inst
public import Mathri.Sinh.F64.P2.NoFma
public import Mathri.Sinh.F64.P5.GenCosh
public import Mathri.Sinh.F64.P5.GenSinh
public import Mathri.Sinh.F64.P0.GenCosh
public import Mathri.Sinh.F64.P0.GenSinh
public import Mathri.Sinh.F64.P0.GenTanhTab
public import Mathri.Sinh.F64.P2.GenTanhTab
public import Mathri.Sinh.F64.P0.NoFma.GenCosh
public import Mathri.Sinh.F64.P0.NoFma.GenSinh
public import Mathri.Sinh.F64.P0.NoFma.GenTanh
public import Mathri.Sinh.F64.CR.GenCosh
public import Mathri.Sinh.F64.CR.GenSinh
public import Mathri.Sinh.F64.CR.GenTanh
public import Mathri.Sinh.F64.CR.NoFma.GenCosh
public import Mathri.Sinh.F64.CR.NoFma.GenSinh
public import Mathri.Sinh.F64.CR.NoFma.GenTanh

@[expose] public section

namespace Mathri.Sinh.F64.QuickInst

open Mathri.IR

/-! ## `cosh` -/

/-- A `pN` of `cosh` whose fast path is `|x|` below the word `H`: it starts at `2^-54`. -/
def ofCoshPN (c : CertifiedCosh) (H : ℕ) (hp : 0 ≤ c.p) (hH : wCoshTinyQ < H ∧ H < 2 ^ 63)
    (ht : ∀ m pool (x : FloatLib.Floats.Binary64),
      c.fn.body.testM m pool (.cons x .nil) = some ((F64.smallE H).evalM m pool (.cons x .nil)))
    (thm : String) : CertifiedCosh :=
  ⟨c.fn.quickAt (F64.rangeE wCoshTinyQ H) coshQuick, c.p, thm,
    coshQuick_sound (F64.quickAt_or c.fn _ hH.1 hH.2 (by decide) (by decide) ht) (a := .p c.p) hp c.sound⟩

def coshP5 : CertifiedCosh := ofCoshPN P5.GenCosh.certified 0x4044000000000000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Sinh.F64.QuickInst.coshP5"
def coshP2 : CertifiedCosh := ofCoshPN P2.Inst.cosh_p2 0x403a000000000000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Sinh.F64.QuickInst.coshP2"
def coshP0 : CertifiedCosh := ofCoshPN P0.GenCosh.certified 0x4083600000000000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Sinh.F64.QuickInst.coshP0"
def coshP2NoFma : CertifiedCosh := ofCoshPN P2.NoFma.cosh_p2NoFma 0x403a000000000000 (by decide) (by decide)
  (fun _ _ _ => rfl) "Mathri.Sinh.F64.QuickInst.coshP2NoFma"
def coshP0NoFma : CertifiedCosh := ofCoshPN P0.NoFma.GenCosh.certified 0x4083600000000000 (by decide)
  (by decide) (fun _ _ _ => rfl) "Mathri.Sinh.F64.QuickInst.coshP0NoFma"

/-- `c` with the trivial results, correctly rounded as it is; `thm` names the theorem. -/
def ofCoshCR (c : CertifiedCoshCR) (thm : String) : CertifiedCoshCR :=
  ⟨c.fn.quick coshQuick, thm, coshQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def coshCR : CertifiedCoshCR := ofCoshCR CR.GenCosh.certified "Mathri.Sinh.F64.QuickInst.coshCR"
def coshCRNoFma : CertifiedCoshCR :=
  ofCoshCR CR.NoFma.GenCosh.certified "Mathri.Sinh.F64.QuickInst.coshCRNoFma"

/-! ## `sinh` -/

/-- A `pN` of `sinh` with the trivial results: its fast path, from above `2^-26`, is as it was. -/
def ofSinhPN (c : CertifiedSinh) (hp : 0 ≤ c.p) (thm : String) : CertifiedSinh :=
  ⟨c.fn.quick sinhQuick, c.p, thm,
    sinhQuick_sound (c.fn.quick_or _ _) (a := .p c.p) hp c.sound⟩

def sinhP5 : CertifiedSinh := ofSinhPN P5.GenSinh.certified (by decide) "Mathri.Sinh.F64.QuickInst.sinhP5"
def sinhP0 : CertifiedSinh := ofSinhPN P0.GenSinh.certified (by decide) "Mathri.Sinh.F64.QuickInst.sinhP0"
def sinhP0NoFma : CertifiedSinh :=
  ofSinhPN P0.NoFma.GenSinh.certified (by decide) "Mathri.Sinh.F64.QuickInst.sinhP0NoFma"

def ofSinhCR (c : CertifiedSinhCR) (thm : String) : CertifiedSinhCR :=
  ⟨c.fn.quick sinhQuick, thm, sinhQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def sinhCR : CertifiedSinhCR := ofSinhCR CR.GenSinh.certified "Mathri.Sinh.F64.QuickInst.sinhCR"
def sinhCRNoFma : CertifiedSinhCR :=
  ofSinhCR CR.NoFma.GenSinh.certified "Mathri.Sinh.F64.QuickInst.sinhCRNoFma"

/-! ## `tanh` -/

def ofTanhPN (c : CertifiedTanh) (hp : 0 ≤ c.p) (thm : String) : CertifiedTanh :=
  ⟨c.fn.quick tanhQuick, c.p, thm,
    tanhQuick_sound (c.fn.quick_or _ _) (a := .p c.p) hp c.sound⟩

def tanhP2 : CertifiedTanh :=
  ofTanhPN P2.GenTanhTab.certified (by decide) "Mathri.Sinh.F64.QuickInst.tanhP2"
def tanhP0 : CertifiedTanh :=
  ofTanhPN P0.GenTanhTab.certified (by decide) "Mathri.Sinh.F64.QuickInst.tanhP0"
def tanhP0NoFma : CertifiedTanh :=
  ofTanhPN P0.NoFma.GenTanh.certified (by decide) "Mathri.Sinh.F64.QuickInst.tanhP0NoFma"

def ofTanhCR (c : CertifiedTanhCR) (thm : String) : CertifiedTanhCR :=
  ⟨c.fn.quick tanhQuick, thm, tanhQuick_sound (c.fn.quick_or _ _) (a := .cr) trivial c.sound⟩

def tanhCR : CertifiedTanhCR := ofTanhCR CR.GenTanh.certified "Mathri.Sinh.F64.QuickInst.tanhCR"
def tanhCRNoFma : CertifiedTanhCR :=
  ofTanhCR CR.NoFma.GenTanh.certified "Mathri.Sinh.F64.QuickInst.tanhCRNoFma"

end Mathri.Sinh.F64.QuickInst
