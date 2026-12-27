/-
`Mathri.Rootn.F64.AnyMode.Inst` without FMA: what every FMA-free `_pN` of `rootn` tries outside
round-to-nearest, and what `_cr` tries first (`rootnDir`).
-/
module

public import Mathri.Rootn.F64.AnyMode.Inst
public import Mathri.Rootn.F64.NoFma

@[expose] public section

namespace Mathri.Rootn.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rootn.F64.AnyMode.Inst

/-- `mathri_rootn_cr` in the directed modes. -/
def rootnDir : TryDir :=
  rootnDirOf false "mathri_rootn_cr_nofma_any" "Mathri.Rootn.F64.AnyMode.NoFma.Inst.rootnDir"

/-- The faithful program. -/
def rootnFix : Fn2ND := rootnFixFn false T0 E256 "mathri_rootn_nofma_any"

/-- `c` after `NoFma.rootnFix` outside round-to-nearest. -/
def tryRootn (c : CertifiedRootn) (hp : 0 ≤ c.p) (thm : String) : TryMode where
  F := rootn
  onRun f g a := match a with
    | .cr => RootnSpec64CR (fun x y => f (x, y)) (fun x y => g (x, y))
    | .p n => RootnSpec64F (fun x y => f (x, y)) (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofRootn c
  alt := rootnFix
  anyMode m hm := try_spec false _ c hp m hm
  theorem_ := thm

def rootn_p0 : TryMode := tryRootn Mathri.Rootn.F64.NoFma.rootn_p0 (by decide)
  "Mathri.Rootn.F64.AnyMode.NoFma.Inst.rootn_p0"

def rootn_p12 : TryMode := tryRootn Mathri.Rootn.F64.NoFma.rootn_p12 (by decide)
  "Mathri.Rootn.F64.AnyMode.NoFma.Inst.rootn_p12"

def rootn_p25 : TryMode := tryRootn Mathri.Rootn.F64.NoFma.rootn_p25 (by decide)
  "Mathri.Rootn.F64.AnyMode.NoFma.Inst.rootn_p25"

end Mathri.Rootn.F64.AnyMode.NoFma.Inst
