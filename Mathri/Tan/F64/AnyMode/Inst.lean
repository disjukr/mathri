/-
The binary64 `tan` outside round-to-nearest, in the caller's mode for `|x| < 2^29`: every
`mathri_tan_pN` with FMA runs `tanAnyFn` (`Mathri.AltMode64`), and `mathri_tan_cr` first tries
`tanAnyCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Tan.F64.AnyMode.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Tan.F64.P0.Gen
public import Mathri.Tan.F64.P2.Gen
public import Mathri.Tan.F64.P10.Gen
public import Mathri.Tan.F64.P27.Gen
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Tan.F64.AnyMode.Inst

open Mathri.IR Mathri.Tan Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `tanAnyFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedTan64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨tan, fun g => fun | .cr => TanSpec64CR g | .p n => TanSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofTan c, tanAnyFn T.ws name, wAnHi,
    fun m hm => tan_alt64_spec hp c.sound T_ok d1TabCR_ok name m hm, thm⟩

def p0 : AltMode64 :=
  alt P0.Gen.certified (by decide) "mathri_tan_p0_any" "Mathri.Tan.F64.AnyMode.Inst.p0"
def p2 : AltMode64 :=
  alt P2.Gen.certified (by decide) "mathri_tan_p2_any" "Mathri.Tan.F64.AnyMode.Inst.p2"
def p10 : AltMode64 :=
  alt P10.Gen.certified (by decide) "mathri_tan_p10_any" "Mathri.Tan.F64.AnyMode.Inst.p10"
def p27 : AltMode64 :=
  alt P27.Gen.certified (by decide) "mathri_tan_p27_any" "Mathri.Tan.F64.AnyMode.Inst.p27"

/-- `mathri_tan_cr` in the directed modes on `2^-27 ≤ |x| < 2^29`. -/
def altDir : AltDir64 where
  func := "tan"
  F := .mk Real.tan
  alt := tanAnyCRFn T.ws "mathri_tan_cr_any"
  lo := wAnLo
  bound := wAnHi
  anyMode := fun m _ x _ hl hc => by
    rw [tanAnyCRFn_runM, Erased.out_mk]
    exact tanAnyCR_spec T_ok d1TabCR_ok m hl hc
  theorem_ := "Mathri.Tan.F64.AnyMode.Inst.altDir"

end Mathri.Tan.F64.AnyMode.Inst
