/-
The binary64 `cos` outside round-to-nearest, in the caller's mode for `|x| < 2^29`: every `mathri_cos_pN`
with FMA runs `anFn` (`Mathri.AltMode64`), and `mathri_cos_cr` first tries `anCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Cos.F64.AnyMode.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Cos.F64.P0.Gen
public import Mathri.Cos.F64.P2.Gen
public import Mathri.Cos.F64.P9.Gen
public import Mathri.Cos.F64.P26.Gen
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Cos.F64.AnyMode.Inst

open Mathri.IR Mathri.Sin Mathri.Cos Mathri.Sin.F64.TableData

/-- `c` with `anFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedCos64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨cos, fun g => fun | .cr => CosSpec64CR g | .p n => CosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofCos c, anFn T.ws true name, wAnHi,
    fun m hm => cos_alt64_spec hp c.sound T_ok d1TabCR_ok name m hm, thm⟩

def p0 : AltMode64 := alt P0.Gen.certified (by decide) "mathri_cos_p0_any" "Mathri.Cos.F64.AnyMode.Inst.p0"
def p2 : AltMode64 := alt P2.Gen.certified (by decide) "mathri_cos_p2_any" "Mathri.Cos.F64.AnyMode.Inst.p2"
def p9 : AltMode64 := alt P9.Gen.certified (by decide) "mathri_cos_p9_any" "Mathri.Cos.F64.AnyMode.Inst.p9"
def p26 : AltMode64 :=
  alt P26.Gen.certified (by decide) "mathri_cos_p26_any" "Mathri.Cos.F64.AnyMode.Inst.p26"

/-- `mathri_cos_cr` in the directed modes on `2^-27 ≤ |x| < 2^29`. -/
def altDir : AltDir64 where
  func := "cos"
  F := .mk Real.cos
  alt := anCRFn T.ws true "mathri_cos_cr_any"
  lo := wAnLo
  bound := wAnHi
  anyMode := fun m _ x _ hl hc => by
    rw [anCRFn_runM, Erased.out_mk]
    exact anCos_cr T_ok d1TabCR_ok m hl hc
  theorem_ := "Mathri.Cos.F64.AnyMode.Inst.altDir"

end Mathri.Cos.F64.AnyMode.Inst
