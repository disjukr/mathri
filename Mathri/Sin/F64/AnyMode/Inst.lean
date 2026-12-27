/-
The binary64 `sin` outside round-to-nearest, in the caller's mode for `|x| < 2^29`: every `mathri_sin_pN`
with FMA runs `anFn` (`Mathri.AltMode64`), and `mathri_sin_cr` first tries `anCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.F64.P0.Gen
public import Mathri.Sin.F64.P2.Gen
public import Mathri.Sin.F64.P9.Gen
public import Mathri.Sin.F64.P26.Gen
public import Mathri.Sin.F64.P29.GenF32
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Sin.F64.AnyMode.Inst

open Mathri.IR Mathri.Sin Mathri.Sin.F64.TableData

/-- `c` with `anFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedSin64) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨sin, fun g => fun | .cr => SinSpec64CR g | .p n => SinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofSin c, anFn T.ws false name, wAnHi,
    fun m hm => sin_alt64_spec hp c.sound T_ok d1TabCR_ok name m hm, thm⟩

def p0 : AltMode64 := alt P0.Gen.certified (by decide) "mathri_sin_p0_any" "Mathri.Sin.F64.AnyMode.Inst.p0"
def p2 : AltMode64 := alt P2.Gen.certified (by decide) "mathri_sin_p2_any" "Mathri.Sin.F64.AnyMode.Inst.p2"
def p9 : AltMode64 := alt P9.Gen.certified (by decide) "mathri_sin_p9_any" "Mathri.Sin.F64.AnyMode.Inst.p9"
def p26 : AltMode64 :=
  alt P26.Gen.certified (by decide) "mathri_sin_p26_any" "Mathri.Sin.F64.AnyMode.Inst.p26"
def p29 : AltMode64 :=
  alt P29.GenF32.certified (by decide) "mathri_sin_p29_f32_any" "Mathri.Sin.F64.AnyMode.Inst.p29"

/-- `mathri_sin_cr` in the directed modes on `2^-27 ≤ |x| < 2^29`. -/
def altDir : AltDir64 where
  func := "sin"
  F := .mk Real.sin
  alt := anCRFn T.ws false "mathri_sin_cr_any"
  lo := wAnLo
  bound := wAnHi
  anyMode := fun m _ x _ hl hc => by
    rw [anCRFn_runM, Erased.out_mk]
    exact anSin_cr T_ok d1TabCR_ok m hl hc
  theorem_ := "Mathri.Sin.F64.AnyMode.Inst.altDir"

end Mathri.Sin.F64.AnyMode.Inst
