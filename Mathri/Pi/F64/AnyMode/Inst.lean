/-
The binary64 `sinpi`, `cospi` and `tanpi` outside round-to-nearest, in the caller's mode for
`|x| < 2^27`: every `mathri_<func>_pN` with FMA runs `<func>AnyFn` (`Mathri.AltMode64`), and
`mathri_<func>_cr` first tries `<func>AnyCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Pi.F64.AnyMode.Prom
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Pi.Promise
public import Mathri.Pi.F64.RowInst
public import Mathri.Pi.F64.RowLowInst
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P19.Inst
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Pi.F64.AnyMode.Inst

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData

/-- The program of the caller's mode of `sinpi`, `cospi` or `tanpi`, printed as `name`. -/
def anFn : PiFn → String → Fn1D
  | .sin => sinpiAnyFn T.ws
  | .cos => cospiAnyFn T.ws
  | .tan => tanpiAnyFn T.ws

private theorem an_spec (w : PiFn) {f : Fn1D} {p : ℤ} (hp : 0 ≤ p)
    (hf : PiSpec64 w f.run (some p)) (name : String) (m : Mode) (hm : m.InC) :
    PiSpec64 w (f.runAlt64 (anFn w name) wAnPiHi m) (some p) := by
  cases w
  · exact sinpi_alt64_spec hp hf T_ok d1TabCR_ok name m hm
  · exact cospi_alt64_spec hp hf T_ok d1TabCR_ok name m hm
  · exact tanpi_alt64_spec hp hf T_ok d1TabCR_ok name m hm

/-- `c`, of accuracy `2^n` ulp, with `anFn` outside round-to-nearest. -/
def alt (c : CertifiedPi64) (n : ℕ) (h : c.p = some (n : ℤ)) (name thm : String) : AltMode64 :=
  ⟨pi64 c.which, fun g a => PiSpec64 c.which g a.opt, fun _ _ => Iff.rfl, ofPi64 c,
    anFn c.which name, wAnPiHi,
    fun m hm => by
      have hs := c.sound
      rw [h] at hs
      change PiSpec64 c.which _ (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt, h]
      exact an_spec c.which (by omega) hs name m hm,
    thm⟩

def sinpi_p0 : AltMode64 := alt RowInst.sinpi_p0 0 rfl "mathri_sinpi_p0_any"
  "Mathri.Pi.F64.AnyMode.Inst.sinpi_p0"
def sinpi_p2 : AltMode64 := alt RowLowInst.sinpi_p2 2 rfl "mathri_sinpi_p2_any"
  "Mathri.Pi.F64.AnyMode.Inst.sinpi_p2"
def sinpi_p7 : AltMode64 := alt RowLowInst.sinpi_p7 7 rfl "mathri_sinpi_p7_any"
  "Mathri.Pi.F64.AnyMode.Inst.sinpi_p7"
def sinpi_p25 : AltMode64 := alt RowLowInst.sinpi_p25 25 rfl "mathri_sinpi_p25_any"
  "Mathri.Pi.F64.AnyMode.Inst.sinpi_p25"

def cospi_p0 : AltMode64 := alt RowInst.cospi_p0 0 rfl "mathri_cospi_p0_any"
  "Mathri.Pi.F64.AnyMode.Inst.cospi_p0"
def cospi_p2 : AltMode64 := alt RowLowInst.cospi_p2 2 rfl "mathri_cospi_p2_any"
  "Mathri.Pi.F64.AnyMode.Inst.cospi_p2"
def cospi_p7 : AltMode64 := alt RowLowInst.cospi_p7 7 rfl "mathri_cospi_p7_any"
  "Mathri.Pi.F64.AnyMode.Inst.cospi_p7"
def cospi_p25 : AltMode64 := alt RowLowInst.cospi_p25 25 rfl "mathri_cospi_p25_any"
  "Mathri.Pi.F64.AnyMode.Inst.cospi_p25"

def tanpi_p0 : AltMode64 := alt RowInst.tanpi_p0 0 rfl "mathri_tanpi_p0_any"
  "Mathri.Pi.F64.AnyMode.Inst.tanpi_p0"
def tanpi_p2 : AltMode64 := alt P2.Inst.tanpi_p2 2 rfl "mathri_tanpi_p2_any"
  "Mathri.Pi.F64.AnyMode.Inst.tanpi_p2"
def tanpi_p19 : AltMode64 := alt P19.Inst.tanpi_p19 19 rfl "mathri_tanpi_p19_any"
  "Mathri.Pi.F64.AnyMode.Inst.tanpi_p19"

/-- `mathri_sinpi_cr` in the directed modes on `2^-60 ≤ |x| < 2^27`. -/
def sinpiDir : AltDir64 where
  func := "sinpi"
  F := .mk fun x => Real.sin (Real.pi * x)
  alt := sinpiAnyCRFn T.ws "mathri_sinpi_cr_any"
  lo := wAnPiTiny
  bound := wAnPiHi
  anyMode := fun m _ x _ hl hc => by
    rw [sinpiAnyCRFn_runM, Erased.out_mk]
    exact sinpiAnyCR_spec T_ok d1TabCR_ok m hl hc
  theorem_ := "Mathri.Pi.F64.AnyMode.Inst.sinpiDir"

/-- `mathri_cospi_cr` in the directed modes on `0 < |x| < 2^27`. -/
def cospiDir : AltDir64 where
  func := "cospi"
  F := .mk fun x => Real.cos (Real.pi * x)
  alt := cospiAnyCRFn T.ws "mathri_cospi_cr_any"
  lo := 1#64
  bound := wAnPiHi
  anyMode := fun m hm x _ hl hc => by
    rw [cospiAnyCRFn_runM, Erased.out_mk]
    exact cospiAnyCR_spec T_ok d1TabCR_ok hm hl hc
  theorem_ := "Mathri.Pi.F64.AnyMode.Inst.cospiDir"

/-- `mathri_tanpi_cr` in the directed modes on `2^-60 ≤ |x| < 2^27`. -/
def tanpiDir : AltDir64 where
  func := "tanpi"
  F := .mk fun x => Real.tan (Real.pi * x)
  alt := tanpiAnyCRFn T.ws "mathri_tanpi_cr_any"
  lo := wAnPiTiny
  bound := wAnPiHi
  anyMode := fun m _ x _ hl hc => by
    rw [tanpiAnyCRFn_runM, Erased.out_mk]
    exact tanpiAnyCR_spec T_ok d1TabCR_ok m hl hc
  theorem_ := "Mathri.Pi.F64.AnyMode.Inst.tanpiDir"

end Mathri.Pi.F64.AnyMode.Inst
