/-
The binary64 `sinpi`, `cospi` and `tanpi` without FMA outside round-to-nearest, in the caller's mode:
every `mathri_<func>_pN` runs `<func>NfFn` (`Mathri.AltMode64`), `mathri_<func>_in` the interval version
`piInNfFn` (`<func>In`), and `mathri_<func>_cr` first tries `<func>NfCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Prom
public import Mathri.Pi.F64.AnyMode.NoFma.In
import Mathri.Pi.F64.IN.Inst
import Mathri.Tan.F64.TableRot
public import Mathri.Promise.AnyModeIn
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Pi.Promise
public import Mathri.Pi.F64.Inst
public import Mathri.Pi.F64.NoFma.Inst
public import Mathri.Pi.F64.NoFma.RowInst
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P3.Inst
public import Mathri.Pi.F64.P19.Inst
public import Mathri.Pi.F64.P26.Inst
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Pi.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData Mathri.F64 Mathri.TMD Mathri.Pi.F64.IN.Inst
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The FMA-free program of the caller's mode of `sinpi`, `cospi` or `tanpi`, printed as `name`. -/
def anFn : PiFn → String → Fn1D
  | .sin => sinpiNfFn T.ws
  | .cos => cospiNfFn T.ws
  | .tan => tanpiNfFn T.ws

private theorem an_spec (w : PiFn) {f : Fn1D} {p : ℤ} (hp : 0 ≤ p)
    (hf : PiSpec64 w f.run (some p)) (name : String) (m : Mode) (hm : m.InC) :
    PiSpec64 w (f.runAlt64 (anFn w name) wAnInf m) (some p) := by
  cases w
  · exact sinpiNf_alt64_spec hp hf T_ok d1TabCR_ok name m hm
  · exact cospiNf_alt64_spec hp hf T_ok d1TabCR_ok name m hm
  · exact tanpiNf_alt64_spec hp hf T_ok d1TabCR_ok name m hm

/-- `c`, of accuracy `2^n` ulp, with `anFn` outside round-to-nearest. -/
def alt (c : CertifiedPi64) (n : ℕ) (h : c.p = some (n : ℤ)) (name thm : String) : AltMode64 :=
  ⟨pi64 c.which, fun g a => PiSpec64 c.which g a.opt, fun _ _ => Iff.rfl, ofPi64 c,
    anFn c.which name, wAnInf,
    fun m hm => by
      have hs := c.sound
      rw [h] at hs
      change PiSpec64 c.which _ (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt, h]
      exact an_spec c.which (by omega) hs name m hm,
    thm⟩

def sinpi_p0 : AltMode64 := alt Pi.F64.NoFma.RowInst.sinpi_p0 0 rfl "mathri_sinpi_p0_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpi_p0"
def sinpi_p2 : AltMode64 := alt Pi.F64.P2.Inst.sinpi_p2NoFma 2 rfl "mathri_sinpi_p2_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpi_p2"
def sinpi_p3 : AltMode64 := alt Pi.F64.P3.Inst.sinpi_p3NoFma 3 rfl "mathri_sinpi_p3_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpi_p3"
def sinpi_p26 : AltMode64 := alt Pi.F64.P26.Inst.sinpi_p26NoFma 26 rfl "mathri_sinpi_p26_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpi_p26"

def cospi_p0 : AltMode64 := alt Pi.F64.NoFma.RowInst.cospi_p0 0 rfl "mathri_cospi_p0_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospi_p0"
def cospi_p2 : AltMode64 := alt Pi.F64.P2.Inst.cospi_p2NoFma 2 rfl "mathri_cospi_p2_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospi_p2"
def cospi_p3 : AltMode64 := alt Pi.F64.P3.Inst.cospi_p3NoFma 3 rfl "mathri_cospi_p3_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospi_p3"
def cospi_p9 : AltMode64 := alt Pi.F64.NoFma.Inst.cospi_p9 9 rfl "mathri_cospi_p9_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospi_p9"
def cospi_p26 : AltMode64 := alt Pi.F64.P26.Inst.cospi_p26NoFma 26 rfl "mathri_cospi_p26_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospi_p26"
/-- The table program of `cospi` within `2^26` ulp (the x86 ladder's). -/
def cospi_p26t : AltMode64 := alt Pi.F64.NoFma.Inst.cospi_p26 26 rfl "mathri_cospi_p26t_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospi_p26t"

def tanpi_p0 : AltMode64 := alt Pi.F64.Inst.tanpi_p0NoFma 0 rfl "mathri_tanpi_p0_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.tanpi_p0"
def tanpi_p2 : AltMode64 := alt Pi.F64.P2.Inst.tanpi_p2NoFma 2 rfl "mathri_tanpi_p2_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.tanpi_p2"
def tanpi_p19 : AltMode64 := alt Pi.F64.P19.Inst.tanpi_p19NoFma 19 rfl "mathri_tanpi_p19_any"
  "Mathri.Pi.F64.AnyMode.NoFma.Inst.tanpi_p19"

/-- `sinpiSpecial` is what the promise of `sinpi` states. -/
theorem sinpiSpecial_sound {f : Binary64 → Binary64} {p : Option ℤ} (hf : SinPiSpec64 f p)
    {x z : Binary64} (hx : Fin64 x) (h : sinpiSpecial x = some z) : f x = z := by
  unfold sinpiSpecial at h
  split at h
  next q e =>
    split_ifs at h with d
    have v : val x = q.num := by
      have vx := ExecFloat.Binary.toReal_of_toRat?_eq_some e
      change val x = (q : ℝ) at vx
      rw [vx]
      exact_mod_cast (Rat.den_eq_one_iff q).1 d |>.symm
    rw [← Option.some.inj h, ← hf.2.1 x hx _ v, ExecFloat.Binary.ofNatBits_toNatBits]
  next => cases h

/-- `tanpiSpecial` is what the promise of `tanpi` states. -/
theorem tanpiSpecial_sound {f : Binary64 → Binary64} {p : Option ℤ} (hf : TanPiSpec64 f p)
    {x z : Binary64} (hx : Fin64 x) (h : tanpiSpecial x = some z) : f x = z := by
  unfold tanpiSpecial at h
  split at h
  next q e =>
    have vx := ExecFloat.Binary.toReal_of_toRat?_eq_some e
    change val x = (q : ℝ) at vx
    split_ifs at h with d
    have v : val x = q.num := by
      rw [vx]; exact_mod_cast (Rat.den_eq_one_iff q).1 d |>.symm
    rw [← Option.some.inj h, ← hf.2.1 x hx _ v, ExecFloat.Binary.ofNatBits_toNatBits]
  next => cases h

/-- `mathri_sinpi_cr` without FMA in the directed modes on `2^-1022 ≤ |x| < 2^1024`. -/
def sinpiDir : AltDir64 where
  func := "sinpi"
  F := .mk fun x => Real.sin (Real.pi * x)
  alt := sinpiNfCRFn T.ws "mathri_sinpi_cr_any"
  lo := wPiNfLo
  bound := wAnInf
  special := sinpiSpecial
  anyMode := fun m _ x hx hl _ => by
    rw [sinpiNfCRFn_runM, Erased.out_mk]
    exact (sinpiNfCR_spec T_ok d1TabCR_ok hx hl).imp_right AltDirOK.of
  theorem_ := "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpiDir"

/-- `mathri_cospi_cr` without FMA in the directed modes on every finite `x`. -/
def cospiDir : AltDir64 where
  func := "cospi"
  F := .mk fun x => Real.cos (Real.pi * x)
  alt := cospiNfCRFn T.ws "mathri_cospi_cr_any"
  lo := 0#64
  bound := wAnInf
  anyMode := fun m hm x hx _ _ => by
    rw [cospiNfCRFn_runM, Erased.out_mk]
    exact cospiNfCR_spec T_ok d1TabCR_ok hm hx
  theorem_ := "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospiDir"

/-- `mathri_tanpi_cr` without FMA in the directed modes on `2^-1022 ≤ |x| < 2^1024`. -/
def tanpiDir : AltDir64 where
  func := "tanpi"
  F := .mk fun x => Real.tan (Real.pi * x)
  alt := tanpiNfCRFn T.ws "mathri_tanpi_cr_any"
  lo := wPiNfLo
  bound := wAnInf
  special := tanpiSpecial
  anyMode := fun m hm x hx hl _ => by
    rw [tanpiNfCRFn_runM, Erased.out_mk]
    exact (tanpiNfCR_spec T_ok d1TabCR_ok hm hx hl).imp_right AltDirOK.of
  theorem_ := "Mathri.Pi.F64.AnyMode.NoFma.Inst.tanpiDir"

set_option compiler.extract_closed false in
/-- The program of `mathri_sinpi_in` without FMA. -/
def sinpiInFn : Fn1DI := piInNfFn T.ws .sin wAnE
  "sinpi_in: the two neighboring doubles around sin(pi x), the lower one first. The float \
      operations may round in any mode." "mathri_sinpi_in"

theorem sinpiInFn_spec (m : Mode) : PiSpec64In .sin (sinpiInFn.runM m) := by
  have S := (inFn_spec kerZ_ok false "mathri_sinpi_in")
  have e : (inFn T.ws false "mathri_sinpi_in").run = inFG .sin (inMainG .sin (inRest T.ws false)) (inTiny .sin) :=
    funext (inIRG_run .sin (inRestIR_ok T.ws false) _)
  have key : ∀ x, sinpiInFn.runM m x = (inFn T.ws false "mathri_sinpi_in").run x ∨
      (Fin64 x ∧ ¬ pifSpecial .sin (val x) ∧
        EnclX (sinpiInFn.runM m x).1 (sinpiInFn.runM m x).2 (pifR .sin (val x))) := fun x => by
    rw [e]
    exact piInNfM_cases T .sin wAnE _ "mathri_sinpi_in" m (inRest T.ws false)
      (fun hx hlo hne => piNfHL_near_sin T_ok d1TabCR_ok m hx hlo hne) x
  obtain ⟨h1, h2, h3⟩ := S
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact h1 x hx hn
    · exact h
  · rcases key x with h | ⟨-, s, -⟩
    · rw [h]; exact h2 x hx n hn
    · exact absurd ⟨n, hn⟩ s
  · rcases key x with h | ⟨f, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd f hx

/-- `mathri_sinpi_in` without FMA in every rounding mode. -/
def sinpiIn : AnyModeIn where
  F := pi64In .sin
  onRun f := PiSpec64In .sin f
  promise_iff f := by
    show PiSpec64In .sin f.run ↔ PiSpec64In .sin (f.runM .nearest)
    rw [f.runM_nearest]
  fn := sinpiInFn
  implThm := "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpiInFn_spec"
  anyMode := sinpiInFn_spec
  theorem_ := "Mathri.Pi.F64.AnyMode.NoFma.Inst.sinpiInFn_spec"

set_option compiler.extract_closed false in
/-- The program of `mathri_cospi_in` without FMA. -/
def cospiInFn : Fn1DI := piInNfFn T.ws .cos wAnE
  "cospi_in: the two neighboring doubles around cos(pi x), the lower one first. The float \
      operations may round in any mode." "mathri_cospi_in"

theorem cospiInFn_spec (m : Mode) : PiSpec64In .cos (cospiInFn.runM m) := by
  have S := (inFn_spec kerZ_ok true "mathri_cospi_in")
  have e : (inFn T.ws true "mathri_cospi_in").run = inFG .cos (inMainG .cos (inRest T.ws true)) (inTiny .cos) :=
    funext (inIRG_run .cos (inRestIR_ok T.ws true) _)
  have key : ∀ x, cospiInFn.runM m x = (inFn T.ws true "mathri_cospi_in").run x ∨
      (Fin64 x ∧ ¬ pifSpecial .cos (val x) ∧
        EnclX (cospiInFn.runM m x).1 (cospiInFn.runM m x).2 (pifR .cos (val x))) := fun x => by
    rw [e]
    exact piInNfM_cases T .cos wAnE _ "mathri_cospi_in" m (inRest T.ws true)
      (fun hx hlo hne => piNfHL_near_cos T_ok d1TabCR_ok m hx hlo hne) x
  obtain ⟨h1, h2, h3⟩ := S
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact h1 x hx hn
    · exact h
  · rcases key x with h | ⟨-, s, -⟩
    · rw [h]; exact h2 x hx n hn
    · exact absurd ⟨n, hn⟩ s
  · rcases key x with h | ⟨f, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd f hx

/-- `mathri_cospi_in` without FMA in every rounding mode. -/
def cospiIn : AnyModeIn where
  F := pi64In .cos
  onRun f := PiSpec64In .cos f
  promise_iff f := by
    show PiSpec64In .cos f.run ↔ PiSpec64In .cos (f.runM .nearest)
    rw [f.runM_nearest]
  fn := cospiInFn
  implThm := "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospiInFn_spec"
  anyMode := cospiInFn_spec
  theorem_ := "Mathri.Pi.F64.AnyMode.NoFma.Inst.cospiInFn_spec"

set_option compiler.extract_closed false in
/-- The program of `mathri_tanpi_in` without FMA. -/
def tanpiInFn : Fn1DI := piInNfFn T.ws .tan Mathri.Tan.wTanE
  "tanpi_in: the two neighboring doubles around tan(pi x), the lower one first. The float \
      operations may round in any mode." "mathri_tanpi_in"

theorem tanpiInFn_spec (m : Mode) : PiSpec64In .tan (tanpiInFn.runM m) := by
  have S := (inTanFn_spec Mathri.Tan.T_rot kerP_ok "mathri_tanpi_in")
  have e : (inTanFn T.ws "mathri_tanpi_in").run = inFG .tan (inMainG .tan (inTanRest T.ws)) (inTiny .tan) :=
    funext (inIRG_run .tan (inTanRestIR_ok Mathri.Tan.T_rot) _)
  have key : ∀ x, tanpiInFn.runM m x = (inTanFn T.ws "mathri_tanpi_in").run x ∨
      (Fin64 x ∧ ¬ pifSpecial .tan (val x) ∧
        EnclX (tanpiInFn.runM m x).1 (tanpiInFn.runM m x).2 (pifR .tan (val x))) := fun x => by
    rw [e]
    exact piInNfM_cases T .tan Mathri.Tan.wTanE _ "mathri_tanpi_in" m (inTanRest T.ws)
      (fun hx hlo hne => piNfHL_near_tan T_ok d1TabCR_ok m hx hlo hne) x
  obtain ⟨h1, h2, h3, h4⟩ := S
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact h1 x hx hn
    · exact h
  · rcases key x with h | ⟨-, s, -⟩
    · rw [h]; exact h2 x hx n hn
    · exact absurd ⟨2 * n, by rw [hn]; push_cast; ring⟩ s
  · rcases key x with h | ⟨-, s, -⟩
    · rw [h]; exact h3 x hx n hn
    · exact absurd ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩ s
  · rcases key x with h | ⟨f, -, -⟩
    · rw [h]; exact h4 x hx
    · exact absurd f hx

/-- `mathri_tanpi_in` without FMA in every rounding mode. -/
def tanpiIn : AnyModeIn where
  F := pi64In .tan
  onRun f := PiSpec64In .tan f
  promise_iff f := by
    show PiSpec64In .tan f.run ↔ PiSpec64In .tan (f.runM .nearest)
    rw [f.runM_nearest]
  fn := tanpiInFn
  implThm := "Mathri.Pi.F64.AnyMode.NoFma.Inst.tanpiInFn_spec"
  anyMode := tanpiInFn_spec
  theorem_ := "Mathri.Pi.F64.AnyMode.NoFma.Inst.tanpiInFn_spec"

end Mathri.Pi.F64.AnyMode.NoFma.Inst
