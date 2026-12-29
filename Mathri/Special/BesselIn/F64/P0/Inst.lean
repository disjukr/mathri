/-
`mathri_i0_p0`, `mathri_i1_p0`, `mathri_i2_p0`, `mathri_i0e_p0` and `mathri_i1e_p0` (docs/besselin.md): binary64, within an ulp with
no axiom, with FMA and (`…NoFma`) without.
-/
module

public import Mathri.Special.BesselIn.F64.Range
public import Mathri.Special.BesselIn.F64.Data
public import Mathri.Exp.F64.Inst
import Mathri.Special.BesselIn.F64.Cert

@[expose] public section

namespace Mathri.Special.BesselIn.F64.P0.Inst

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.BesselIn.F64 FloatLib.Floats

theorem tab0 : TabOK Data.T0 0 := ⟨Cert.rows0, Cert.far0⟩
theorem tab1 : TabOK Data.T1 1 := ⟨Cert.rows1, Cert.far1⟩
theorem tab2 : TabOK Data.T2 2 := ⟨Cert.rows2, Cert.far2⟩

/-- The program is its model, for every kernel of `exp`. -/
theorem iFn_sound {S : (Binary64 → Binary64) → ℤ → Prop} {b : Bool} {T : List (BitVec 64)} {KI : Ker64IR} {K : Ker64} {n : ℕ}
    (hE : Ker64IR.Eval KI K) (h : S (iF b T K n) 0) (pre name : String) : S (iFn pre b T KI n name).run 0 := by
  rwa [show (iFn pre b T KI n name).run = iF b T K n from funext (iFn_run pre b T hE n name)]

theorem ieFn_sound {S : (Binary64 → Binary64) → ℤ → Prop} {b : Bool} {T : List (BitVec 64)} {n : ℕ} (h : S (ieF b T n) 0)
    (pre name : String) : S (ieFn pre b T n name).run 0 := by
  rwa [show (ieFn pre b T n name).run = ieF b T n from funext (ieFn_run pre b T n name)]

/-- `i0` within one ulp. -/
def i0_p0 : Certified64 I0Spec64 where
  fn := iFn "i0_p0" true Data.T0 (efKer64FIR Exp.F64.Inst.E) 0 "mathri_i0_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i0_p0"
  sound := iFn_sound (S := I0Spec64) (efKer64FIR_Eval _)
    (i0_sound true (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) tab0) _ _

/-- `i0` within one ulp, without FMA. -/
def i0_p0NoFma : Certified64 I0Spec64 where
  fn := iFn "i0_p0" false Data.T0 (efnKer64IR Exp.F64.Inst.En) 0 "mathri_i0_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i0_p0NoFma"
  sound := iFn_sound (S := I0Spec64) (efnKer64IR_Eval _)
    (i0_sound false (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) tab0) _ _

/-- `i1` within one ulp. -/
def i1_p0 : Certified64 I1Spec64 where
  fn := iFn "i1_p0" true Data.T1 (efKer64FIR Exp.F64.Inst.E) 1 "mathri_i1_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i1_p0"
  sound := iFn_sound (S := I1Spec64) (efKer64FIR_Eval _)
    (i1_sound true (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) tab1) _ _

/-- `i1` within one ulp, without FMA. -/
def i1_p0NoFma : Certified64 I1Spec64 where
  fn := iFn "i1_p0" false Data.T1 (efnKer64IR Exp.F64.Inst.En) 1 "mathri_i1_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i1_p0NoFma"
  sound := iFn_sound (S := I1Spec64) (efnKer64IR_Eval _)
    (i1_sound false (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) tab1) _ _

/-- `i2` within one ulp. -/
def i2_p0 : Certified64 I2Spec64 where
  fn := iFn "i2_p0" true Data.T2 (efKer64FIR Exp.F64.Inst.E) 2 "mathri_i2_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i2_p0"
  sound := iFn_sound (S := I2Spec64) (efKer64FIR_Eval _)
    (i2_sound true (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) tab2) _ _

/-- `i2` within one ulp, without FMA. -/
def i2_p0NoFma : Certified64 I2Spec64 where
  fn := iFn "i2_p0" false Data.T2 (efnKer64IR Exp.F64.Inst.En) 2 "mathri_i2_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i2_p0NoFma"
  sound := iFn_sound (S := I2Spec64) (efnKer64IR_Eval _)
    (i2_sound false (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) tab2) _ _

/-- `i0e` within one ulp. -/
def i0e_p0 : Certified64 I0eSpec64 where
  fn := ieFn "i0e_p0" true Data.T0 0 "mathri_i0e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i0e_p0"
  sound := ieFn_sound (S := I0eSpec64) (i0e_sound true tab0) _ _

/-- `i0e` within one ulp, without FMA. -/
def i0e_p0NoFma : Certified64 I0eSpec64 where
  fn := ieFn "i0e_p0" false Data.T0 0 "mathri_i0e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i0e_p0NoFma"
  sound := ieFn_sound (S := I0eSpec64) (i0e_sound false tab0) _ _

/-- `i1e` within one ulp. -/
def i1e_p0 : Certified64 I1eSpec64 where
  fn := ieFn "i1e_p0" true Data.T1 1 "mathri_i1e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i1e_p0"
  sound := ieFn_sound (S := I1eSpec64) (i1e_sound true tab1) _ _

/-- `i1e` within one ulp, without FMA. -/
def i1e_p0NoFma : Certified64 I1eSpec64 where
  fn := ieFn "i1e_p0" false Data.T1 1 "mathri_i1e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselIn.F64.P0.Inst.i1e_p0NoFma"
  sound := ieFn_sound (S := I1eSpec64) (i1e_sound false tab1) _ _

end Mathri.Special.BesselIn.F64.P0.Inst
