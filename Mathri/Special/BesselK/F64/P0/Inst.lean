/-
`mathri_k0_p0`, `mathri_k1_p0`, `mathri_k2_p0`, `mathri_k0e_p0` and `mathri_k1e_p0` (docs/besselk.md): binary64, within an ulp with
no axiom, with FMA and (`…NoFma`) without.
-/
module

public import Mathri.Special.BesselK.F64.Range
public import Mathri.Special.BesselK.F64.Data
public import Mathri.Exp.F64.Inst
public import Mathri.Log2.F64.Inst
import Mathri.Special.BesselK.F64.Cert

@[expose] public section

namespace Mathri.Special.BesselK.F64.P0.Inst

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Log2 Mathri.Sinh Mathri.Special.BesselK Mathri.Special.BesselK.F64 FloatLib.Floats

theorem tab0 : TabOK Data.T0 0 := ⟨Cert.rows0, Cert.far0⟩
theorem tab1 : TabOK Data.T1 1 := ⟨Cert.rows1, Cert.far1⟩
theorem tab2 : TabOK Data.T2 2 := ⟨Cert.rows2, Cert.far2⟩

/-- The program is its model, for every kernel of `exp`. -/
theorem kFn_sound {R : ℝ → ℝ} {b : Bool} {T : List (BitVec 64)} {W : L64Words} {KI : Ker64IR} {K : Ker64} {n : ℕ}
    (hE : Ker64IR.Eval KI K) (h : Spec64 R (kM b T W K n) 0) (pre name : String) : Spec64 R (kFn pre b T W KI n name).run 0 := by
  rwa [show (kFn pre b T W KI n name).run = kM b T W K n from funext (kFn_run pre b T W hE n name)]

theorem keFn_sound {R : ℝ → ℝ} {b : Bool} {T : List (BitVec 64)} {W : L64Words} {KI : Ker64IR} {K : Ker64} {n : ℕ}
    (hE : Ker64IR.Eval KI K) (h : Spec64 R (keM b T W K n) 0) (pre name : String) : Spec64 R (keFn pre b T W KI n name).run 0 := by
  rwa [show (keFn pre b T W KI n name).run = keM b T W K n from funext (keFn_run pre b T W hE n name)]

/-- `k0` within one ulp. -/
def k0_p0 : CertifiedK64 0 where
  fn := kFn "k0_p0" true Data.T0 Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) 0 "mathri_k0_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k0_p0"
  sound := kFn_sound (efKer64FIR_Eval _) (k_sound true
    (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab0) _ _

/-- `k0` within one ulp, without FMA. -/
def k0_p0NoFma : CertifiedK64 0 where
  fn := kFn "k0_p0" false Data.T0 Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) 0 "mathri_k0_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k0_p0NoFma"
  sound := kFn_sound (efnKer64IR_Eval _) (k_sound false
    (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab0) _ _

/-- `k1` within one ulp. -/
def k1_p0 : CertifiedK64 1 where
  fn := kFn "k1_p0" true Data.T1 Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) 1 "mathri_k1_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k1_p0"
  sound := kFn_sound (efKer64FIR_Eval _) (k_sound true
    (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab1) _ _

/-- `k1` within one ulp, without FMA. -/
def k1_p0NoFma : CertifiedK64 1 where
  fn := kFn "k1_p0" false Data.T1 Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) 1 "mathri_k1_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k1_p0NoFma"
  sound := kFn_sound (efnKer64IR_Eval _) (k_sound false
    (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab1) _ _

/-- `k2` within one ulp. -/
def k2_p0 : CertifiedK64 2 where
  fn := kFn "k2_p0" true Data.T2 Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) 2 "mathri_k2_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k2_p0"
  sound := kFn_sound (efKer64FIR_Eval _) (k_sound true
    (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab2) _ _

/-- `k2` within one ulp, without FMA. -/
def k2_p0NoFma : CertifiedK64 2 where
  fn := kFn "k2_p0" false Data.T2 Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) 2 "mathri_k2_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k2_p0NoFma"
  sound := kFn_sound (efnKer64IR_Eval _) (k_sound false
    (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab2) _ _

/-- `k0e` within one ulp. -/
def k0e_p0 : CertifiedKe64 0 where
  fn := keFn "k0e_p0" true Data.T0 Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) 0 "mathri_k0e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k0e_p0"
  sound := keFn_sound (efKer64FIR_Eval _) (ke_sound true
    (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab0) _ _

/-- `k0e` within one ulp, without FMA. -/
def k0e_p0NoFma : CertifiedKe64 0 where
  fn := keFn "k0e_p0" false Data.T0 Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) 0 "mathri_k0e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k0e_p0NoFma"
  sound := keFn_sound (efnKer64IR_Eval _) (ke_sound false
    (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab0) _ _

/-- `k1e` within one ulp. -/
def k1e_p0 : CertifiedKe64 1 where
  fn := keFn "k1e_p0" true Data.T1 Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) 1 "mathri_k1e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k1e_p0"
  sound := keFn_sound (efKer64FIR_Eval _) (ke_sound true
    (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab1) _ _

/-- `k1e` within one ulp, without FMA. -/
def k1e_p0NoFma : CertifiedKe64 1 where
  fn := keFn "k1e_p0" false Data.T1 Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) 1 "mathri_k1e_p0"
  p := 0
  theorem_ := "Mathri.Special.BesselK.F64.P0.Inst.k1e_p0NoFma"
  sound := keFn_sound (efnKer64IR_Eval _) (ke_sound false
    (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) Log2.F64.Inst.inst (by norm_num) tab1) _ _

end Mathri.Special.BesselK.F64.P0.Inst
