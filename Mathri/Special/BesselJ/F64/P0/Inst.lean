/-
`j0`, `j1`, `y0` and `y1` in binary64 within one ulp, with FMA and without: the promises.
-/
module

public import Mathri.Special.BesselJ.F64.Fn
public import Mathri.Special.BesselJ.F64.Spec
public import Mathri.Special.BesselJ.F64.Data
public import Mathri.Special.BesselJ.F64.FarData
public import Mathri.Special.BesselJ.F64.ColdData
public import Mathri.Log2.F64.Data
import Mathri.Special.BesselJ.F64.Range
import Mathri.Special.BesselJ.F64.RangeY
import Mathri.Special.BesselJ.F64.FarAsy
import Mathri.Special.BesselJ.F64.ColdAsy
import Mathri.Special.BesselJ.F64.Cert.RowJ0
import Mathri.Special.BesselJ.F64.Cert.RowJ00
import Mathri.Special.BesselJ.F64.Cert.RowJ1
import Mathri.Special.BesselJ.F64.Cert.RowJ10
import Mathri.Special.BesselJ.F64.Cert.RowY0
import Mathri.Special.BesselJ.F64.Cert.RowY1
import Mathri.Log2.F64.Inst
import Mathri.Special.BesselK.F64.Low

@[expose] public section

namespace Mathri.Special.BesselJ.F64.P0.Inst

open Mathri.IR Mathri.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The phase and the modulus of the order 0, and of the order 1. -/
def far0N : FarN := ⟨0x3fe9884533d43651, 0xbc8cbc0d30ebfd15, FarData.c00, FarData.cl0, FarData.ph0, FarData.bt0⟩
def far1N : FarN := ⟨0x3fe9884533d43651, 0xbc8cbc0d30ebfd15, FarData.c01, FarData.cl1, FarData.ph1, FarData.bt1⟩

/-- What the functions have of their own. -/
def dJ0 : Dt := ⟨"j0_p0", "j0_rows", Data.J0T, "bessel0", far0N, ColdData.c0, 32⟩
def dJ1 : Dt := ⟨"j1_p0", "j1_rows", Data.J1T, "bessel1", far1N, ColdData.c1, 224⟩
def dY0 : Dt := ⟨"y0_p0", "y0_rows", Data.Y0T, "bessel0", far0N, ColdData.c0, 224⟩
def dY1 : Dt := ⟨"y1_p0", "y1_rows", Data.Y1T, "bessel1", far1N, ColdData.c1, 160⟩

private theorem lens : dJ0.T.length = 2048 ∧ dJ1.T.length = 2048 ∧ dY0.T.length = 2048 ∧ dY1.T.length = 2048 := by decide +kernel

private theorem farJ0 : FarOK (jR 0) dJ0 := fun b a fa h => by
  unfold farR
  split_ifs with hk
  · exact j0_cold b fa h hk
  · exact j0_far b fa h hk

private theorem farJ1 : FarOK (jR 1) dJ1 := fun b a fa h => by
  unfold farR
  split_ifs with hk
  · exact j1_cold b fa h hk
  · exact j1_far b fa h hk

private theorem farY0 : FarOK (yR 0) dY0 := fun b a fa h => by
  unfold farR
  split_ifs with hk
  · exact y0_cold b fa h hk
  · exact y0_far b fa h hk

private theorem farY1 : FarOK (yR 1) dY1 := fun b a fa h => by
  unfold farR
  split_ifs with hk
  · exact y1_cold b fa h hk
  · exact y1_far b fa h hk

/-- A positive binary64 is at least `2^-1074`. -/
private theorem ge_min {a : Binary64} (fa : Fin64 a) (h : 0 < val a) : 1 / 2 ^ 1074 ≤ val a := by
  rw [show (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact BesselK.F64.val_min fa h

private theorem rowsJ0 : RowsJ 0 dJ0.T := ⟨Cert.RowJ0.ok, fun f _ fa h0 h1 _ =>
  chk0_ok Cert.RowJ00.r0 f fa h0 h1 (h0.eq_or_lt.imp (fun h => ⟨rfl, h.symm⟩) (ge_min fa))⟩

private theorem rowsJ1 : RowsJ 1 dJ1.T := ⟨Cert.RowJ1.ok, fun f _ fa h0 h1 h =>
  chk0_ok Cert.RowJ10.r0 f fa h0 h1 (.inr (h.resolve_left one_ne_zero))⟩

private theorem rowsY0 : RowsY 0 dY0.T := fun i => Cert.RowY0.ok i i.zero_le
private theorem rowsY1 : RowsY 1 dY1.T := fun i => Cert.RowY1.ok i i.zero_le

private theorem j0_at0 : ∀ b, jA b dJ0 0#64 (Expint.F64.ofW 0#64) = one64 := by decide +kernel

theorem jFn_sound (b : Bool) {n : ℕ} {D : Dt} (hT : D.T.length = 2048) (ho : D.off < 256) (h : JSpec64 n (jM b n D) 0) (name : String) :
    JSpec64 n (jFn b n D name).run 0 := by
  rwa [show (jFn b n D name).run = jM b n D from funext (jFn_run b n D hT ho name)]

theorem yFn_sound (b : Bool) {W : Log2.L64Words} {n : ℕ} {D : Dt} (hT : D.T.length = 2048) (ho : D.off < 256) (h : YSpec64 n (yM b W n D) 0) (name : String) :
    YSpec64 n (yFn b W n D name).run 0 := by
  rwa [show (yFn b W n D name).run = yM b W n D from funext (yFn_run b W n D hT ho name)]

theorem j0_sound (b : Bool) (name : String) : JSpec64 0 (jFn b 0 dJ0 name).run 0 :=
  jFn_sound b lens.1 (by decide) (j_sound b (by norm_num) rowsJ0 farJ0 fun _ => j0_at0 b) name
theorem j1_sound (b : Bool) (name : String) : JSpec64 1 (jFn b 1 dJ1 name).run 0 :=
  jFn_sound b lens.2.1 (by decide) (j_sound b le_rfl rowsJ1 farJ1 fun h => absurd h one_ne_zero) name
theorem y0_sound (b : Bool) (name : String) : YSpec64 0 (yFn b Log2.F64.Data.W 0 dY0 name).run 0 :=
  yFn_sound b lens.2.2.1 (by decide) (y_sound b Log2.F64.Inst.inst (by norm_num) rowsY0 farY0) name
theorem y1_sound (b : Bool) (name : String) : YSpec64 1 (yFn b Log2.F64.Data.W 1 dY1 name).run 0 :=
  yFn_sound b lens.2.2.2 (by decide) (y_sound b Log2.F64.Inst.inst le_rfl rowsY1 farY1) name

/-- `j0` within one ulp. -/
def j0_p0 : CertifiedJ 0 := ⟨jFn true 0 dJ0 "mathri_j0_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.j0_p0", j0_sound true _⟩

/-- `j0` within one ulp, without FMA. -/
def j0_p0NoFma : CertifiedJ 0 := ⟨jFn false 0 dJ0 "mathri_j0_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.j0_p0NoFma", j0_sound false _⟩

/-- `j1` within one ulp. -/
def j1_p0 : CertifiedJ 1 := ⟨jFn true 1 dJ1 "mathri_j1_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.j1_p0", j1_sound true _⟩

/-- `j1` within one ulp, without FMA. -/
def j1_p0NoFma : CertifiedJ 1 := ⟨jFn false 1 dJ1 "mathri_j1_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.j1_p0NoFma", j1_sound false _⟩

/-- `y0` within one ulp. -/
def y0_p0 : CertifiedY 0 := ⟨yFn true Log2.F64.Data.W 0 dY0 "mathri_y0_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.y0_p0", y0_sound true _⟩

/-- `y0` within one ulp, without FMA. -/
def y0_p0NoFma : CertifiedY 0 := ⟨yFn false Log2.F64.Data.W 0 dY0 "mathri_y0_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.y0_p0NoFma", y0_sound false _⟩

/-- `y1` within one ulp. -/
def y1_p0 : CertifiedY 1 := ⟨yFn true Log2.F64.Data.W 1 dY1 "mathri_y1_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.y1_p0", y1_sound true _⟩

/-- `y1` within one ulp, without FMA. -/
def y1_p0NoFma : CertifiedY 1 := ⟨yFn false Log2.F64.Data.W 1 dY1 "mathri_y1_p0", 0, "Mathri.Special.BesselJ.F64.P0.Inst.y1_p0NoFma", y1_sound false _⟩

end Mathri.Special.BesselJ.F64.P0.Inst
