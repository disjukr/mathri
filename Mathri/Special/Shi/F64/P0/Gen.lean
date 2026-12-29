/-
`mathri_shi_p0` (docs/shi.md): `Shi(x)` in binary64 within an ulp with no axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Shi.F64.Spec
public import Mathri.Special.Shi.F64.Range
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Special.Shi.F64.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.Expint.F64 FloatLib.Floats

/-- The program keeps the promise for every kernel of `exp`. -/
theorem sound (b : Bool) {KI : Ker64IR} {K : Ker64} (hE : Ker64IR.Eval KI K) (hK : ChKerGood K) (name : String) :
    Spec64 (shiFn b Shi.F64.Table.lo Shi.F64.Table.hi KI name).run 0 := by
  rw [show (shiFn b Shi.F64.Table.lo Shi.F64.Table.hi KI name).run = shiF b Shi.F64.Table.lo Shi.F64.Table.hi K from funext (shiFn_run b _ _ hE name)]
  have hh : ∀ x : Binary64, 0x4086700000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → shiF b Shi.F64.Table.lo Shi.F64.Table.hi K x = shiSlow x := by
    intro x h
    rw [shiF_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have ha : ∀ x : Binary64, (bw x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := fun x => sp64_absW x
  refine ⟨fun x fx => shiF_spec b hK fx, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · have k := sp64_nan_word hx
    rw [hh x (by omega)]
    unfold shiSlow
    rw [ha, show wInf.toNat = 0x7ff0000000000000 from rfl, ite_eq_left (by omega)]
    exact sp64_isNaN_nan
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [hh _ (by rw [e]; norm_num)]
    unfold shiSlow
    rw [ha, e, ite_eq_right (by decide)]; decide +kernel
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [hh _ (by rw [e]; norm_num)]
    unfold shiSlow
    rw [ha, e, ite_eq_right (by decide)]; decide +kernel
  · have h := sp64_zero fx h0
    rw [shiF_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have h64 := toNatBits_lt64 x
    have hx := ExecFloat.Binary.ofNatBits_toNatBits x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000) with e | e
    all_goals
      rw [e] at hx
      rw [← hx]
      cases b <;> decide +kernel

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := shiFn true Shi.F64.Table.lo Shi.F64.Table.hi (efKer64FIR Exp.F64.Inst.E) "mathri_shi_p0"
  p := 0
  theorem_ := "Mathri.Special.Shi.F64.P0.Gen.p0"
  sound := sound true (efKer64FIR_Eval _) (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := shiFn false Shi.F64.Table.lo Shi.F64.Table.hi (efnKer64IR Exp.F64.Inst.En) "mathri_shi_p0"
  p := 0
  theorem_ := "Mathri.Special.Shi.F64.P0.Gen.p0NoFma"
  sound := sound false (efnKer64IR_Eval _) (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) _

end Mathri.Special.Shi.F64.P0.Gen
