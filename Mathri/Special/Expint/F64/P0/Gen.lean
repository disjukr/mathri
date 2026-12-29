/-
`mathri_expint_p0` (docs/expint.md): `Ei(x)` in binary64 within an ulp with no axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Expint.F64.Spec
public import Mathri.Special.Expint.F64.Range
public import Mathri.Log2.F64.Inst
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Special.Expint.F64.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh FloatLib.Floats

/-- The program keeps the promise for every kernel of `exp`. -/
theorem sound (b : Bool) {KI : Ker64IR} {K : Ker64} (hE : Ker64IR.Eval KI K) (hK : ChKerGood K) (name : String) :
    Spec64 (eiFn b Table.T Mathri.Log2.F64.Data.W KI name).run 0 := by
  rw [show (eiFn b Table.T Mathri.Log2.F64.Data.W KI name).run = eiF b Table.T Mathri.Log2.F64.Data.W K from
    funext (eiFn_run b _ _ hE name)]
  have hh : ∀ x : Binary64, (0x4087200000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0010000000000000) →
      eiF b Table.T Mathri.Log2.F64.Data.W K x = eiSlow b Mathri.Log2.F64.Data.W x := by
    intro x h
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [Nat.mod_eq_of_lt hs] at h
      rw [eiF_pos b _ _ _ hs, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [eiF_neg b _ _ _ hs, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hb : ∀ x : Binary64, (bw x).toNat = ExecFloat.Binary.toNatBits x := fun x => sp64_bits x
  have ha : ∀ x : Binary64, (bw x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := fun x => sp64_absW x
  have hM : wMin.toNat = 0x0010000000000000 := rfl
  have hI : wInf.toNat = 0x7ff0000000000000 := rfl
  have hS : wSgn.toNat = 0x8000000000000000 := rfl
  refine ⟨fun x fx h0 => eiF_spec b Mathri.Log2.F64.Inst.inst hK fx h0, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · have k := sp64_nan_word hx
    rw [hh x (.inl (by omega))]
    unfold eiSlow
    dsimp only
    rw [ha, hM, hI, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact sp64_isNaN_nan
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [hh _ (.inl (by rw [e]; norm_num))]
    unfold eiSlow
    dsimp only
    rw [ha, hb, e, hM, hI, hS, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; rfl
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    rw [hh _ (.inl (by rw [e]; norm_num))]
    unfold eiSlow
    dsimp only
    rw [ha, hb, e, hM, hI, hS, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; rfl
  · have h := sp64_zero fx h0
    rw [hh x (.inr (by rw [h]; norm_num))]
    unfold eiSlow
    dsimp only
    rw [ha, h, hM, ite_eq_left (by norm_num), ite_eq_left (BitVec.eq_of_toNat_eq (by rw [ha, h]; rfl))]; rfl

/-- Within one ulp. -/
def p0 : Certified64 where
  fn := eiFn true Table.T Mathri.Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) "mathri_expint_p0"
  p := 0
  theorem_ := "Mathri.Special.Expint.F64.P0.Gen.p0"
  sound := sound true (efKer64FIR_Eval _) (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) _

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified64 where
  fn := eiFn false Table.T Mathri.Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) "mathri_expint_p0"
  p := 0
  theorem_ := "Mathri.Special.Expint.F64.P0.Gen.p0NoFma"
  sound := sound false (efnKer64IR_Eval _) (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) _

end Mathri.Special.Expint.F64.P0.Gen
