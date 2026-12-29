/-
`mathri_expint_e1_p0` (docs/expint.md): `E₁(x)` in binary64 within an ulp with no axiom, `p0` with FMA and `p0NoFma`
without. The program and its table are in `Mathri.Special.Expint.F64`.
-/
module

public import Mathri.Special.ExpintE1.F64.Spec
public import Mathri.Special.Expint.F64.Range
public import Mathri.Log2.F64.Inst
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Special.ExpintE1.F64.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.Expint.F64 FloatLib.Floats

/-- The program keeps the promise for every kernel of `exp`. -/
theorem sound (b : Bool) {KI : Ker64IR} {K : Ker64} (hE : Ker64IR.Eval KI K) (hK : ChKerGood K) (name : String) :
    ExpintE1.F64.Spec64 (e1Fn b Expint.F64.Table.T Mathri.Log2.F64.Data.W KI name).run 0 := by
  rw [show (e1Fn b Expint.F64.Table.T Mathri.Log2.F64.Data.W KI name).run = e1F b Expint.F64.Table.T Mathri.Log2.F64.Data.W K from
    funext (e1Fn_run b _ _ hE name)]
  have hh : ∀ x : Binary64, (0x4087200000000000 ≤ ExecFloat.Binary.toNatBits x ∨ ExecFloat.Binary.toNatBits x < 0x0010000000000000) →
      e1F b Expint.F64.Table.T Mathri.Log2.F64.Data.W K x = e1Slow b Mathri.Log2.F64.Data.W x := by
    intro x h
    rw [e1F_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hb : ∀ x : Binary64, (bw x).toNat = ExecFloat.Binary.toNatBits x := fun x => sp64_bits x
  have hnan : ∀ x : Binary64, 0x7ff0000000000001 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x ≠ 0x8000000000000000 →
      ExecFloat.Binary.isNaN (e1F b Expint.F64.Table.T Mathri.Log2.F64.Data.W K x) = true := by
    intro x h1 h2
    rw [hh x (.inl (by omega))]
    unfold e1Slow
    rw [hb, ite_eq_right (by rw [show wMin.toNat = 0x0010000000000000 from rfl]; omega),
      ite_eq_right (by rw [show (wInf + 1#64).toNat = 0x7ff0000000000001 from rfl]; omega),
      ite_eq_right (fun h => h2 (by have := congrArg BitVec.toNat h; rwa [hb] at this))]
    exact sp64_isNaN_nan
  refine ⟨fun x fx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
  · rw [zpow_zero, one_mul]; exact e1F_pos b Mathri.Log2.F64.Inst.inst hK fx h0
  · have k := sp64_nan_word hx
    exact hnan x (by omega) (by intro h; rw [h] at k; norm_num at k)
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [hh _ (.inl (by rw [e]; norm_num))]
    unfold e1Slow
    rw [hb, e, ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    exact hnan _ (by rw [e]; norm_num) (by rw [e]; norm_num)
  · have h := sp64_zero fx h0
    have h64 := toNatBits_lt64 x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000) with e | e
    · rw [hh x (.inr (by rw [e]; norm_num))]
      unfold e1Slow
      rw [hb, e, ite_eq_left (by decide), ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))]; rfl
    · rw [hh x (.inl (by rw [e]; norm_num))]
      unfold e1Slow
      rw [hb, e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))]; rfl
  · have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hc; have := (val_word_sign x fx).1 hc; linarith only [this, h0]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun hc => h0.ne ((val_word_sign x fx).2.2.2 hc)
    exact hnan x (by omega) (by intro h; rw [h] at hz; exact hz (by norm_num))

/-- Within one ulp. -/
def p0 : ExpintE1.F64.Certified64 where
  fn := e1Fn true Expint.F64.Table.T Mathri.Log2.F64.Data.W (efKer64FIR Exp.F64.Inst.E) "mathri_expint_e1_p0"
  p := 0
  theorem_ := "Mathri.Special.ExpintE1.F64.P0.Gen.p0"
  sound := sound true (efKer64FIR_Eval _) (fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi) _

/-- Within one ulp, without FMA. -/
def p0NoFma : ExpintE1.F64.Certified64 where
  fn := e1Fn false Expint.F64.Table.T Mathri.Log2.F64.Data.W (efnKer64IR Exp.F64.Inst.En) "mathri_expint_e1_p0"
  p := 0
  theorem_ := "Mathri.Special.ExpintE1.F64.P0.Gen.p0NoFma"
  sound := sound false (efnKer64IR_Eval _) (fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi) _

end Mathri.Special.ExpintE1.F64.P0.Gen
