/-
`mathri_ci_p0a` (docs/ci.md): `Ci(x)` in binary64 within an ulp, or `2^-53/x` if that is larger and `8 ≤ x < 2^120`, and within `tol64` (`sound`), with no
axiom, `p0` with FMA and `p0NoFma` without.
-/
module

public import Mathri.Special.Ci.Spec
public import Mathri.Special.Ci.F64.Range
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.Ci.F64.P0A.Gen

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wMin wInf wSgn)

/-- Within `tol64`, which is stronger than the promise. -/
theorem sound (b : Bool) (name : String) : Strong64 (ciFn b Ci.F64.Table.T Mathri.Log2.F64.Data.W name).run 0 := by
  rw [show (ciFn b Ci.F64.Table.T Mathri.Log2.F64.Data.W name).run = ciF b Ci.F64.Table.T Mathri.Log2.F64.Data.W from
    funext (ciFn_run b _ _ name)]
  have hh : ∀ x : Binary64, (0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∨ ExecFloat.Binary.toNatBits x < 0x0010000000000000) →
      ciF b Ci.F64.Table.T Mathri.Log2.F64.Data.W x = ciSlow b Mathri.Log2.F64.Data.W x := by
    intro x h
    rw [ciF_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hb : ∀ x : Binary64, (bw x).toNat = ExecFloat.Binary.toNatBits x := fun x => sp64_bits x
  have hnan : ∀ x : Binary64, 0x7ff0000000000001 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x ≠ 0x8000000000000000 →
      ExecFloat.Binary.isNaN (ciF b Ci.F64.Table.T Mathri.Log2.F64.Data.W x) = true := by
    intro x h1 h2
    rw [hh x (.inl (by omega))]
    unfold ciSlow
    rw [hb, ite_eq_right (by rw [show wMin.toNat = 0x0010000000000000 from rfl]; omega),
      ite_eq_right (fun h => by have := congrArg BitVec.toNat h; rw [hb, show wInf.toNat = 0x7ff0000000000000 from rfl] at this; omega),
      ite_eq_right (fun h => h2 (by have := congrArg BitVec.toNat h; rwa [hb] at this))]
    exact sp64_isNaN_nan
  refine ⟨fun x fx h0 => by
    rw [zpow_zero, one_mul]; exact ciF_spec b Mathri.Log2.F64.Inst.inst fx h0, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
  · have k := sp64_nan_word hx
    exact hnan x (by omega) (by intro h; rw [h] at k; norm_num at k)
  · have e : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := sp64_inf_val
    rw [hh _ (.inl (by rw [e]))]
    unfold ciSlow
    rw [hb, e, ite_eq_right (by decide), ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))]; rfl
  · have e : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := sp64_ninf_val
    exact hnan _ (by rw [e]; norm_num) (by rw [e]; norm_num)
  · have h := sp64_zero fx h0
    have h64 := toNatBits_lt64 x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000) with e | e
    · rw [hh x (.inr (by rw [e]; norm_num))]
      unfold ciSlow
      rw [hb, e, ite_eq_left (by decide), ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))]; rfl
    · rw [hh x (.inl (by rw [e]; norm_num))]
      unfold ciSlow
      rw [hb, e, ite_eq_right (by decide), ite_eq_right (fun h => absurd (congrArg BitVec.toNat h) (by rw [hb, e]; decide)),
        ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))]; rfl
  · have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hc; have := (val_word_sign x fx).1 hc; linarith only [this, h0]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun hc => h0.ne ((val_word_sign x fx).2.2.2 hc)
    exact hnan x (by omega) (by intro h; rw [h] at hz; exact hz (by norm_num))

/-- With FMA. -/
def p0 : Certified64 where
  fn := ciFn true Ci.F64.Table.T Mathri.Log2.F64.Data.W "mathri_ci_p0a"
  p := 0
  theorem_ := "Mathri.Special.Ci.F64.P0A.Gen.p0"
  sound := (sound true _).spec

/-- Without FMA. -/
def p0NoFma : Certified64 where
  fn := ciFn false Ci.F64.Table.T Mathri.Log2.F64.Data.W "mathri_ci_p0a"
  p := 0
  theorem_ := "Mathri.Special.Ci.F64.P0A.Gen.p0NoFma"
  sound := (sound false _).spec

end Mathri.Special.Ci.F64.P0A.Gen
