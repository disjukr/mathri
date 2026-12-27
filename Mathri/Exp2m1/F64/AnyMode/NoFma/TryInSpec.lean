/-
The fast path of `mathri_exp2m1_in` without FMA in the caller's rounding mode (`tryFn`) is right in every mode
wherever its lower end is not NaN: `tryIn`, its `Mathri.TryIn`.
-/
module

public import Mathri.Exp2m1.F64.AnyMode.NoFma.TryIn
import Mathri.Exp2m1.F64.AnyMode.NoFma.Inst
import Mathri.Expm1.F64.AnyMode.NoFma.TryBaseSpec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode.NoFma.Try

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Exp2m1.F64.AnyMode.NoFma
open Mathri.Exp2m1.F64.AnyMode.Inst (value_eq)

set_option exponentiation.threshold 2000

private theorem tryOK : TryOK baseNf (Real.log 2) 1000 wOvf 1025 where
  poly_fin := by decide
  sq_fin := by decide
  sq_hi := by
    have := (Real.log_pos (x := 2) (by norm_num)).le
    exact mul_le_mul_of_nonneg_right (by norm_num) this
  ov_word := by decide
  ov_fin := by decide
  ov_val := by rw [show wOvf.toNat = 0x4090040000000000 from rfl]; unfold wordAbs; norm_num
  ov_lam := le_rfl

/-- **The fast path**: in every mode, where the lower end is not NaN, `x` is finite and the ends enclose
`2^x - 1`. -/
theorem tryFn_spec (m : Mode) (x : Binary64)
    (hn : ¬ ExecFloat.Binary.isNaN (tryFn.runM m x).1 = true) :
    Fin64 x ∧ EnclX (tryFn.runM m x).1 (tryFn.runM m x).2 ((2 : ℝ) ^ val x - 1) := by
  rw [← value_eq]
  exact bxTry_spec Inst.baseOKNf Inst.sqOK tryOK kerNfIR_eval _ m x hn

/-- The `Mathri.TryIn` of `mathri_exp2m1_in` without FMA. -/
def tryIn : Mathri.TryIn where
  F := exp2m1In
  onRun := Exp2m1Spec64In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1DI.runM_nearest f
    change Exp2m1Spec64In f.run ↔ Exp2m1Spec64In (f.runM .nearest)
    rw [e]
  fn := tryFn
  anyMode m f hf := by
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have key (x : Binary64) (hx : ¬ Fin64 x) : (exp2m1In.progs.orElse
        (exp2m1In.progs.runM m tryFn) f) x = f x := by
      refine ite_eq_left ?_
      by_contra c
      exact hx (tryFn_spec m x c).1
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · change EnclX (ite _ (f x) (tryFn.runM m x)).1 (ite _ (f x) (tryFn.runM m x)).2 _
      split_ifs with c
      · exact h1 x hx
      · exact (tryFn_spec m x c).2
    · rw [key x (nan_not_fin hx)]
      exact h2 x hx
    · rw [key _ (by decide +kernel)]; exact h3
    · rw [key _ (by decide +kernel)]; exact h4
  theorem_ := "Mathri.Exp2m1.F64.AnyMode.NoFma.Try.tryIn"

end Mathri.Exp2m1.F64.AnyMode.NoFma.Try
