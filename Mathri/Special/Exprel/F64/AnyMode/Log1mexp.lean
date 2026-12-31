/-
`mathri_log1mexp_p3` outside round-to-nearest (`Mathri.AltMode64`): the program of
`Mathri.Special.Exprel.lmD` on the `e^x`, `e^x - 1`, `log(1 + x)` and `log x` of the caller's mode
(without FMA, faithful), in the caller's mode on every input, within 8 ulp and without an axiom.
-/
module

public import Mathri.Special.Exprel.F64.Inst
public import Mathri.Promise.Alt64
public import Mathri.Exp.F64.AnyMode.NoFma.Inst
public import Mathri.Expm1.F64.AnyMode.NoFma.Inst
public import Mathri.Log1p.F64.AnyMode.NoFma.Inst
public import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Exprel.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Exprel Mathri.Special.Logistic FloatLib.Floats
open Mathri.Special.Logistic (call1)

set_option maxRecDepth 20000

/-- `e^x` of the caller's mode. -/
def lmExp : Fn1D := Mathri.Exp.F64.AnyMode.NoFma.Inst.wide "exp_any_nf_wide"

/-- `e^x - 1` of the caller's mode. -/
def lmExpm1 : Fn1D := Mathri.Expm1.F64.AnyMode.NoFma.Inst.anyEm "expm1_any_nf"

/-- `log(1 + x)` of the caller's mode. -/
def lmLog1p : Fn1D := Mathri.Log1p.F64.AnyMode.NoFma.Inst.any "log1p_any_nf"

/-- `log x` of the caller's mode. -/
def lmLog : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "log_any_nf"

/-- `lmD` on `E`, `M`, `L` and `G` behind the shell, in the context `[x]`. -/
def lmAnyIR (E M L G : Fn1D) : Exp [.f64] .f64 :=
  .note (.rem "log(1 - e^x): -e^x below -40, log1p(-e^x) below -45/64, log(-expm1 x) above.") <|
  shDIR
    (.ite (.lt64 (v# 0) (.f64 0))
      (.ite (.lt64 (v# 0) (.f64 wM40')) (.neg64 (call1 "log1mexp_exp_any" .hot E.body (v# 0)))
      (.ite (.lt64 (v# 0) (.f64 wM45))
        (call1 "log1mexp_log1p_any" .hot L.body
          (.neg64 (call1 "log1mexp_exp_any" .hot E.body (v# 0))))
      (.ite (.lt64 (.f64 wM60) (v# 0))
        (call1 "log1mexp_log_any" .hot G.body (.neg64 (v# 0)))
        (call1 "log1mexp_log_any" .hot G.body
          (.neg64 (call1 "log1mexp_expm1_any" .hot M.body (v# 0)))))))
    (.ite (.lt64 (.f64 0) (v# 0)) nanIR (.flag .divByZero (v# 0) (k64 0xfff0000000000000#64))))
    nanIR (k64 0x8000000000000000#64)

/-- The program of `mathri_log1mexp_p3` outside round-to-nearest. -/
def lmAnyFn : Fn1D := ⟨"mathri_log1mexp_p3_any", lmAnyIR lmExp lmExpm1 lmLog1p lmLog⟩

theorem lmAnyIR_runM (E M L G : Fn1D) (name : String) (m : Mode) :
    (Fn1D.mk name (lmAnyIR E M L G)).runM m =
      shD (lmD (E.runM m) (M.runM m) (L.runM m) (G.runM m))
        0x7ff8000000000000#64 0x8000000000000000#64 := by
  funext x
  simp only [lmAnyIR, shDIR, nanIR, k64, call1, Fn1D.runM, Exp.evalM, Env.get]
  rfl

private theorem lmEvery (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- `lmD` in the directed modes keeps the promise. -/
theorem lmAny_spec {m : Mode} (hd : m = .down ∨ m = .up ∨ m = .towardZero) :
    Spec64 LmDom log1mexp LmEnds64
      (shD (lmD (lmExp.runM m) (lmExpm1.runM m) (lmLog1p.runM m) (lmLog.runM m))
        0x7ff8000000000000#64 0x8000000000000000#64) 3 := by
  -- `expm1` with its special inputs from round-to-nearest, the same on the finite ones
  have hM := Mathri.Expm1.F64.AnyMode.NoFma.Inst.emAll_alt64_spec
    (f := Mathri.Expm1.F64.QuickInst.p0NoFma.fn) (g := lmExpm1) (p := 0) le_rfl
    Mathri.Expm1.F64.QuickInst.p0NoFma.sound
    (fun m hm x hx => by
      unfold lmExpm1 Mathri.Expm1.F64.AnyMode.NoFma.Inst.anyEm
      rw [Mathri.Expm1.emNfFn_runM]
      exact Mathri.Expm1.emNf_spec hm hx)
    (fun m _ x hx h0 => by
      unfold lmExpm1 Mathri.Expm1.F64.AnyMode.NoFma.Inst.anyEm
      rw [Mathri.Expm1.emNfFn_runM]
      exact Mathri.Expm1.emNf_zero m hx h0)
    m (.inr hd)
  have hn : m ≠ .nearest := by
    rcases hd with h | h | h <;> rw [h] <;> decide
  have e : shD (lmD (lmExp.runM m) (lmExpm1.runM m) (lmLog1p.runM m) (lmLog.runM m))
        0x7ff8000000000000#64 0x8000000000000000#64 =
      shD (lmD (lmExp.runM m)
        (Mathri.Expm1.F64.QuickInst.p0NoFma.fn.runAlt64 lmExpm1
          Mathri.Expm1.F64.AnyMode.NoFma.Inst.wAll m) (lmLog1p.runM m) (lmLog.runM m))
        0x7ff8000000000000#64 0x8000000000000000#64 := by
    funext x
    by_cases c : alt64Cond Mathri.Expm1.F64.AnyMode.NoFma.Inst.wAll x
    · have em : Mathri.Expm1.F64.QuickInst.p0NoFma.fn.runAlt64 lmExpm1
          Mathri.Expm1.F64.AnyMode.NoFma.Inst.wAll m x = lmExpm1.runM m x := by
        unfold Fn1D.runAlt64; exact ite_eq_left ⟨hn, c⟩
      unfold shD lmD
      simp only [em]
    · have nf : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := c
      unfold shD
      simp only [nf, decide_false, Bool.false_eq_true, ite_false]
  rw [e]
  exact lmD_spec (Mathri.Exp.F64.AnyMode.NoFma.Inst.wide_spec "exp_any_nf_wide" m hd) hM
    (Mathri.Log1p.F64.AnyMode.NoFma.Inst.any_spec "log1p_any_nf" hd)
    (Mathri.Log.F64.AnyMode.NoFma.Inst.any_spec "log_any_nf" hd)

/-- The entry for `Mathri.Registry.altModes64`. -/
def log1mexp : AltMode64 where
  F := log1mexp64
  onRun g := fun | .cr => False | .p n => Spec64 LmDom Mathri.Special.Exprel.log1mexp LmEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLog1mexp F64.Inst.log1mexp_p3
  alt := lmAnyFn
  bound := wEvery64
  anyMode m hm := by
    have hf := F64.Inst.log1mexp_p3.sound
    change Spec64 LmDom Mathri.Special.Exprel.log1mexp LmEnds64
      (F64.Inst.log1mexp_p3.fn.runAlt64 lmAnyFn wEvery64 m) 3
    by_cases hn : m = .nearest
    · have e : F64.Inst.log1mexp_p3.fn.runAlt64 lmAnyFn wEvery64 m = F64.Inst.log1mexp_p3.fn.run :=
        funext fun x => by unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 hn)
      rw [e]; exact hf
    have hd := hm.resolve_left hn
    have e : F64.Inst.log1mexp_p3.fn.runAlt64 lmAnyFn wEvery64 m =
        shD (lmD (lmExp.runM m) (lmExpm1.runM m) (lmLog1p.runM m) (lmLog.runM m))
          0x7ff8000000000000#64 0x8000000000000000#64 := by
      rw [← lmAnyIR_runM lmExp lmExpm1 lmLog1p lmLog "mathri_log1mexp_p3_any" m]
      funext x
      unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, lmEvery x⟩]
      rfl
    rw [e]
    exact lmAny_spec hd
  theorem_ := "Mathri.Special.Exprel.F64.AnyMode.log1mexp"

end Mathri.Special.Exprel.F64.AnyMode
