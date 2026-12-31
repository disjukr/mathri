/-
`mathri_xlogyf_p0_any` (`anyFn`): `xlogyf` within an ulp in every rounding mode, with no axiom: the
scalar `mathri_xlogyf_p0` (`cert0`), and what its SPMD versions run outside round-to-nearest: `x·log(y)` in binary64 in the caller's mode, rounded
to nearest on its words.
-/
module

public import Mathri.Special.Xlogy.F32.P0.Gen
public import Mathri.Special.Xlogy.Promise
public import Mathri.Special.F32.XLogAny32
public import Mathri.Special.F32.LogNear
public import Mathri.Promise.Alt2
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Xlogy.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.F32 Mathri.Special.Xlogy FloatLib.Floats
open Mathri.F32 (Fin32 val)

/-- `log` of the caller's mode. -/
def anyLog : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "log_any_nf"

/-- The kernel on `[y, x]`. -/
def kerIR : Exp [.f32, .f32] .f32 :=
  .let_ "" (.mul64 (.ext (v# 1)) (.call (ps := [.f64]) "log_any_nf" .hot anyLog.body
    (.tcons (.ext (v# 0)) .tnil))) (rsignWIR .zero)

def anyIR : Exp [.f32, .f32] .f32 :=
  .note (.rem "x log(y) in binary64 in the current mode, rounded to float on its bits.") <|
  Mathri.F32.XLog.shellIR "xlogyf_any" "" 0 0x3f800000 kerIR

def anyFn : Fn2 := ⟨"mathri_xlogyf_p0_any", anyIR⟩

/-- The kernel in the mode `m`. -/
noncomputable def kerM (m : IR.Mode) (x y : Binary32) : Binary32 :=
  rsignW (mul64M m (extM m x) (anyLog.runM m (extM m y)))

theorem anyFn_runM (m : IR.Mode) (x y : Binary32) : anyFn.runM m x y =
    Mathri.F32.XLog.shell (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 0x3f800000)
      (kerM m) x y := by
  exact shellIR_evalM m _ _ _ _ _ x y

/-- **`xlogyf` within an ulp** in every mode. -/
theorem anyFn_spec (m : IR.Mode) : XlogySpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = _ from funext₂ (anyFn_runM m)]
  refine shellW_spec (by have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by have := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel); exact_mod_cast this)
    (by norm_num) (kerM m) fun x y fx fy _ hy => ?_
  obtain ⟨fY, vY⟩ := extM_spec m fy
  obtain ⟨y1, y2⟩ := pos32_bounds fy hy
  obtain ⟨fL, hG, hL⟩ := logAt32 (logAt_any "log_any_nf" m) fY (by rw [vY]; exact y1)
    (by rw [vY]; exact y2.trans (by norm_num))
  rw [vY] at hG hL
  exact kerW_close m fx fL hG (loose hL)

/-! ## The registrations -/

def certified : CertifiedXlogyf where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Xlogy.F32.P0.Any.certified"
  sound := (funext₂ anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

def alt : AnyMode32Of2 where
  F := xlogyf
  onRun f a := match a with
    | .cr => XlogySpec32CR f
    | .p n => XlogySpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofXlogyf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Xlogy.F32.P0.Any.anyFn_spec"

def altP0 : AltMode32Of2 := alt.alt (ofXlogyf Gen.certified) rfl "Mathri.Special.Xlogy.F32.P0.Any.altP0"

def altP0NoFma : AltMode32Of2 :=
  alt.alt (ofXlogyf Gen.noFma) rfl "Mathri.Special.Xlogy.F32.P0.Any.altP0NoFma"

/-- The same program as the scalar `mathri_xlogyf_p0`: there it is faster than that of the SPMD versions,
`Gen`, whose logarithm is more accurate. -/
def cert0 : CertifiedXlogyf :=
  { certified with
    fn := ⟨"mathri_xlogyf_p0", anyIR⟩
    theorem_ := "Mathri.Special.Xlogy.F32.P0.Any.cert0" }

def any0 : AnyMode32Of2 :=
  { alt with
    impl := ofXlogyf cert0
    anyMode := anyFn_spec }

end Mathri.Special.Xlogy.F32.P0.Any
