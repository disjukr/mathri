/-
`mathri_invgdf_p0_any` (`anyFn`): `invgdf` within an ulp in every rounding mode, without FMA and with
no axiom, which `mathri_invgdf_p0` runs outside round-to-nearest. The kernel of the program,
`Mathri.Special.Invgd.igKM`, is in binary64 in the caller's mode, within `2^-25` relatively; the last
rounding is to nearest on the words (`Mathri.Special.Gd.shAnyIR`).
-/
module

public import Mathri.Special.Invgd.Promise
public import Mathri.Special.Invgd.F32.P0.Spec
public import Mathri.Special.Invgd.F32.P0.Gen
public import Mathri.Special.Gd.F32.P0.Any
public import Mathri.Registry.Base
import Mathri.Special.Invgd.F32.P0.Kernel
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Invgd.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.Gd Mathri.Special.Invgd FloatLib.Floats
open Mathri.F32 (wordOf)

def anyFn : Fn1 := ⟨"mathri_invgdf_p0_any",
  .note (.rem "arsinh(tan x) in binary64 in the current mode, rounded to float on its bits.") <|
  shAnyIR sh (igKIR false)⟩

theorem anyFn_runM (m : Mode) (x : Binary32) :
    anyFn.runM m x = shAnyF sh (igKM false m) x :=
  shAnyIR_evalM sh m (igKIR_evalM false m) "mathri_invgdf_p0_any" x

private theorem at_zero (m : Mode) :
    anyFn.runM m F32.zero32 = F32.zero32 ∧
    anyFn.runM m (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000 := by
  rw [anyFn_runM, anyFn_runM]
  cases m <;> constructor <;> decide +kernel

/-- **`invgdf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 (anyFn.runM m) 0 := by
  obtain ⟨z1, z2⟩ := at_zero m
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, z1, z2⟩
  · by_cases h0 : F32.val x = 0
    · have hF : invgd (F32.val x) = 0 := by rw [h0]; unfold invgd; simp
      have hz : F32.Fin32 (anyFn.runM m x) ∧ F32.val (anyFn.runM m x) = 0 := by
        rcases zero_cases hx h0 with e | e <;> rw [e]
        · rw [show (ExecFloat.Binary.ofNatBits 0 : Binary32) = F32.zero32 from rfl, z1]
          obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
          exact ⟨f, by unfold F32.zero32; rw [v]; norm_num⟩
        · rw [z2]
          obtain ⟨f, v⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
          exact ⟨f, by rw [v]; norm_num⟩
      refine ⟨hz.1, ?_⟩
      rw [hz.2, hF, sub_zero, abs_zero, zpow_zero, one_mul]
      exact le_trans (by positivity) (F32.ulp_ge 0)
    · obtain ⟨kf, ke, p0, p1⟩ := igKM_spec false m hx h0 hd
      rw [anyFn_runM]
      exact shAnyF_fin sh (F := invgd)
        (fun t => by unfold invgd sh; simp [Real.tan_neg, Real.arsinh_neg]) hx
        (by rw [F32.ax_toNat]; exact (dom_iff x).1 ⟨hx, hd⟩) kf p0
        (small_max p0 (p1.trans (by norm_num)) ke) ke
  · have h := fun c => hx ((dom_iff x).2 c)
    rw [anyFn_runM]
    unfold shAnyF
    rw [F32.ax_toNat, show sh.lim.toNat = 0x3fc90fdb from rfl, show sh.lim2.toNat = 0 from rfl,
      ite_eq_right h, ite_eq_right (by omega)]
    decide +kernel

/-! ## The registrations -/

def certified : Certified32 where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Invgd.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := invgdf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := of32 certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Invgd.F32.P0.Any.anyFn_spec"

def altP0 : AltMode32 := alt.alt (of32 Gen.certified) rfl "Mathri.Special.Invgd.F32.P0.Any.altP0"

def altP0NoFma : AltMode32 :=
  alt.alt (of32 Gen.noFma) rfl "Mathri.Special.Invgd.F32.P0.Any.altP0NoFma"

end Mathri.Special.Invgd.F32.P0.Any
