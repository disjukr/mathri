/-
`mathri_expint_e1f_p0_any` (`anyFn`): `expint_e1f` within an ulp in every rounding mode, without FMA
and with no axiom, which `mathri_expint_e1f_p0` runs outside round-to-nearest. The binary64 value of
the program (`valF`) is computed in the caller's mode, with the `log` that keeps its promise there,
within `2^-26` relatively; the last rounding is to nearest on the words.
-/
module

public import Mathri.Special.ExpintE1.Promise
public import Mathri.Special.ExpintE1.F32.P0.Gen
public import Mathri.Special.F32.AnyRnd
public import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.Special.F32.LogNear
public import Mathri.Registry.Base
import Mathri.Special.ExpintE1.F32.P0.Spec
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.ExpintE1.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerIR_evalM)
open Mathri.Special.LogNdtr (call1)
open Mathri.Special.Shi (farIR_evalM)
open Mathri.Special.F32 (rndW_faithful_max)

/-- The name of its calls. -/
def logName : String := "expint_e1f_log_any"

/-- The `log` of the caller's mode. -/
def logAny : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any logName

/-- The program, `[x]`, around the `log` `L`. -/
def anyIR (L : Fn1D) : Exp [.f32] .f32 :=
  .note (.rem "E1(x) in binary64 in the current mode.") <|
  .let_ "" (.bits (v# 0))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.ofBits (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) (.let_ "y" (valIR L logName) (F32.rndWIR (v# 0)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x00000000#32))
        (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_expint_e1f_p0_any", anyIR logAny⟩

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux.toNat < (0x7f800000#32).toNat then F32.rndWF (valF m L ux)
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x00000000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem call1_evalM_mode (m : Mode) (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (call1 name f a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.runM m (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [call1, Exp.evalM, Env.pushT, Fn1D.runM, List.reverseAux]

theorem valIR_evalM (m : Mode) (L : Fn1D) (nm : String) {Γ : List Ty} (ax : BitVec 32)
    (ρ : Env Γ) : (valIR L nm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      valF m (L.runM m) ax := by
  unfold valF nearM
  simp only [valIR, nearIR, Exp.evalM, Env.get, call1_evalM_mode, hornerIR_evalM, farIR_evalM,
    Mathri.Exp.expEIR_evalM, decide_eq_true_eq]
  rfl

private theorem anyIR_evalM (m : Mode) (L : Fn1D) (x : Binary32) :
    (anyIR L).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = anyF m (L.runM m) x := by
  unfold anyIR anyF
  simp only [Exp.evalM, Env.get, valIR_evalM, F32.rndWIR_evalM, decide_eq_true_eq]

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m (logAny.runM m) x :=
  anyIR_evalM m logAny x

/-- **Every finite positive input.** -/
theorem anyF_fin (m : Mode) {L : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt L) {x : Binary32}
    (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    F32.Fin32 (anyF m L x) ∧ |F32.val (anyF m L x) - expintE1R (F32.val x)| ≤
      F32.ulp (expintE1R (F32.val x)) := by
  have hw := F32.bits32_lt x
  obtain ⟨-, s2, -, s4⟩ := F32.val_word_sign x hx
  have hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [s2 (by omega), hp]
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact hp.ne' (s4 this)
  have hE := expintE1R_pos hp
  unfold anyF
  dsimp only
  rw [ite_eq_right hnz, hU, ite_eq_left (by
    have := F32.fin_ax hx; rwa [F32.ax_toNat, Nat.mod_eq_of_lt hsg] at this)]
  rcases valF_spec m hL hx hp hsg with ⟨f, e, b⟩ | ⟨e, b⟩
  · refine rndW_faithful_max f ?_ (e.trans ?_)
    · have h1 := abs_sub_abs_le_abs_sub (val (valF m L (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
        (expintE1R (F32.val x))
      rw [abs_of_pos hE] at h1
      have h2 : (2 : ℝ) * 2 ^ 120 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
      linarith only [h1, e, h2, b, hE]
    · rw [abs_of_pos hE]
      exact mul_le_mul_of_nonneg_right (by norm_num) hE.le
  · rw [e]
    have hz : F32.rndWF (f64w wTiny) = ExecFloat.Binary.ofNatBits 0x00000000 := by decide +kernel
    obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0x00000000) (q := 0) (by decide +kernel)
    rw [hz]
    refine ⟨zf, ?_⟩
    rw [zv, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hE]
    obtain ⟨c, hc, hcv, -, -⟩ := F32.ulp_spec (expintE1R (F32.val x))
    have h6 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
    have h7 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
    rw [hcv]
    calc expintE1R (F32.val x) ≤ 1 / 2 ^ 149 := b
      _ = 2 ^ (-149 : ℤ) := h7
      _ ≤ 2 ^ c := h6

/-- The other inputs. -/
theorem anyF_ends (m : Mode) (L : Binary64 → Binary64) : ExpintE1Ends32 (anyF m L) := by
  -- off the positive finite inputs the program is that of round-to-nearest
  have same : ∀ x : Binary32,
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x7f800000#32).toNat ∨
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 →
      anyF m L x = e1F L x := by
    intro x h
    unfold anyF e1F
    dsimp only
    split_ifs <;> first | rfl | (rcases h with h | h <;> contradiction)
  have hU : ∀ x : Binary32, (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt x)
  have lim : (0x7f800000#32).toNat = 0x7f800000 := rfl
  obtain ⟨e1, e2, e3, e4, e5⟩ := e1F_ends L
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [same x (.inl (by rw [hU, lim]; omega))]; exact e1 x hx
  · rw [same _ (.inl (by decide +kernel))]; exact e2
  · rw [same _ (.inl (by decide +kernel))]; exact e3
  · rw [same x (.inr (BitVec.eq_of_toNat_eq (by
      rw [F32.word_abs_toNat _ (F32.bits32_lt x), F32.word_zero hx h0]; rfl)))]
    exact e4 x hx h0
  · obtain ⟨s1, -, -, -⟩ := F32.val_word_sign x hx
    have hsg : 0x80000000 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [s1 (by omega), h0]
    rw [same x (.inl (by rw [hU, lim]; omega))]; exact e5 x hx h0

/-- **`expint_e1f` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : ExpintE1Spec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m (logAny.runM m) from funext (anyFn_runM m)]
  have hL : Mathri.Special.F32.LogAt (logAny.runM m) := Mathri.Special.F32.logAt_any _ m
  refine ⟨fun x hx hp => ?_, anyF_ends m _⟩
  rw [zpow_zero, one_mul]
  exact anyF_fin m hL hx hp

def certified : CertifiedExpintE1f where
  fn := anyFn
  p := 0
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest
  theorem_ := "Mathri.Special.ExpintE1.F32.P0.Any.anyFn_spec"

open Mathri.Registry

def alt : AnyMode32 where
  F := expintE1f
  onRun f a := match a with
    | .cr => False
    | .p n => ExpintE1Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofExpintE1f certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.ExpintE1.F32.P0.Any.anyFn_spec"

/-- What `mathri_expint_e1f_p0` runs outside round-to-nearest. -/
def altP0 : AltMode32 :=
  alt.alt (ofExpintE1f F32.P0.Gen.p0) rfl "Mathri.AnyMode32.alt_any"

/-- What `mathri_expint_e1f_p0` without FMA runs there. -/
def altP0NoFma : AltMode32 :=
  alt.alt (ofExpintE1f F32.P0.Gen.p0NoFma) rfl "Mathri.AnyMode32.alt_any"

end Mathri.Special.ExpintE1.F32.P0.Any

