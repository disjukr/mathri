/-
`mathri_gdf_p0_any` (`anyFn`): `gdf` within an ulp in every rounding mode, without FMA and with no
axiom, which `mathri_gdf_p0` runs outside round-to-nearest. The kernel of the program,
`Mathri.Special.Gd.gdKM`, is in binary64 in the caller's mode, within `2^-25` relatively; the last
rounding is to nearest on the words. `anyIR` is the shell of `Mathri.Special.Gd.shIR` so rounded.
-/
module

public import Mathri.Special.Gd.Promise
public import Mathri.Special.Gd.F32.P0.Gen
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
import Mathri.Special.Gd.F32.P0.Kernel
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.Sin.F32.P0.CW
import Mathri.Real.Sinh
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Gd

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Special.F32 (rndW_faithful_max)

/-- `shIR` with the kernel rounded to nearest on its words. -/
def shAnyIR (P : Sh) (K : Exp [.u32, .u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word P.lim))
    (.let_ "y" K
      (.ofBits (.xor (.bits (F32.rndWIR (v# 0))) (.and (v# 2) (.word P.mask)))))
    (.ite (.ult (v# 0) (.word P.lim2))
      (.ofBits (.xor (.word P.inf) (.and (v# 1) (.word P.mask))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- The model of `shAnyIR`, around the kernel `k` on `x`. -/
noncomputable def shAnyF (P : Sh) (k : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < P.lim.toNat then
    sgM P (wordOf (F32.rndWF (k x))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < P.lim2.toNat then sgM P P.inf (wordOf x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem shAnyIR_evalM (P : Sh) (m : Mode) {K : Exp [.u32, .u32, .f32] .f64} {k : Binary32 → Binary64}
    (hK : ∀ x : Binary32, K.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf x) (.cons x .nil))) = k x)
    (name : String) (x : Binary32) : (⟨name, shAnyIR P K⟩ : Fn1).runM m x = shAnyF P k x := by
  unfold Fn1.runM shAnyIR
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq]
  rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordOf x from rfl, hK x]
  rfl

private theorem sgM_sign (P : Sh) (x r : Binary32) :
    sgM P (wordOf r) (wordOf x) =
      if P.odd = true ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 then -r else r := by
  unfold sgM Sh.mask
  cases h : P.odd
  · simp only [Bool.false_eq_true, ite_false, false_and, BitVec.and_zero, BitVec.xor_zero]
    rw [show (wordOf r).toNat = ExecFloat.Binary.toNatBits r from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt r)],
      ExecFloat.Binary.ofNatBits_toNatBits]
  · have := F32.sgnOr_eq x r
    unfold Mathri.F32.sgnOr at this
    simp only [ite_true, true_and]
    rw [this]
    split_ifs <;> rfl

/-- Below `lim`: faithful, as `shF_fin`. -/
theorem shAnyF_fin (P : Sh) {F : ℝ → ℝ} (hF : ∀ t, F (-t) = if P.odd then -F t else F t)
    {k : Binary32 → Binary64} {x : Binary32} (hx : F32.Fin32 x)
    (hl : (wordOf x &&& 0x7fffffff#32).toNat < P.lim.toNat) (kf : Fin64 (k x))
    (hF0 : 0 ≤ F |F32.val x|) (hr : |val (k x)| ≤ F32.maxR)
    (hb : |val (k x) - F (|F32.val x|)| ≤ 1 / 2 ^ 25 * F |F32.val x|) :
    F32.Fin32 (shAnyF P k x) ∧
      |F32.val (shAnyF P k x) - F (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (F (F32.val x)) := by
  rw [F32.maxR, F32.posMax_eq] at hr
  obtain ⟨f, e⟩ := rndW_faithful_max kf (F := F |F32.val x|) hr (by rwa [abs_of_nonneg hF0])
  obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
  unfold shAnyF
  rw [ite_eq_left hl, sgM_sign, zpow_zero, one_mul]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_right (fun c => c.2 h)]
    rw [abs_of_nonneg (s0 h)] at e
    exact ⟨f, e⟩
  · have hv : F32.val x = -|F32.val x| := by rw [abs_of_nonpos (s1 (by omega)), neg_neg]
    rw [hv, hF]
    cases ho : P.odd
    · simp only [Bool.false_eq_true, false_and, ite_false]
      exact ⟨f, e⟩
    · rw [ite_eq_left ⟨rfl, h⟩]
      simp only [ite_true]
      refine ⟨F32.neg_fin f, ?_⟩
      rw [F32.val_neg f, Mathri.Sin.ulp_neg, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring,
        abs_neg]
      exact e

/-- A NaN input. -/
theorem shAnyF_nan (P : Sh) (h1 : P.lim.toNat ≤ 0x7f800001) (h2 : P.lim2.toNat ≤ 0x7f800001)
    (k : Binary32 → Binary64) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (shAnyF P k x) = true := by
  have := F32.nan_ax hx
  rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at this
  unfold shAnyF
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  decide

end Mathri.Special.Gd

namespace Mathri.Special.Gd.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.Gd FloatLib.Floats
open Mathri.F32 (wordOf)

def anyFn : Fn1 := ⟨"mathri_gdf_p0_any",
  .note (.rem "gd x in binary64 in the current mode, rounded to float on its bits.") <|
  shAnyIR sh (gdKIR false)⟩

theorem anyFn_runM (m : Mode) (x : Binary32) :
    anyFn.runM m x = shAnyF sh (fun x => gdKM false m (wordOf x &&& 0x7fffffff#32)) x :=
  shAnyIR_evalM sh m (fun _ => gdKIR_evalM false m _ _) "mathri_gdf_p0_any" x

private theorem at_zero (m : Mode) :
    anyFn.runM m F32.zero32 = F32.zero32 ∧
    anyFn.runM m (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000 := by
  rw [anyFn_runM, anyFn_runM]
  cases m <;> constructor <;> decide +kernel

/-- **`gdf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 (anyFn.runM m) 0 := by
  obtain ⟨z1, z2⟩ := at_zero m
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, z1, z2⟩
  · by_cases h0 : F32.val x = 0
    · have hF : gd (F32.val x) = 0 := by rw [h0]; unfold gd; simp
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
    · obtain ⟨kf, ke⟩ := gdKM_spec false m hx h0
      rw [anyFn_runM]
      have p0 : 0 ≤ gd |F32.val x| :=
        Real.arctan_nonneg.2 (Real.sinh_nonneg_iff.2 (abs_nonneg _))
      have p1 : gd |F32.val x| ≤ 2 ^ 100 := by
        have h1 := Real.arctan_lt_pi_div_two (Real.sinh |F32.val x|)
        have h2 := Real.pi_le_four
        unfold gd
        norm_num; linarith only [h1, h2]
      exact shAnyF_fin sh (F := gd) (fun t => by unfold gd sh; simp [Real.sinh_neg, Real.arctan_neg])
        hx (F32.fin_ax hx) kf p0 (small_max p0 p1 ke) ke
  · rw [anyFn_runM]
    exact shAnyF_nan sh (by decide) (by decide) _ hx
  · rw [anyFn_runM]; cases m <;> decide +kernel
  · rw [anyFn_runM]; cases m <;> decide +kernel

/-! ## The registrations -/

def certified : Certified32 where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Gd.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := gdf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := of32 certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Gd.F32.P0.Any.anyFn_spec"

def altP0 : AltMode32 := alt.alt (of32 Gen.certified) rfl "Mathri.Special.Gd.F32.P0.Any.altP0"

def altP0NoFma : AltMode32 :=
  alt.alt (of32 Gen.noFma) rfl "Mathri.Special.Gd.F32.P0.Any.altP0NoFma"

end Mathri.Special.Gd.F32.P0.Any
