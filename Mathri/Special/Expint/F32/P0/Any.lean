/-
`mathri_expintf_p0_any` (`anyFn`): `expintf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_expintf_p0` runs outside round-to-nearest. The binary64 value of the
program is computed in the caller's mode, with the `log` that keeps its promise there, within `2^-26`
relatively; the last rounding is to nearest on the words.
-/
module

public import Mathri.Special.Expint.Promise
public import Mathri.Special.Expint.F32.P0.Gen
public import Mathri.Special.ExpintE1.F32.P0.Any
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
import Mathri.Special.Expint.F32.P0.Spec
import Mathri.Special.ExpintE1.F32.P0.Spec
import Mathri.Special.F32.LogNear
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Expint.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerIR_evalM)
open Mathri.Special.Shi (farIR_evalM)
open Mathri.Special.F32 (rndW_faithful_max LogAt)
open Mathri.Special.ExpintE1 (valIR valF expintE1R)
open Mathri.Special.ExpintE1.F32.P0.Any (call1_evalM_mode logAny logName)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The program, `[x]`, around the `log` `L`. -/
def anyIR (L : Fn1D) : Exp [.f32] .f32 :=
  .note (.rem "Ei(x) in binary64 in the current mode.") <|
  .let_ "ux" (.bits (v# 0)) <|
  -- ax: [ax, ux, x]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.eq (v# 0) (.word 0#32)) (.ofBits (.word 0xff800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 1) (.word 0x80000000#32))
        (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wOver)))
          (.let_ "y" (.let_ "" (v# 1) (posIR L logName)) (F32.rndWIR (v# 0)))
          (.ofBits (.word 0x7f800000#32)))
        (.let_ "y" (.neg64 (valIR L logName)) (F32.rndWIR (v# 0))))
      (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 1) (.word 0xff800000#32)) (.ofBits (.word 0x80000000#32))
          (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_expintf_p0_any", anyIR logAny⟩

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax = 0#32 then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if ax.toNat < (0x7f800000#32).toNat then
    if ux.toNat < 0x80000000 then
      if ux.toNat < wOver then F32.rndWF (posM m L ux)
      else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else F32.rndWF (-(valF m L ax))
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x80000000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

private theorem posIR_evalM (m : Mode) (L : Fn1D) (nm : String) {Γ : List Ty} (ux : BitVec 32)
    (ρ : Env Γ) : (posIR L nm).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      posM m (L.runM m) ux := by
  unfold posM serM zeroM
  simp only [posIR, serIR, zeroIR, Exp.evalM, Env.get, call1_evalM_mode, hornerIR_evalM,
    farIR_evalM, Mathri.Exp.expEIR_evalM, decide_eq_true_eq]
  rfl

private theorem anyIR_evalM (m : Mode) (L : Fn1D) (x : Binary32) :
    (anyIR L).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = anyF m (L.runM m) x := by
  unfold anyIR anyF
  simp only [Exp.evalM, Env.get, posIR_evalM, Mathri.Special.ExpintE1.F32.P0.Any.valIR_evalM,
    F32.rndWIR_evalM, decide_eq_true_eq,
    show (BitVec.ofNat 32 wOver).toNat = wOver from by decide,
    show (0x80000000#32).toNat = 0x80000000 from rfl]

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m (logAny.runM m) x :=
  anyIR_evalM m logAny x

private theorem rnd_any {y : Binary64} {F : ℝ} (hF2 : (1 + 1 / 2 ^ 25) * |F| ≤ F32.maxR)
    (yf : Fin64 y) (ye : |val y - F| ≤ 1 / 2 ^ 26 * |F|) :
    F32.Fin32 (F32.rndWF y) ∧ |F32.val (F32.rndWF y) - F| ≤ F32.ulp F := by
  have ym : |val y| ≤ F32.maxR := by
    have := abs_sub_abs_le_abs_sub (val y) F
    linarith only [this, ye, hF2, abs_nonneg F]
  refine rndW_faithful_max yf (ym.trans (le_of_eq ?_)) (ye.trans ?_)
  · rw [F32.maxR, F32.posMax_eq]
  · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- **Every finite nonzero input.** -/
theorem anyF_fin (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) {x : Binary32}
    (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (expintR (F32.val x) < 2 ^ 128 → F32.Fin32 (anyF m L x) ∧
      |F32.val (anyF m L x) - expintR (F32.val x)| ≤ F32.ulp (expintR (F32.val x))) ∧
    (2 ^ 128 ≤ expintR (F32.val x) → anyF m L x = Mathri.F32.inf32) := by
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, -, s4⟩ := F32.val_word_sign x hx
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have hnz : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact hx0 (s4 this)
  unfold anyF
  dsimp only
  rw [ite_eq_right hnz, F32.word_abs_toNat _ hw, ite_eq_left (by
    have := F32.fin_ax hx; rwa [F32.ax_toNat] at this), hU]
  have hov : (BitVec.ofNat 32 wOver).toNat = wOver := by decide
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hs]
    have hp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) hx0.symm
    rcases pos_spec m hL hx hp (by omega) with ⟨lt, f, e, b⟩ | ⟨lt, -, b⟩
    · rw [ite_eq_left lt]
      refine ⟨fun _ => rnd_any b f e, fun h => ?_⟩
      have hm : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [h, b, hm, le_abs_self (expintR (F32.val x)), abs_nonneg (expintR (F32.val x))]
    · rw [ite_eq_right lt]
      exact ⟨fun h => absurd b (not_le.2 h), fun _ => by decide +kernel⟩
  · rw [ite_eq_right hs]
    have hneg : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    have haf := F32.abs_fin hx
    have hav := F32.val_abs hx
    rw [abs_of_neg hneg] at hav
    have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact neg_pos.2 hneg
    have h31 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 31 := by
      rw [F32.toNatBits_abs32]; exact Nat.mod_lt _ (by norm_num)
    have hF : expintR (F32.val x) = -expintE1R (F32.val (ExecFloat.Binary.abs x)) := by
      rw [← expintR_neg hap, hav, neg_neg]
    have hE := Mathri.Special.ExpintE1.expintE1R_pos hap
    have h128 : (0 : ℝ) < 2 ^ 128 := by positivity
    refine ⟨fun _ => ?_, fun h => by rw [hF] at h; linarith only [h, hE, h128]⟩
    have hmask : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat, F32.toNatBits_abs32]; omega
    rw [hF, hmask]
    rcases Mathri.Special.ExpintE1.valF_spec m hL haf hap h31 with ⟨f, e, b⟩ | ⟨e, b⟩
    · refine rnd_any ?_ (neg_fin f) ?_
      · rw [abs_neg, abs_of_pos hE]
        have hm : (1 + 1 / 2 ^ 25 : ℝ) * 2 ^ 120 ≤ F32.maxR := by
          rw [F32.maxR, F32.posMax_eq]; norm_num
        exact (mul_le_mul_of_nonneg_left b (by positivity)).trans hm
      · rw [val_neg f, abs_neg, abs_of_pos hE, ← neg_sub', abs_neg]; exact e
    · rw [e]
      have hz : F32.rndWF (-(f64w Mathri.Special.ExpintE1.wTiny)) =
          ExecFloat.Binary.ofNatBits 0x80000000 := by decide +kernel
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
      rw [hz]
      refine ⟨zf, ?_⟩
      rw [zv, Rat.cast_zero, zero_sub, neg_neg, abs_of_pos hE]
      obtain ⟨c, hc, hcv, -, -⟩ := F32.ulp_spec (-expintE1R (F32.val (ExecFloat.Binary.abs x)))
      have h6 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
      have h7 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
      rw [hcv]
      calc _ ≤ 1 / 2 ^ 149 := b
        _ = 2 ^ (-149 : ℤ) := h7
        _ ≤ 2 ^ c := h6

/-- The other inputs. -/
theorem anyF_ends (m : Mode) (L : Binary64 → Binary64) : ExpintEnds32 (anyF m L) := by
  -- off the finite nonzero inputs the program is that of round-to-nearest
  have same : ∀ x : Binary32,
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat ∨
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 →
      anyF m L x = eiF L x := by
    intro x h
    unfold anyF eiF
    dsimp only
    split_ifs <;> first | rfl | (rcases h with h | h <;> contradiction)
  have ax : ∀ x : Binary32, (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := fun x => F32.word_abs_toNat _ (F32.bits32_lt x)
  have lim : (0x7f800000#32).toNat = 0x7f800000 := rfl
  obtain ⟨e1, e2, e3, e4⟩ := eiF_ends L
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [same x (.inl (by rw [ax, lim]; omega))]; exact e1 x hx
  · rw [same _ (.inl (by decide +kernel))]; exact e2
  · rw [same _ (.inl (by decide +kernel))]; exact e3
  · rw [same x (.inr (BitVec.eq_of_toNat_eq (by
      rw [ax, F32.word_zero hx h0]; rfl)))]
    exact e4 x hx h0

/-- **`expintf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : ExpintSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m (logAny.runM m) from funext (anyFn_runM m)]
  have hL : LogAt (logAny.runM m) := Mathri.Special.F32.logAt_any _ m
  refine ⟨fun x hx h0 hl => ?_, fun x hx h0 h => (anyF_fin m hL hx h0).2 h, anyF_ends m _⟩
  rw [zpow_zero, one_mul]
  exact (anyF_fin m hL hx h0).1 hl

def certified : CertifiedExpintf where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Expint.F32.P0.Any.anyFn_spec"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := expintf
  onRun f a := match a with
    | .cr => False
    | .p n => ExpintSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofExpintf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Expint.F32.P0.Any.anyFn_spec"

/-- What `mathri_expintf_p0` runs outside round-to-nearest. -/
def altP0 : AltMode32 :=
  alt.alt (ofExpintf F32.P0.Gen.p0) rfl "Mathri.AnyMode32.alt_any"

/-- What `mathri_expintf_p0` without FMA runs there. -/
def altP0NoFma : AltMode32 :=
  alt.alt (ofExpintf F32.P0.Gen.p0NoFma) rfl "Mathri.AnyMode32.alt_any"

end Mathri.Special.Expint.F32.P0.Any
