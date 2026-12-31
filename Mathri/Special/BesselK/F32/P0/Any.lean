/-
`mathri_k0f_p0_any`, `mathri_k1f_p0_any`, `mathri_k2f_p0_any`, `mathri_k0ef_p0_any` and `mathri_k1ef_p0_any`
(`anyFn`): `K_n(x)` and `e^x·K_n(x)` within an ulp in every rounding mode, with no axiom, which the `p0` programs run
outside round-to-nearest: their scheme in binary64 in the caller's mode, around the `log` of that mode
(`Mathri.Special.F32.logAt_any`), then rounded to nearest on its words, `+∞` where the binary64 reaches the largest
finite binary32.
-/
module

public import Mathri.Special.BesselK.Promise
public import Mathri.Special.BesselK.F32.P0.Inst
public import Mathri.Special.BesselK.F32.Spec
public import Mathri.Special.BesselI.F32.Top
public import Mathri.Special.F32.AnyRnd
public import Mathri.Special.F32.LogAt
public import Mathri.Special.IR.Call1
public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Registry.Base
public import Mathri.F64.Mode
import Mathri.Special.F32.LogNear
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F64.Cvt
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

namespace Mathri.Special.BesselK.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.BesselI.F32 Mathri.Special.BesselK Mathri.Special.BesselK.F32
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-! ## The program -/

/-- The name of the calls of the logarithm. -/
def logName : String := "bessel_kf_log_any"

/-- The `log` of the caller's mode. -/
def logAny : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any logName

/-- `valF` around the `log` `L`, on `[a, ux, …]`. -/
def valAIR (L : Fn1D) (fma sc : Bool) (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 0x3f000000#32))
    (.let_ "v" (smIRW fma n Data.wG (aw n) (bw n) (call1 logName L (v# 1))) <|
      if sc then .mul64 (v# 0) (.let_ "ae" (v# 1) (Mathri.Exp.expEIR T512)) else v# 0)
    (if sc then kerIR fma n
     else .ite (.ult (v# 1) (.word 0x43000000#32))
      (.let_ "v" (kerIR fma n) (.mul64 (v# 0) (.let_ "ae" (.neg64 (v# 1)) (Mathri.Exp.expEIR T512))))
      (.f64 0))

/-- The program around the `log` `L`. -/
def anyIR (L : Fn1D) (fma sc : Bool) (n : ℕ) : Exp [.f32] .f32 :=
  .note (.rem "The scheme in binary64 in the current mode, rounded to nearest on its words.") <|
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.let_ "y" (.let_ "ux" (v# 0) (.let_ "a" (.ext (v# 2)) (valAIR L fma sc n))) topIR)
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))

/-! ## The model in a mode -/

/-- The program in the mode `m`, around the `log` `l`. -/
noncomputable def anyF (m : Mode) (l : Binary64 → Binary64) (fma sc : Bool) (n : ℕ) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then topF (valM m fma sc n (l (extM m x)) (extM m x) ux)
  else ExecFloat.Binary.ofNatBits (coldK ux).toNat

theorem valAIR_evalM (m : Mode) (L : Fn1D) (fma sc : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32)
    (ρ : Env Γ) : (valAIR L fma sc n).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) =
      valM m fma sc n (L.runM m a) a ux := by
  have hl : (call1 logName L (v# 1) : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (mul64M m a a) (.cons a (.cons ux ρ))) = L.runM m a := by
    simp only [call1, Exp.evalM, Env.get, Env.pushT, Fn1D.runM, List.reverseAux]
  have hs := smIRW_evalM m fma n Data.wG (aw n) (bw n) _ a _ _ hl
  unfold valAIR valM
  cases sc <;> simp only [Exp.evalM, Env.get, hs, kerIR_evalM, Mathri.Exp.expEIR_evalM, decide_eq_true_eq,
    Bool.false_eq_true, ite_true, ite_false]

theorem anyIR_runM (m : Mode) (name : String) (L : Fn1D) (fma sc : Bool) (n : ℕ) :
    (Fn1.mk name (anyIR L fma sc n)).runM m = anyF m (L.runM m) fma sc n := by
  funext x
  unfold anyIR Fn1.runM anyF coldK
  simp only [Exp.evalM, Env.get, valAIR_evalM, topIR_evalM, decide_eq_true_eq]
  split_ifs <;> rfl

/-! ## The promises -/

theorem anyF_near (m : Mode) {l : Binary64 → Binary64} (hL : Mathri.Special.F32.LogAt l) (fma sc : Bool) {n : ℕ}
    (hn : n ≤ 2) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    Pow.Close32 (anyF m l fma sc n x) ((if sc then keR n else kR n) (F32.val x)) 0 := by
  obtain ⟨hc, hw⟩ := pos_word hx hp
  obtain ⟨fa, va⟩ := extM_spec m hx
  have w1 := hw (0x3f000000#32).toNat (by decide +kernel)
  have w2 := hw (0x42000000#32).toNat (by decide +kernel)
  have w3 := hw (0x43000000#32).toNat (by decide +kernel)
  rw [wh] at w1
  rw [w32] at w2
  rw [w128] at w3
  have h128 : F32.val x ≤ 2 ^ 128 := by
    have := F32.abs_val_lt x hx
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast] at this
    exact (le_abs_self _).trans this.le
  have h149 := least hx hp
  unfold anyF
  dsimp only
  rw [ite_eq_left hc]
  have hlog : 1 / 2 ^ 150 ≤ val (extM m x) → val (extM m x) ≤ 1 / 2 → Fin64 (l (extM m x)) ∧
      |val (l (extM m x)) - Real.log (val (extM m x))| ≤ 1 / 2 ^ 32 * |Real.log (val (extM m x))| := by
    intro _ h2
    obtain ⟨f, e⟩ := hL _ fa (by rw [va]; exact h149)
    refine ⟨f, e.trans ?_⟩
    have l2 := Real.log_two_gt_d9
    have l2' := Real.log_two_lt_d9
    have p : 0 < val (extM m x) := by rw [va]; exact hp
    have up : Real.log (val (extM m x)) ≤ -Real.log 2 := by
      rw [← Real.log_inv]; exact Real.log_le_log p (h2.trans (by norm_num))
    have lo : -(149 * Real.log 2) ≤ Real.log (val (extM m x)) := by
      have := Real.log_le_log (by positivity) (show (1 : ℝ) / 2 ^ 149 ≤ val (extM m x) by rw [va]; exact h149)
      rw [one_div, Real.log_inv, Real.log_pow] at this
      exact_mod_cast this
    have n0 : Real.log (val (extM m x)) < 0 := by linarith only [up, l2]
    have U := F64.ulp_le_of_lt (v := Real.log (val (extM m x))) (E := 7) n0.ne (by norm_num) (by
      rw [abs_of_neg n0, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num]; linarith only [lo, l2'])
    rw [show (2 : ℝ) ^ ((7 : ℤ) - 53) = 1 / 2 ^ 46 by norm_num] at U
    rw [abs_of_neg n0]
    norm_num at U ⊢
    linarith only [U, up, l2]
  have h := val_specM m fma sc hn hlog fa (by rw [va]; exact h149) (by rw [va]; exact h128) (by rw [va]; exact w2.1)
    (by rw [va]; exact w2.2) (by rw [va]; exact w1.1) (by rw [va]; exact w1.2) (by rw [va]; exact w3.1)
    (by rw [va]; exact w3.2)
  rw [va] at h
  obtain ⟨h0, h | ⟨h, ht⟩⟩ := h
  · exact top_close h h0
  · rw [h]
    obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    have c : (d64 0) < (ExecFloat.Binary.ofNatBits wMax : Binary64) := by decide +kernel
    have ez : F32.rndWF (d64 0) = (ExecFloat.Binary.ofNatBits 0 : Binary32) := by decide +kernel
    obtain ⟨g, e⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [Rat.cast_zero] at e
    rw [← ez] at g e
    unfold topF
    rw [ite_eq_left c]
    left
    rw [zpow_zero, one_mul]
    refine ⟨g, ?_⟩
    rw [e, zero_sub, abs_neg, abs_of_nonneg h0]
    obtain ⟨c, c1, c2, -⟩ := F32.ulp_spec ((if sc then keR n else kR n) (F32.val x))
    rw [c2]
    exact ht.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) c1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c))

theorem anyF_ends (m : Mode) (l : Binary64 → Binary64) (fma sc : Bool) (n : ℕ) : Ends32 (anyF m l fma sc n) :=
  cold_ends fun x h => by unfold anyF; dsimp only; rw [ite_eq_right h]

/-- The program with FMA or without. -/
def anyFn (fma sc : Bool) (n : ℕ) (name : String) : Fn1 := ⟨name, anyIR logAny fma sc n⟩

theorem any_spec (m : Mode) (fma sc : Bool) {n : ℕ} (hn : n ≤ 2) (name : String) :
    Spec32 (if sc then keR n else kR n) ((anyFn fma sc n name).runM m) 0 := by
  rw [show (anyFn fma sc n name).runM m = anyF m (logAny.runM m) fma sc n from anyIR_runM m name logAny fma sc n]
  have hL : Mathri.Special.F32.LogAt (logAny.runM m) := Mathri.Special.F32.logAt_any _ m
  exact ⟨fun x hx hp => anyF_near m hL fma sc hn hx hp, anyF_ends m _ fma sc n⟩

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.BesselK.F32.P0.Inst

/-- `mathri_k0f_p0_any`. -/
def k0fFn (fm : Bool) : Fn1 := anyFn fm false 0 "mathri_k0f_p0_any"

theorem k0f_specM (fm : Bool) (m : Mode) : Spec32 (kR 0) ((k0fFn fm).runM m) 0 :=
  any_spec m fm false (by norm_num) _

def k0fCert (fm : Bool) : CertifiedKf 0 where
  fn := k0fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0fCert"
  sound := (funext (k0fFn fm).runM_nearest : (k0fFn fm).runM .nearest = (k0fFn fm).run) ▸
    k0f_specM fm .nearest

def k0fAlt (fm : Bool) : AnyMode32 where
  F := BesselK.k0f
  onRun f a := match a with
    | .cr => False
    | .p k => Spec32 (kR 0) f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofK0f (k0fCert fm)
  anyMode := k0f_specM fm
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0f_specM"

theorem k0f_alt_any (p : CertifiedKf 0) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 (kR 0) (p.fn.runAlt (k0fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact k0f_specM fm m

def k0fAltFma : AltMode32 where
  F := BesselK.k0f
  onRun := (k0fAlt true).onRun
  promise_iff := (k0fAlt true).promise_iff
  impl := ofK0f k0f_p0
  alt := k0fAlt true
  anyMode := k0f_alt_any k0f_p0 true rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0f_alt_any"

def k0fAltNoFma : AltMode32 where
  F := BesselK.k0f
  onRun := (k0fAlt false).onRun
  promise_iff := (k0fAlt false).promise_iff
  impl := ofK0f k0f_p0NoFma
  alt := k0fAlt false
  anyMode := k0f_alt_any k0f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0f_alt_any"

/-- `mathri_k1f_p0_any`. -/
def k1fFn (fm : Bool) : Fn1 := anyFn fm false 1 "mathri_k1f_p0_any"

theorem k1f_specM (fm : Bool) (m : Mode) : Spec32 (kR 1) ((k1fFn fm).runM m) 0 :=
  any_spec m fm false (by norm_num) _

def k1fCert (fm : Bool) : CertifiedKf 1 where
  fn := k1fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1fCert"
  sound := (funext (k1fFn fm).runM_nearest : (k1fFn fm).runM .nearest = (k1fFn fm).run) ▸
    k1f_specM fm .nearest

def k1fAlt (fm : Bool) : AnyMode32 where
  F := BesselK.k1f
  onRun f a := match a with
    | .cr => False
    | .p k => Spec32 (kR 1) f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofK1f (k1fCert fm)
  anyMode := k1f_specM fm
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1f_specM"

theorem k1f_alt_any (p : CertifiedKf 1) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 (kR 1) (p.fn.runAlt (k1fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact k1f_specM fm m

def k1fAltFma : AltMode32 where
  F := BesselK.k1f
  onRun := (k1fAlt true).onRun
  promise_iff := (k1fAlt true).promise_iff
  impl := ofK1f k1f_p0
  alt := k1fAlt true
  anyMode := k1f_alt_any k1f_p0 true rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1f_alt_any"

def k1fAltNoFma : AltMode32 where
  F := BesselK.k1f
  onRun := (k1fAlt false).onRun
  promise_iff := (k1fAlt false).promise_iff
  impl := ofK1f k1f_p0NoFma
  alt := k1fAlt false
  anyMode := k1f_alt_any k1f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1f_alt_any"

/-- `mathri_k2f_p0_any`. -/
def k2fFn (fm : Bool) : Fn1 := anyFn fm false 2 "mathri_k2f_p0_any"

theorem k2f_specM (fm : Bool) (m : Mode) : Spec32 (kR 2) ((k2fFn fm).runM m) 0 :=
  any_spec m fm false (by norm_num) _

def k2fCert (fm : Bool) : CertifiedKf 2 where
  fn := k2fFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k2fCert"
  sound := (funext (k2fFn fm).runM_nearest : (k2fFn fm).runM .nearest = (k2fFn fm).run) ▸
    k2f_specM fm .nearest

def k2fAlt (fm : Bool) : AnyMode32 where
  F := BesselK.k2f
  onRun f a := match a with
    | .cr => False
    | .p k => Spec32 (kR 2) f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofK2f (k2fCert fm)
  anyMode := k2f_specM fm
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k2f_specM"

theorem k2f_alt_any (p : CertifiedKf 2) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 (kR 2) (p.fn.runAlt (k2fFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact k2f_specM fm m

def k2fAltFma : AltMode32 where
  F := BesselK.k2f
  onRun := (k2fAlt true).onRun
  promise_iff := (k2fAlt true).promise_iff
  impl := ofK2f k2f_p0
  alt := k2fAlt true
  anyMode := k2f_alt_any k2f_p0 true rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k2f_alt_any"

def k2fAltNoFma : AltMode32 where
  F := BesselK.k2f
  onRun := (k2fAlt false).onRun
  promise_iff := (k2fAlt false).promise_iff
  impl := ofK2f k2f_p0NoFma
  alt := k2fAlt false
  anyMode := k2f_alt_any k2f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k2f_alt_any"

/-- `mathri_k0ef_p0_any`. -/
def k0efFn (fm : Bool) : Fn1 := anyFn fm true 0 "mathri_k0ef_p0_any"

theorem k0ef_specM (fm : Bool) (m : Mode) : Spec32 (keR 0) ((k0efFn fm).runM m) 0 :=
  any_spec m fm true (by norm_num) _

def k0efCert (fm : Bool) : CertifiedKef 0 where
  fn := k0efFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0efCert"
  sound := (funext (k0efFn fm).runM_nearest : (k0efFn fm).runM .nearest = (k0efFn fm).run) ▸
    k0ef_specM fm .nearest

def k0efAlt (fm : Bool) : AnyMode32 where
  F := BesselK.k0ef
  onRun f a := match a with
    | .cr => False
    | .p k => Spec32 (keR 0) f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofK0ef (k0efCert fm)
  anyMode := k0ef_specM fm
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0ef_specM"

theorem k0ef_alt_any (p : CertifiedKef 0) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 (keR 0) (p.fn.runAlt (k0efFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact k0ef_specM fm m

def k0efAltFma : AltMode32 where
  F := BesselK.k0ef
  onRun := (k0efAlt true).onRun
  promise_iff := (k0efAlt true).promise_iff
  impl := ofK0ef k0ef_p0
  alt := k0efAlt true
  anyMode := k0ef_alt_any k0ef_p0 true rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0ef_alt_any"

def k0efAltNoFma : AltMode32 where
  F := BesselK.k0ef
  onRun := (k0efAlt false).onRun
  promise_iff := (k0efAlt false).promise_iff
  impl := ofK0ef k0ef_p0NoFma
  alt := k0efAlt false
  anyMode := k0ef_alt_any k0ef_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k0ef_alt_any"

/-- `mathri_k1ef_p0_any`. -/
def k1efFn (fm : Bool) : Fn1 := anyFn fm true 1 "mathri_k1ef_p0_any"

theorem k1ef_specM (fm : Bool) (m : Mode) : Spec32 (keR 1) ((k1efFn fm).runM m) 0 :=
  any_spec m fm true (by norm_num) _

def k1efCert (fm : Bool) : CertifiedKef 1 where
  fn := k1efFn fm
  p := 0
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1efCert"
  sound := (funext (k1efFn fm).runM_nearest : (k1efFn fm).runM .nearest = (k1efFn fm).run) ▸
    k1ef_specM fm .nearest

def k1efAlt (fm : Bool) : AnyMode32 where
  F := BesselK.k1ef
  onRun f a := match a with
    | .cr => False
    | .p k => Spec32 (keR 1) f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofK1ef (k1efCert fm)
  anyMode := k1ef_specM fm
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1ef_specM"

theorem k1ef_alt_any (p : CertifiedKef 1) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 (keR 1) (p.fn.runAlt (k1efFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact k1ef_specM fm m

def k1efAltFma : AltMode32 where
  F := BesselK.k1ef
  onRun := (k1efAlt true).onRun
  promise_iff := (k1efAlt true).promise_iff
  impl := ofK1ef k1ef_p0
  alt := k1efAlt true
  anyMode := k1ef_alt_any k1ef_p0 true rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1ef_alt_any"

def k1efAltNoFma : AltMode32 where
  F := BesselK.k1ef
  onRun := (k1efAlt false).onRun
  promise_iff := (k1efAlt false).promise_iff
  impl := ofK1ef k1ef_p0NoFma
  alt := k1efAlt false
  anyMode := k1ef_alt_any k1ef_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselK.F32.P0.Any.k1ef_alt_any"

end Mathri.Special.BesselK.F32.P0.Any
