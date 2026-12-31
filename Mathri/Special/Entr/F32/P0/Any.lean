/-
`mathri_entrf_p0_any` (`anyFn`): `entrf` within an ulp in every rounding mode, with no axiom: the
scalar `mathri_entrf_p0` (`cert0`), and what its SPMD versions run outside round-to-nearest: `-(x·log(x))` in binary64 in the caller's mode, rounded
to nearest on its words.
-/
module

public import Mathri.Special.Entr.F32.P0.Gen
public import Mathri.Special.Entr.Promise
public import Mathri.Special.F32.XLogAny32
public import Mathri.Special.F32.LogNear
import Mathri.Special.Entr.F32.P0.Spec
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Entr.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special.F32 Mathri.Special.Entr FloatLib.Floats
open Mathri.F32 (Fin32 val)

set_option exponentiation.threshold 2000

/-- `log` of the caller's mode. -/
def anyLog : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "log_any_nf"

/-- The kernel on `[x]`. -/
def kerIR : Exp [.f32] .f32 :=
  .let_ "" (.ext (v# 0))
  (.let_ "" (.neg64 (.mul64 (v# 0) (.call (ps := [.f64]) "log_any_nf" .hot anyLog.body
    (.tcons (v# 0) .tnil)))) (rsignWIR .zero))

def anyIR : Exp [.f32] .f32 :=
  .note (.rem "-x log(x) in binary64 in the current mode, rounded to float on its bits.") <|
  Mathri.Special.Entr.F32.shellIR "_any" kerIR

def anyFn : Fn1 := ⟨"mathri_entrf_p0_any", anyIR⟩

/-- The kernel in the mode `m`. -/
noncomputable def kerM (m : IR.Mode) (x : Binary32) : Binary32 :=
  rsignW (-(mul64M m (extM m x) (anyLog.runM m (extM m x))))

private theorem ite_evalM (m : IR.Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) {c' : Bool} {a' b' : t.denote}
    (hc : c.evalM m pool ρ = c') (ha : a.evalM m pool ρ = a') (hb : b.evalM m pool ρ = b') :
    (Exp.ite c a b).evalM m pool ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

theorem anyFn_runM (m : IR.Mode) (x : Binary32) :
    anyFn.runM m x = Mathri.Special.Entr.F32.shell (kerM m) x := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hp
  have hk : kerIR.evalM m pool (.cons x .nil) = kerM m x := by
    unfold kerIR kerM
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, rsignWIR_evalM]
    rfl
  have nr : ∀ {t : Ty} (e : Exp [.f32] t) (v : t.denote), e.noRnd = true →
      e.evalP pool (.cons x .nil) = v → e.evalM m pool (.cons x .nil) = v :=
    fun e v h he => by rw [Exp.evalM_of_noRnd m _ _ h]; exact he
  change (Mathri.Special.Entr.F32.shellIR "_any" kerIR).evalM m pool (.cons x .nil) = _
  unfold Mathri.Special.Entr.F32.shellIR Mathri.Special.Entr.F32.shell
  exact ite_evalM m pool _ _ _ _ (nr _ _ rfl rfl) hk
    (ite_evalM m pool _ _ _ _ (nr _ _ rfl rfl) (nr _ _ rfl rfl)
      (ite_evalM m pool _ _ _ _ (nr _ _ rfl rfl) (nr _ _ rfl rfl) (nr _ _ rfl rfl)))

/-- **`entrf` within an ulp** in every mode. -/
theorem anyFn_spec (m : IR.Mode) : EntrSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = Mathri.Special.Entr.F32.shell (kerM m) from funext (anyFn_runM m)]
  refine ⟨fun x fx hx => ?_, Mathri.Special.Entr.F32.shell_ends _⟩
  unfold Mathri.Special.Entr.F32.shell
  rw [ite_eq_left (decide_eq_true ((Mathri.Special.Entr.F32.main_iff' x).2 ⟨fx, hx⟩))]
  obtain ⟨fX, vX⟩ := extM_spec m fx
  obtain ⟨x1, x2⟩ := pos32_bounds fx hx
  obtain ⟨fL, hG, hL⟩ := logAt32 (logAt_any "log_any_nf" m) fX (by rw [vX]; exact x1)
    (by rw [vX]; exact x2.trans (by norm_num))
  rw [vX] at hG hL
  change F64.Fin64 (anyLog.runM m (extM m x)) at fL
  change |F64.val (anyLog.runM m (extM m x)) - _| ≤ _ at hL
  obtain ⟨f, e⟩ := prodW m fX fL (by rw [vX, abs_of_pos hx]; exact x2) hG (loose hL)
  rw [vX] at e
  unfold kerM Mathri.Special.Entr.value
  refine rsignW_spec (F64.neg_fin f) ?_
  rw [F64.val_neg f, show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring, abs_neg, abs_neg]
  refine e.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) (by norm_num))

/-! ## The registrations -/

def certified : CertifiedEntrf where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Entr.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

def alt : AnyMode32 where
  F := entrf
  onRun f a := match a with
    | .cr => EntrSpec32CR f
    | .p n => EntrSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofEntrf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Entr.F32.P0.Any.anyFn_spec"

def altP0 : AltMode32 := alt.alt (ofEntrf Gen.certified) rfl "Mathri.Special.Entr.F32.P0.Any.altP0"

def altP0NoFma : AltMode32 :=
  alt.alt (ofEntrf Gen.noFma) rfl "Mathri.Special.Entr.F32.P0.Any.altP0NoFma"

/-- The same program as the scalar `mathri_entrf_p0`: there it is faster than that of the SPMD versions,
`Gen`, whose logarithm is more accurate. -/
def cert0 : CertifiedEntrf :=
  { certified with
    fn := ⟨"mathri_entrf_p0", anyIR⟩
    theorem_ := "Mathri.Special.Entr.F32.P0.Any.cert0" }

def any0 : AnyMode32 :=
  { alt with
    impl := ofEntrf cert0
    anyMode := anyFn_spec }

end Mathri.Special.Entr.F32.P0.Any
