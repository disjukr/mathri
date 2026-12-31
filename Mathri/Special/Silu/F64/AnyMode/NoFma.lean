/-
`mathri_silu_p3` outside round-to-nearest (`anyFn`), without FMA and with no change of the mode:
the program of `mathri_silu_p3` with NaN on `-760 ≤ x < -689`, where its two products leave no room
for a full ulp each, and on `±∞` and NaN; there `mathri_silu_p3` goes on in round-to-nearest
(`Mathri.TryMode`). No axiom.
-/
module

public import Mathri.Special.Silu.F64.P3.Gen
public import Mathri.Promise.Try
public import Mathri.Promise.AltDir64
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.Silu.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Silu Mathri.Special.Silu.F64 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The program. -/
def anyIR (T : List (BitVec 64)) : Exp [.f64] .f64 :=
  .note (.rem "NaN: mathri_silu_p3 goes on in round-to-nearest (+-inf, NaN, -760 <= x < -689).") <|
  -- ax: [ax, x]
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.word 0x7fefffffffffffff#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
  .ite (.eq (v# 0) (.word 0#64)) (v# 1) <|
  .ite (.lt64 (.f64 w689) (v# 1)) (v# 1) <|
  .ite (.lt64 (v# 1) (.f64 wM689))
    (.ite (.lt64 (v# 1) (.f64 wM760)) (.f64 0x8000000000000000)
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.div64 (v# 1) (.add64 (.f64 wOne) (.let_ "" (.neg64 (v# 1)) (Exp.expEIR T))))

def anyFn : Fn1D := ⟨"mathri_silu_p3_any", anyIR T512⟩

/-- The model in the mode `m`. -/
noncomputable def anyD (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if (0x7fefffffffffffff#64).toNat < ax.toNat then altNaN64
  else if ax = 0#64 then x
  else if ExecFloat.Binary.ofNatBits w689 < x then x
  else if x < ExecFloat.Binary.ofNatBits wM689 then
    if x < ExecFloat.Binary.ofNatBits wM760 then ExecFloat.Binary.ofNatBits 0x8000000000000000
    else altNaN64
  else div64M m x (add64M m (f64w wOne) (Exp.expE T m (-x)))

theorem anyFn_runM (m : Mode) (x : Binary64) : anyFn.runM m x = anyD T512 m x := by
  unfold Fn1D.runM anyFn anyIR anyD altNaN64
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Exp.expEIR_evalM]

/-- What `anyFn` returns, where it is not NaN. -/
theorem any_spec (m : Mode) (x : Binary64) :
    anyFn.runM m x = altNaN64 ∨
      (Fin64 x ∧ (val x = 0 → anyFn.runM m x = x) ∧ Fin64 (anyFn.runM m x) ∧
        |val (anyFn.runM m x) - silu (val x)| ≤ 2 ^ (3 : ℤ) * ulp (silu (val x))) := by
  rw [anyFn_runM]
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have h7 : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  obtain ⟨-, -, ⟨f3, v3⟩, ⟨f4, v4⟩, ⟨f5, v5⟩⟩ := consts
  unfold anyD
  dsimp only
  by_cases hn : (0x7fefffffffffffff#64).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat
  · exact .inl (ite_eq_left hn)
  rw [ite_eq_right hn]
  have hx : Fin64 x := (fin_iff_word64 x).2 (by rw [h7, hax] at hn; omega)
  by_cases hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64
  · rw [ite_eq_left hz]
    have hv0 : val x = 0 := by
      have := congrArg BitVec.toNat hz
      rw [hax] at this
      exact (val_word_sign x hx).2.2.2 this
    refine .inr ⟨hx, fun _ => rfl, hx, ?_⟩
    rw [hv0, silu_zero, sub_zero, abs_zero]
    have := ulp64_ge_min 0
    have h9 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    exact mul_nonneg (by positivity) (h9.le.trans this)
  rw [ite_eq_right hz]
  have nz : val x ≠ 0 := by
    intro h
    apply hz
    apply BitVec.eq_of_toNat_eq
    rw [hax, sp64_zero hx h]
    rfl
  by_cases h1 : 689 < val x
  · rw [ite_eq_left ((lt_iff f3 hx).2 (by rw [v3]; exact h1))]
    exact .inr ⟨hx, fun _ => rfl, hx, big_spec h1⟩
  rw [ite_eq_right (fun h => h1 (by have := (lt_iff f3 hx).1 h; rwa [v3] at this))]
  by_cases h2 : val x < -689
  · rw [ite_eq_left ((lt_iff hx f4).2 (by rw [v4]; exact h2))]
    by_cases h3 : val x < -760
    · rw [ite_eq_left ((lt_iff hx f5).2 (by rw [v5]; exact h3))]
      obtain ⟨f, v⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
      refine .inr ⟨hx, fun h => absurd h nz, f, ?_⟩
      rw [v]; push_cast; exact small_spec h3
    · exact .inl (ite_eq_right (fun h => h3 (by have := (lt_iff hx f5).1 h; rwa [v5] at this)))
  · rw [ite_eq_right (fun h => h2 (by have := (lt_iff hx f4).1 h; rwa [v4] at this))]
    push Not at h1 h2
    obtain ⟨f, e⟩ := main_spec false m hx (abs_le.2 ⟨h2, h1⟩)
    exact .inr ⟨hx, fun h => absurd h nz, f, e⟩

/-- **The two together** keep the promise of `p3`. -/
theorem try_spec (fm : Bool) (thm : String) (m : Mode) :
    SiluSpec64 (Kind.runTry .f64 (F64.P3.Gen.gen fm thm).fn anyFn m) 3 := by
  set f := (F64.P3.Gen.gen fm thm).fn with hf
  have key : ∀ x, Kind.runTry .f64 f anyFn m x = f.run x ∨
      (Fin64 x ∧ (val x = 0 → Kind.runTry .f64 f anyFn m x = x) ∧
        Fin64 (Kind.runTry .f64 f anyFn m x) ∧
        |val (Kind.runTry .f64 f anyFn m x) - silu (val x)| ≤
          2 ^ (3 : ℤ) * ulp (silu (val x))) := by
    intro x
    have e : Kind.runTry .f64 f anyFn m x =
        if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x) = false
        then anyFn.runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    rcases any_spec m x with c | c
    · rw [c] at h
      exact absurd h.2 (by decide +kernel)
    · exact .inr c
  have hs : SiluSpec64 f.run 3 := (F64.P3.Gen.gen fm thm).sound
  obtain ⟨h1, hnan, hi, hni, hz⟩ := hs
  have nonfin : ∀ x : Binary64, ¬ Fin64 x → Kind.runTry .f64 f anyFn m x = f.run x := fun x h =>
    (key x).resolve_right fun c => h c.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases key x with e | c
    · rw [e]; exact h1 x hx
    · exact c.2.2
  · rw [nonfin x (Mathri.F64.nan_not_fin hx)]; exact hnan x hx
  · rw [nonfin _ (by decide)]; exact hi
  · rw [nonfin _ (by decide)]; exact hni
  · rcases key x with e | c
    · rw [e]; exact hz x hx h0
    · exact c.2.1 h0

/-- What `mathri_silu_p3` runs outside round-to-nearest. -/
def altOf (fm : Bool) (thm : String) : TryMode :=
  ⟨silu64, fun g _ => fun
      | .cr => SiluSpec64CR g
      | .p n => SiluSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofSilu (F64.P3.Gen.gen fm thm), anyFn,
    fun m _ => try_spec fm thm m, "Mathri.Special.Silu.F64.AnyMode.try_spec"⟩

def alt : TryMode := altOf true "p3"

def altNoFma : TryMode := altOf false "p3NoFma"

end Mathri.Special.Silu.F64.AnyMode
