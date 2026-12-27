/-
`mathri_atan2pif_in` outside round-to-nearest, in the caller's mode: the `TryIn` of
`Mathri.Atan2.F32.AnyMode.InFn` with `pi` (no FMA).
-/
module

public import Mathri.Promise.TryIn
public import Mathri.Atanpi.Promise
public import Mathri.Atan2.F32.AnyMode.InSpec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Atanpi.F32.Any

open Mathri.IR Mathri.Atan2.Any FloatLib.Floats
open Mathri.Atan2 (A2Ends)

/-- The `TryIn` of `mathri_atan2pif_in` without FMA. -/
def atan2pifTryIn : TryIn where
  F := Atanpi.atan2pifIn
  onRun := Atan2piSpec32In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn2I.runM_nearest f
    change Atan2piSpec32In f.run ↔ Atan2piSpec32In (f.runM .nearest)
    rw [e]
  fn := inFn true true "mathri_atan2pif_in"
  anyMode m f hf := by
    change Atan2piSpec32In (fun y x =>
      if ExecFloat.Binary.isNaN ((inFn true true "mathri_atan2pif_in").runM m y x).1
      then f y x else (inFn true true "mathri_atan2pif_in").runM m y x)
    have spec : ∀ y x : Binary32,
        ExecFloat.Binary.isNaN ((inFn true true "mathri_atan2pif_in").runM m y x).1 = true ∨
          F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
            F32.EnclX ((inFn true true "mathri_atan2pif_in").runM m y x).1
              ((inFn true true "mathri_atan2pif_in").runM m y x).2
              (atan2piR (F32.val y) (F32.val x)) := by
      intro y x
      rw [inFn_runM]
      exact in_spec true true m y x
    have key : ∀ y x : Binary32,
        ¬(F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0) →
        (if ExecFloat.Binary.isNaN ((inFn true true "mathri_atan2pif_in").runM m y x).1
          then f y x else (inFn true true "mathri_atan2pif_in").runM m y x) = f y x := by
      intro y x c
      rcases spec y x with n | s
      · exact ite_eq_left n
      · exact (c ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩).elim
    have nf : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬F32.Fin32 z := fun z hz f =>
      Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hz)
    -- the special values of either end
    have patch : ∀ (π : Binary32 × Binary32 → Binary32),
        A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
          ExecFloat.Binary.ofNatBits a2pw32 (fun y x => π (f y x)) →
        A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
          ExecFloat.Binary.ofNatBits a2pw32 (fun y x => π
            (if ExecFloat.Binary.isNaN ((inFn true true "mathri_atan2pif_in").runM m y x).1
              then f y x else (inFn true true "mathri_atan2pif_in").runM m y x)) := by
      intro π hπ
      obtain ⟨h1, h2, h3, h4, h5⟩ := hπ
      refine ⟨fun y x c => ?_, fun y x a b c => ?_, fun y x a b c d => ?_, fun y x a b c => ?_,
        fun y x a b => ?_⟩
      · dsimp only
        rw [key y x fun d => c.elim (fun n => nf y n d.1) fun n => nf x n d.2.1]
        exact h1 y x c
      · dsimp only
        rw [key y x fun d => d.2.2.1 b]; exact h2 y x a b c
      · dsimp only
        rw [key y x fun e => e.2.2.2 d]; exact h3 y x a b c d
      · dsimp only
        rw [key y x fun d => Bool.false_ne_true (c.1.symm.trans d.2.1)]; exact h4 y x a b c
      · dsimp only
        rw [key y x fun d => Bool.false_ne_true (a.1.symm.trans d.1)]; exact h5 y x a b
    refine ⟨fun y x hy hx y0 x0 => ?_, patch Prod.fst hf.2.1, patch Prod.snd hf.2.2⟩
    dsimp only
    split_ifs with n
    · exact hf.1 y x hy hx y0 x0
    · exact ((spec y x).resolve_left n).2.2.2.2
  theorem_ := "Mathri.Atanpi.F32.Any.atan2pifTryIn"

end Mathri.Atanpi.F32.Any
