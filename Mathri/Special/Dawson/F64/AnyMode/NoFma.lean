/-
`mathri_dawson_p4` outside round-to-nearest (`Mathri.AltMode64`): its own program
(`Mathri.Special.Dawson.daFn`), in the caller's mode on every finite input, within `16` ulp, without
FMA and without an axiom: the kernel's bounds hold in every mode (`Mathri.Special.Dawson.daM_fin`).
-/
module

public import Mathri.Special.Dawson.F64.P4.Gen
public import Mathri.Special.Dawson.Promise
public import Mathri.Promise.Alt64
import Mathri.Special.Dawson.F64.P4.Spec
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Dawson.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Dawson FloatLib.Floats
open Mathri.Special.Dawson.F32.Data (Q words)

/-- The word of `+∞`: the alternative runs on every finite `x`. -/
def wFin : BitVec 64 := 0x7ff0000000000000#64

private theorem fin_cond {x : Binary64} : alt64Cond wFin x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wFin.toNat = 2047 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  exact ⟨fun h => (fin_iff_word64 x).2 (by omega), fun h => by have := (fin_iff_word64 x).1 h; omega⟩

/-- The program of `mathri_dawson_p4` outside round-to-nearest. -/
def anyFn : Fn1D := daFn Q words "mathri_dawson_p4_any"

/-- A program that keeps the promise, with the alternative in the directed modes. -/
theorem spec_alt (m : Mode) (g : Fn1D) (hg : DawsonSpec64 g.run 4) :
    DawsonSpec64 (g.runAlt64 anyFn wFin m) 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have alt : ∀ x : Binary64, alt64Cond wFin x → anyFn.runM m x = daM m Q words x := fun x _ =>
    daFn_runM m Q words _ x
  -- an input that is not finite takes the program of round-to-nearest
  have off : ∀ x : Binary64, ¬ Fin64 x → g.runAlt64 anyFn wFin m x = g.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    exact ite_eq_right (fun h => hx (fin_cond.1 h.2))
  have nan_fin : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ¬ Fin64 x := by
    intro x hx hf
    have := sp64_fin_lt hf
    have := sp64_nan_word hx
    omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · unfold Fn1D.runAlt64
    split_ifs with h
    · rw [alt x h.2]; exact daM_fin m hx
    · exact h1 x hx
  · rw [off x (nan_fin x hx)]; exact h2 x hx
  · rw [off inf64 (fun h => by
      have := sp64_fin_lt h; unfold inf64 at this; rw [sp64_inf_val] at this; omega)]
    exact h3
  · rw [off ninf64 (fun h => by
      have := sp64_fin_lt h; unfold ninf64 at this; rw [sp64_ninf_val] at this; omega)]
    exact h4
  · unfold Fn1D.runAlt64
    split_ifs with h
    · rw [alt x h.2]
      have hz := sp64_zero hx h0
      unfold daM
      dsimp only
      rw [word64_abs_toNat, hz, ite_eq_left (by norm_num), ite_eq_left (by unfold w27; norm_num)]
    · exact h5 x hx h0

/-- The entry for `Mathri.Registry.altModes64`. -/
def p4 : AltMode64 where
  F := Dawson.dawson64
  onRun g := fun | .cr => False | .p n => DawsonSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Dawson.ofDawson Dawson.F64.P4.Gen.p4
  alt := anyFn
  bound := wFin
  anyMode m _ := spec_alt m _ Dawson.F64.P4.Gen.p4.sound
  theorem_ := "Mathri.Special.Dawson.F64.AnyMode.p4"

end Mathri.Special.Dawson.F64.AnyMode
