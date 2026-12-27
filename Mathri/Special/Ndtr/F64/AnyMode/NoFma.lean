/-
`mathri_ndtr_p5` outside round-to-nearest (`Mathri.AltMode64`): its own program in the caller's mode.
No FMA and no axiom (`Mathri.Special.Ndtr.p5_fin_mode`).
-/
module

public import Mathri.Special.Ndtr.F64.P5.Gen
public import Mathri.Special.Ndtr.Promise
public import Mathri.Promise.Alt64
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Ndtr.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Ndtr FloatLib.Floats

/-- `+inf`'s word: below it, the finite inputs. -/
def wFin : BitVec 64 := 0x7ff0000000000000#64

def anyFn : Fn1D := ⟨"mathri_ndtr_p5_any", ndtr64IR⟩

/-- The entry for `Mathri.Registry.altModes64`. -/
def p5 : AltMode64 where
  F := Ndtr.ndtr64
  onRun g := fun | .cr => Spec64CR g | .p n => Spec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Ndtr.of64 Ndtr.F64.P5.Gen.p5
  alt := anyFn
  bound := wFin
  anyMode m _ := by
    have h := Ndtr.F64.P5.Gen.p5.sound
    have fin : ∀ x : Binary64, alt64Cond wFin x → Fin64 x := by
      intro x h
      unfold alt64Cond at h
      rw [word64_abs_toNat] at h
      have h' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := h
      have := toNatBits_lt64 x
      exact (fin_iff_word64 x).2 (by omega)
    have key : ∀ g : Fn1D, g.run = Ndtr.F64.P5.Gen.p5.fn.run →
        Spec64 (g.runAlt64 anyFn wFin m) 5 := by
      intro g hg
      have off : ∀ x : Binary64, ¬ Fin64 x → g.runAlt64 anyFn wFin m x =
          Ndtr.F64.P5.Gen.p5.fn.run x := by
        intro x hx
        unfold Fn1D.runAlt64
        rw [ite_eq_right (fun h => hx (fin x h.2)), hg]
      have inf : ¬ Fin64 inf64 := fun h => by
        unfold inf64 at h
        have := sp64_fin_lt h; rw [sp64_inf_val] at this; omega
      have ninf : ¬ Fin64 ninf64 := fun h => by
        unfold ninf64 at h
        have := sp64_fin_lt h; rw [sp64_ninf_val] at this; omega
      have nanf : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ¬ Fin64 x := by
        intro x hx hf
        have := sp64_fin_lt hf
        have := sp64_nan_word hx
        omega
      obtain ⟨e1, e2, e3, e4⟩ := h
      refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
      · unfold Fn1D.runAlt64
        split_ifs
        · exact p5_fin_mode _ m hx
        · rw [hg]; exact e1 x hx
      · rw [off x (nanf x hx)]; exact e2 x hx
      · rw [off _ inf]; exact e3
      · rw [off _ ninf]; exact e4
    exact key _ rfl
  theorem_ := "Mathri.Special.Ndtr.F64.AnyMode.p5"

end Mathri.Special.Ndtr.F64.AnyMode
