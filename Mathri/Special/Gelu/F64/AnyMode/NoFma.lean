/-
`mathri_gelu_p5` outside round-to-nearest (`Mathri.AltMode64`): its FMA-free program in the caller's
mode. No axiom (`Mathri.Special.Gelu.F64.geluD_fin`).
-/
module

public import Mathri.Special.Gelu.F64.P5.Gen
public import Mathri.Promise.Alt64
import Mathri.F64.Word
import Mathri.F64.Bits
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Gelu.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Gelu Mathri.Special.Gelu.F64 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `+inf`'s word: below it, the finite inputs. -/
def wFin : BitVec 64 := 0x7ff0000000000000#64

def anyFn : Fn1D :=
  ⟨"mathri_gelu_p5_any", geluIR false T512 F32.Data.words Mathri.Erfc.F64.Data.words⟩

/-- `±0·(1/2) = ±0`, in every mode. -/
private theorem zero_half (m : Mode) :
    mul64M m (ExecFloat.Binary.ofNatBits 0) (f64w wHalf) = ExecFloat.Binary.ofNatBits 0 ∧
    mul64M m (ExecFloat.Binary.ofNatBits 0x8000000000000000) (f64w wHalf) =
      ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
  constructor <;> apply Formats.BinaryInterchange.Configured.Family.toModel_injective <;>
    cases m <;> decide +kernel

/-- `anyFn` gives `±0` for `±0`, in every mode. -/
private theorem any_zero (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    anyFn.runM m x = x := by
  have hz := sp64_zero hx h0
  have hw := toNatBits_lt64 x
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have k1 : (BitVec.ofNat 64 wLo).toNat = 0x3c80000000000000 := by decide
  unfold anyFn
  rw [geluIR_runM]
  unfold geluD
  dsimp only
  rw [hax, k1, ite_eq_left (by omega)]
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by
    omega
  rcases this with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact (zero_half m).1
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact (zero_half m).2

/-- The entry of the program with FMA (`fm`) or without. -/
def altOf (fm : Bool) (thm : String) : AltMode64 where
  F := Gelu.gelu64
  onRun g := fun | .cr => GeluSpec64CR g | .p n => GeluSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Gelu.ofGelu (Gelu.F64.P5.Gen.gen fm thm)
  alt := anyFn
  bound := wFin
  anyMode m _ := by
    have h := (Gelu.F64.P5.Gen.gen fm thm).sound
    have fin : ∀ x : Binary64, alt64Cond wFin x → Fin64 x := by
      intro x h
      unfold alt64Cond at h
      rw [word64_abs_toNat] at h
      have h' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := h
      have := toNatBits_lt64 x
      exact (fin_iff_word64 x).2 (by omega)
    have key : ∀ g : Fn1D, g.run = (Gelu.F64.P5.Gen.gen fm thm).fn.run →
        GeluSpec64 (g.runAlt64 anyFn wFin m) 5 := by
      intro g hg
      have off : ∀ x : Binary64, ¬ Fin64 x → g.runAlt64 anyFn wFin m x =
          (Gelu.F64.P5.Gen.gen fm thm).fn.run x := by
        intro x hx
        unfold Fn1D.runAlt64
        rw [ite_eq_right (fun h => hx (fin x h.2)), hg]
      have nanf : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ¬ Fin64 x := by
        intro x hx hf
        have := sp64_fin_lt hf
        have := sp64_nan_word hx
        omega
      obtain ⟨e1, e2, e3, e4, e5⟩ := h
      refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
      · unfold Fn1D.runAlt64
        split_ifs
        · unfold anyFn; rw [geluIR_runM]; exact geluD_fin false m hx
        · rw [hg]; exact e1 x hx
      · rw [off x (nanf x hx)]; exact e2 x hx
      · rw [off _ (by decide)]; exact e3
      · rw [off _ (by decide)]; exact e4
      · unfold Fn1D.runAlt64
        split_ifs
        · exact any_zero m hx h0
        · rw [hg]; exact e5 x hx h0
    exact key _ rfl
  theorem_ := "Mathri.Special.Gelu.F64.AnyMode.p5"

/-- The entry for `Mathri.Registry.altModes64`. -/
def p5 : AltMode64 := altOf true "p5"

/-- The entry for `Mathri.Registry.altModes64NoFma`. -/
def p5NoFma : AltMode64 := altOf false "p5NoFma"

end Mathri.Special.Gelu.F64.AnyMode
