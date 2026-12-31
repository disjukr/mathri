/-
`mathri_entr_p2` outside round-to-nearest (`Mathri.AltMode64`): `-x` times `log x` in the caller's mode
(within one ulp, `+0` at 1), one more rounding in that mode, within 4 ulp and without an axiom, on
`|x| < 2^1000`; from there up the program of round-to-nearest.
-/
module

public import Mathri.Special.Entr.F64.P2.Gen
public import Mathri.Special.Entr.Promise
public import Mathri.Special.Xlogy.F64.AnyMode
public import Mathri.Promise.Alt64
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Entr.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog Mathri.Special.Entr Mathri.Special.Entr.F64
  FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Special.Xlogy.F64.AnyMode (lnAny lnAnyIR lnAnyIR_evalM near)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The program of `mathri_entr_p2` outside round-to-nearest. -/
def anyFn : Fn1D := entrFn "_any" lnAnyIR "mathri_entr_p2_any"

theorem anyFn_runM (m : Mode) (x : Binary64) :
    anyFn.runM m x = shell (fun x => sprodM m (-x) (lnAny m x)) x := by
  have hk : (ekerIR "_any" lnAnyIR).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      sprodM m (-x) (lnAny m x) := by
    simp only [ekerIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux, sprodIR_evalM, lnAnyIR_evalM]
  have s : anyFn.runM m x =
      if decide ((wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then
        (ekerIR "_any" lnAnyIR).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
      else if decide ((0x7ff0000000000000#64).toNat < (wAbs x).toNat) then qnan
      else if decide (wAbs x = 0#64) then ExecFloat.Binary.ofNatBits (0#64).toNat
      else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat := rfl
  rw [s, hk]
  rfl

/-- **With the program of round-to-nearest from `|x| = 2^1000` up**, within 4 ulp in every mode of C. -/
theorem spec (c : CertifiedEntr) (hc : c.p = 2) (m : Mode) (hm : m.InC) :
    EntrSpec64 (c.fn.runAlt64 anyFn (BitVec.ofNat 64 wBig) m) 2 := by
  have hf := c.sound
  rw [hc] at hf
  by_cases hn : m = .nearest
  · have e : c.fn.runAlt64 anyFn (BitVec.ofNat 64 wBig) m = c.fn.run := funext fun x => by
      unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 hn)
    rw [e]; exact hf
  have hd := hm.resolve_left hn
  have he := shell_ends (fun x => sprodM m (-x) (lnAny m x))
  have pick : ∀ x, c.fn.runAlt64 anyFn (BitVec.ofNat 64 wBig) m x =
        shell (fun x => sprodM m (-x) (lnAny m x)) x ∨
      c.fn.runAlt64 anyFn (BitVec.ofNat 64 wBig) m x = c.fn.run x := fun x => by
    unfold Fn1D.runAlt64
    split_ifs
    · exact .inl (anyFn_runM m x)
    · exact .inr rfl
  obtain ⟨hfc, e1, e2, e3, e4, e5⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5⟩ := he
  refine ⟨fun x fx hx => ?_, fun x h => ?_, fun x a b => ?_, fun x a b => ?_, ?_, ?_⟩
  · unfold Fn1D.runAlt64
    split_ifs with k
    swap
    · exact hfc x fx hx
    rw [anyFn_runM]
    unfold shell
    rw [ite_eq_left (decide_eq_true ((main_iff' x).2 ⟨fx, hx⟩))]
    have big : |val (-x)| ≤ 2 ^ 1000 := by
      have h1 := k.2
      unfold alt64Cond at h1
      rw [word64_abs_toNat, show (BitVec.ofNat 64 wBig).toNat = wBig from rfl] at h1
      have := (word_cmp fx (c := wBig) (by decide)).1 h1
      rw [show wordAbs wBig = 2 ^ 1000 by unfold wordAbs wBig; norm_num] at this
      rw [val_neg fx, abs_neg]; exact this.le
    have := sprodM_close m (neg_fin fx) big (near hd x fx hx)
    rwa [val_neg fx, neg_mul] at this
  · rcases pick x with k | k <;> rw [k]
    exacts [g1 x h, e1 x h]
  · rcases pick x with k | k <;> rw [k]
    exacts [g2 x a b, e2 x a b]
  · rcases pick x with k | k <;> rw [k]
    exacts [g3 x a b, e3 x a b]
  · rcases pick inf64 with k | k <;> rw [k]
    exacts [g4, e4]
  · rcases pick ninf64 with k | k <;> rw [k]
    exacts [g5, e5]

/-- The entry for the program `c` of `mathri_entr_p2`. -/
def altOf (c : CertifiedEntr) (hc : c.p = 2) (thm : String) : AltMode64 where
  F := Mathri.Special.Entr.entr
  onRun g := fun | .cr => EntrSpec64CR g | .p n => EntrSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofEntr c
  alt := anyFn
  bound := BitVec.ofNat 64 wBig
  anyMode m hm := by
    change (match (ofEntr c).acc with
      | .cr => EntrSpec64CR (c.fn.runAlt64 anyFn (BitVec.ofNat 64 wBig) m)
      | .p n => EntrSpec64 (c.fn.runAlt64 anyFn (BitVec.ofNat 64 wBig) m) n)
    rw [show (ofEntr c).acc = .p 2 by unfold ofEntr; rw [← hc]]
    exact spec c hc m hm
  theorem_ := thm

/-- With FMA. -/
def alt : AltMode64 := altOf P2.Gen.certified rfl "Mathri.Special.Entr.F64.AnyMode.alt"

/-- Without FMA. -/
def altNoFma : AltMode64 := altOf P2.Gen.noFma rfl "Mathri.Special.Entr.F64.AnyMode.altNoFma"

end Mathri.Special.Entr.F64.AnyMode
