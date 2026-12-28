/-
The ends of the fast paths of the FMA-free interval versions of the binary64 powers in the caller's mode
(`Mathri.TryInF`): the two-ended rounding test (`Mathri.Expm1.endsW`, the test of `Mathri.F64.endsDD`) on the
`h + l` of the kernel of `Mathri.Pow.F64.AnyMode`, with the width of `_cr`'s test, NaN where undecided; and the
constant ends of a sure overflow or underflow and of a result next to `1`.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.TryEnds
public import Mathri.Pow.F64.AnyMode.Spec
public import Mathri.Pow.F64.AnyMode.NoFma.Ends
public import Mathri.F64.EnclNeg
import Mathri.Pow.F64.Far
import Mathri.F64.ModeEnds
import Mathri.F64.EndsZ
import Mathri.F64.EndsSIR
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (nanB endsW endsWIR endsWIR_evalM nanPIR)
open Mathri.Pow.F64.AnyMode.NoFma (sg)

set_option exponentiation.threshold 2200

/-! ## The test -/

/-- The two ends from `h + l`, on `[l, h, tl]`; NaN where undecided. -/
def inEndIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "The two ends from h + l, within w/h of x^y. NaN where undecided.") <|
  .let_ "w" (.mul64 (v# 1) (.add64 (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
      (.word 0x7fffffffffffffff#64))) (.f64 0x3ce8000000000000)) (.f64 0x3c40000000000000)))
    (endsWIR (v# 2))

/-- What `inEndIR` computes. -/
def inEndV (m : Mode) (h l tl : Binary64) : Binary64 × Binary64 :=
  endsW m (ExecFloat.Binary.mul h (zivE m tl) m) h l id

theorem inEndIR_evalM (m : Mode) {Γ : List Ty} (h l tl : Binary64) (ρ : Env Γ) :
    (inEndIR).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h (.cons tl ρ))) =
      ((inEndV m h l tl).1, (inEndV m h l tl).2, ()) := by
  simp only [inEndIR, Exp.evalM, Env.get, Mathri.Pow.ofBits_abs]
  exact endsWIR_evalM m _ _ _ _ _ id fun _ _ _ => rfl

/-- The ends are right wherever the lower one is not NaN. -/
theorem inEnd_encl (m : Mode) {V : ℝ} {h l tl : Binary64} (K : SgOK false V h l tl)
    (hn : ExecFloat.Binary.isNaN (inEndV m h l tl).1 = false) :
    EnclX (inEndV m h l tl).1 (inEndV m h l tl).2 V := by
  unfold inEndV endsW at hn ⊢
  split_ifs at hn ⊢ with hc
  swap
  · exact absurd hn (by decide +kernel)
  exact enclX_ends (endsDD_ok (nearDD_of_sg m K) hc)

/-- Out of the kernel's range the test fails. -/
theorem inEnd_nan (m : Mode) :
    ExecFloat.Binary.isNaN (inEndV m nanD (d64 0) (d64 0)).1 = true := by
  cases m <;> decide +kernel

/-! ## A sure overflow or underflow -/

/-- `[largest finite, +∞]` (`up`) or `[+0, 2^-1074]`, both negated where `neg`. -/
def bigV (neg up : Bool) : Binary64 × Binary64 :=
  if neg then
    (d64 (if up then 0xfff0000000000000 else 0x8000000000000001),
      d64 (if up then 0xffefffffffffffff else 0x8000000000000000))
  else
    (d64 (if up then 0x7fefffffffffffff else 0), d64 (if up then 0x7ff0000000000000 else 1))

/-- `bigV`, `neg` the word `sw` being nonzero, `up` the condition `u`. -/
def bigPIR {Γ : List Ty} (sw : Exp Γ .u64) (u : Exp Γ .bool) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "Past every binary64, or below every subnormal.") <|
  .ite (.eq sw (.word 0#64))
    (.tcons (.ite u (.f64 0x7fefffffffffffff) (.f64 0))
      (.tcons (.ite u (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 1)) .tnil))
    (.tcons (.ite u (.ofBits64 (.word 0xfff0000000000000#64)) (.f64 0x8000000000000001))
      (.tcons (.ite u (.f64 0xffefffffffffffff) (.f64 0x8000000000000000)) .tnil))

theorem bigPIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (sw : Exp Γ .u64) (u : Exp Γ .bool)
    (ρ : Env Γ) (neg up : Bool) (hs : (sw.evalM m pool ρ = 0#64) ↔ neg = false)
    (hu : u.evalM m pool ρ = up) :
    (bigPIR sw u).evalM m pool ρ = ((bigV neg up).1, (bigV neg up).2, ()) := by
  have c : (decide (sw.evalM m pool ρ = 0#64) = true) ↔ neg = false := by
    rw [decide_eq_true_eq]; exact hs
  change (if decide (sw.evalM m pool ρ = 0#64) = true then
      (if u.evalM m pool ρ = true then d64 0x7fefffffffffffff else d64 0,
        if u.evalM m pool ρ = true then d64 0x7ff0000000000000 else d64 1, ())
    else (if u.evalM m pool ρ = true then d64 0xfff0000000000000 else d64 0x8000000000000001,
      if u.evalM m pool ρ = true then d64 0xffefffffffffffff else d64 0x8000000000000000, ())) = _
  rw [hu]
  cases neg
  · rw [ite_eq_left (c.2 rfl)]
    cases up <;> rfl
  · rw [ite_eq_right (fun h => Bool.noConfusion (c.1 h))]
    cases up <;> rfl

private theorem pos_big {up : Bool} {X : ℝ} (hu : up = true → 1076 ≤ X) (hd : up = false → X ≤ -1076) :
    EnclX (bigV false up).1 (bigV false up).2 ((2 : ℝ) ^ X) := by
  cases up
  · exact Mathri.Pow.F64.low_in (hd rfl)
  · exact Mathri.Pow.F64.high_in (le_trans (by norm_num) (hu rfl))

theorem big_encl (neg : Bool) {up : Bool} {X : ℝ} (hu : up = true → 1076 ≤ X) (hd : up = false → X ≤ -1076) :
    EnclX (bigV neg up).1 (bigV neg up).2 (sg neg ((2 : ℝ) ^ X)) := by
  cases neg
  · exact pos_big hu hd
  have e : bigV true up = (-(bigV false up).2, -(bigV false up).1) := by
    cases up <;> decide +kernel
  rw [e]
  exact enclX_neg (pos_big hu hd)

end Mathri.Pow.F64.AnyMode
