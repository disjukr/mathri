/-
A program of a binary64 and an integer with one exponent decided apart (`onN`): `n = 0`, where the result
is `1`, and for the correctly rounded ones `n = 1`, where it is exact or a single rounding, on which Ziv's
test cannot decide. The programs tried outside round-to-nearest leave neither to the slow path, which the
lanes of an SPMD version would all run for one of them.
-/
module

public import Mathri.Promise.Try
public import Mathri.F64.ModeOut
import Mathri.F64.Mode
import Mathri.Pow.F64.CR.LnWrap

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- `f`, but `e` for `n = k` where `g` holds, both on `[f's result, n, x]`. -/
def onN (k : BitVec 64) (g : Exp [.f64, .u64, .f64] .bool) (e : Exp [.f64, .u64, .f64] .f64) (f : Fn2ND) :
    Fn2ND :=
  ⟨f.name, .let_ "r" f.body (.ite (.eq (v# 1) (.word k)) (.ite g e (v# 0)) (v# 0))⟩

/-- `x` is positive and normal. -/
def xPos : Exp [.f64, .u64, .f64] .bool :=
  .ult (.isub (.bits64 (v# 2)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)

def oneE : Exp [.f64, .u64, .f64] .f64 := .f64 0x3ff0000000000000

section
variable {k : BitVec 64} {g : Exp [.f64, .u64, .f64] .bool} {e : Exp [.f64, .u64, .f64] .f64} {f : Fn2ND}
  {m : Mode} {x : Binary64} {n : BitVec 64}

theorem onN_runM : (onN k g e f).runM m x n =
    if n = k then
      if g.evalM m consts (.cons (f.runM m x n) (.cons n (.cons x .nil))) = true then
        e.evalM m consts (.cons (f.runM m x n) (.cons n (.cons x .nil))) else f.runM m x n
    else f.runM m x n := by
  simp only [onN, Fn2ND.runM, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem runTry_eq {c a : Fn2ND} : Kind.runTry .f64n c a m (x, n) =
    if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (a.runM m x n) = false then a.runM m x n else c.run x n := by
  unfold Kind.runTry Kind.isNaN Kind.runMD Kind.runD
  rfl

/-- Trying `onN` is running `c`, where `e` gives `c`'s result, or trying `f`. -/
theorem onN_try {c : Fn2ND}
    (H : n = k → ∀ r, g.evalM m consts (.cons r (.cons n (.cons x .nil))) = true →
      e.evalM m consts (.cons r (.cons n (.cons x .nil))) = c.run x n) :
    Kind.runTry .f64n c (onN k g e f) m (x, n) = c.run x n ∨
      Kind.runTry .f64n c (onN k g e f) m (x, n) = Kind.runTry .f64n c f m (x, n) := by
  rw [runTry_eq, runTry_eq, onN_runM]
  by_cases h : n = k
  swap
  · rw [ite_eq_right h]; exact .inr rfl
  rw [ite_eq_left h]
  by_cases hg : g.evalM m consts (.cons (f.runM m x n) (.cons n (.cons x .nil))) = true
  swap
  · rw [ite_eq_right hg]; exact .inr rfl
  rw [ite_eq_left hg, H h _ hg]
  exact .inl (ite_self _)

/-- `onN` is NaN or has a property that `f` has unless it is NaN, and `e`. -/
theorem onN_dir {P : Binary64 → Prop}
    (hf : ExecFloat.Binary.isNaN (f.runM m x n) = true ∨ P (f.runM m x n))
    (H : n = k → ∀ r, g.evalM m consts (.cons r (.cons n (.cons x .nil))) = true →
      P (e.evalM m consts (.cons r (.cons n (.cons x .nil))))) :
    ExecFloat.Binary.isNaN ((onN k g e f).runM m x n) = true ∨ P ((onN k g e f).runM m x n) := by
  rw [onN_runM]
  split_ifs with h hg
  · exact .inr (H h _ hg)
  · exact hf
  · exact hf

theorem xPos_spec {r : Binary64} (h : xPos.evalM m consts (.cons r (.cons n (.cons x .nil))) = true) :
    Fin64 x ∧ 0 < val x := by
  have h : (word64 x - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat :=
    of_decide_eq_true h
  have hl := (word64 x).isLt
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at h
  obtain ⟨fx, x0, -⟩ := LnCR.pz_x (x := x) (by omega) (by omega)
  exact ⟨fx, x0⟩

end

/-- A nonzero binary64 is itself rounded, in every mode. -/
theorem isRound_self (m : Mode) {x : Binary64} (fx : Fin64 x) (x0 : val x ≠ 0) :
    IsRound m (val x) x := by
  have e : Model.roundAt fmt (val x) m = val x := roundAtM_of_onGrid m (onGrid_val fx)
  unfold IsRound
  rw [e, ite_eq_left (show |val x| ≤ maxR from Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx)]
  exact ⟨fx, rfl, fun h => absurd h x0⟩

theorem oneE_spec (m : Mode) (r x : Binary64) (n : BitVec 64) :
    oneE.evalM m consts (.cons r (.cons n (.cons x .nil))) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 :=
  rfl

theorem isRound_one (m : Mode) :
    IsRound m 1 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) := by
  have h := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have v : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
    rw [h.2]; norm_num
  have := isRound_self m h.1 (by rw [v]; exact one_ne_zero)
  rwa [v] at this

end Mathri.Pow.F64.AnyMode
