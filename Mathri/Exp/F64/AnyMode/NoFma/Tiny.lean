/-
`[lo, hi]` around `e^x` for `2^-56 ≤ |x| < 2^-38` in any rounding mode (`tinyDirIR`), for `exp_in`
without FMA: the double `g` next to `1 + x` toward `1` comes from the rounding of `1 ± |x|`, moved by
a unit where the mode rounded away, so that `D = |x| - |g - 1|` is exact; then `e^x - g` is
`±D + x²/2 + …`, whose sign the sum has in every mode, `x²/2` split as `a²/2 + a·b + b²/2` with `a`
the high half of `|x|`, the first two exact.
-/
module

public import Mathri.F64.Hi26
public import Mathri.F64.EndsSIR
public import Mathri.F64.Mode
public import Mathri.Exp.F64.IN.Tiny
import Mathri.Exp.F64.IN.TinyErr
import Mathri.F64.Bits
import Mathri.IR.LinMode
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Word

@[expose] public noncomputable section

namespace Mathri.Exp.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The program -/

/-- The word of `0.5`. -/
def wHalfT : Nat := 0x3fe0000000000000
/-- The word of `2^-52`. -/
def wU52 : Nat := 0x3cb0000000000000

/-- `[lo, hi]` for `x ≥ 0`, from `[rest, ab, h2, b, a, ax, x]`. -/
def tinyPosIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "c" (.add64 (.f64 wOne64) (v# 5))
  (.let_ "r" (.sub64 (v# 0) (.f64 wOne64))
  -- [r, c, rest, ab, h2, b, a, ax, x]
  (.note (.rem "g = 1 + the multiple of 2^-52 at most |x|: c, moved down where it was rounded up") <|
  .let_ "g" (.isub (.bits64 (v# 1)) (.ite (.ult (.bits64 (v# 7))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.word 1#64) (.word 0#64)))
  -- [g, r, c, rest, ab, h2, b, a, ax, x]
  (.let_ "D" (.sub64 (v# 8) (.sub64 (.ofBits64 (v# 0)) (.f64 wOne64)))
  -- [D, g, r, c, rest, ab, h2, b, a, ax, x]
  (.note (.rem "s has the sign of e^x - (g + 2^-52)") <|
  .let_ "s" (.add64 (.add64 (.add64 (.sub64 (v# 0) (.f64 wU52)) (v# 6)) (v# 5)) (v# 4))
  (.let_ "n" (.ofBits64 (.iadd (v# 2) (.word 1#64)))
  (.let_ "e" (.bits64 (v# 1)) endsSIR))))))

/-- `[lo, hi]` for `x < 0`, from `[rest, ab, h2, b, a, ax, x]`. -/
def tinyNegIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "c" (.sub64 (.f64 wOne64) (v# 5))
  (.let_ "r" (.sub64 (.f64 wOne64) (v# 0))
  -- [r, c, rest, ab, h2, b, a, ax, x]
  (.note (.rem "g = 1 - the multiple of 2^-53 at most |x|: c, moved up where it was rounded down") <|
  .let_ "g" (.iadd (.bits64 (v# 1)) (.ite (.ult (.bits64 (v# 7))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.word 1#64) (.word 0#64)))
  -- [g, r, c, rest, ab, h2, b, a, ax, x]
  (.let_ "D" (.sub64 (v# 8) (.sub64 (.f64 wOne64) (.ofBits64 (v# 0))))
  -- [D, g, r, c, rest, ab, h2, b, a, ax, x]
  (.note (.rem "s has the sign of e^x - g") <|
  .let_ "s" (.add64 (.add64 (.sub64 (v# 6) (v# 0)) (v# 5)) (v# 4))
  (.let_ "n" (.ofBits64 (v# 2))
  (.let_ "e" (.bits64 (v# 1)) endsSIR))))))

/-- The enclosure for tiny `x`. -/
def tinyDirIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Tiny |x|: e^x = 1 + x + x^2/2 + ..., with |x| = a + b split at 27 bits") <|
  .let_ "ax" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.let_ "a" (hi26IR (v# 0))
  (.let_ "b" (.sub64 (v# 1) (v# 0))
  -- [b, a, ax, x]
  (.let_ "h2" (.mul64 (.mul64 (v# 1) (v# 1)) (.f64 wHalfT))
  (.let_ "ab" (.mul64 (v# 2) (v# 1))
  -- [ab, h2, b, a, ax, x]
  (.let_ "rest" (.add64 (.mul64 (.mul64 (v# 2) (v# 2)) (.f64 wHalfT))
      (.mul64 (.mul64 (v# 4) (v# 4))
        (.mul64 (v# 5) (.add64 (.f64 Mathri.Exp.wC3t) (.mul64 (v# 5) (.f64 Mathri.Exp.wC4t))))))
  (.ite (.ult (.bits64 (v# 6)) (.word 0x8000000000000000#64)) tinyPosIR tinyNegIR))))))

/-! ## The model -/

section
variable (m : Mode) (x : Binary64)

/-- `|x|`. -/
def tdT : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat
def tdA : Binary64 := hi26 (tdT x)
def tdB : Binary64 := ExecFloat.Binary.sub (tdT x) (tdA x) m
def tdH : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (tdA x) (tdA x) m) (ExecFloat.Binary.ofNatBits wHalfT) m
def tdAB : Binary64 := ExecFloat.Binary.mul (tdA x) (tdB m x) m
def tdRest : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul (tdB m x) (tdB m x) m)
      (ExecFloat.Binary.ofNatBits wHalfT) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul (tdT x) (tdT x) m)
      (ExecFloat.Binary.mul x (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits Mathri.Exp.wC3t)
        (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits Mathri.Exp.wC4t) m) m) m) m) m

/-- `1 ± |x|`, rounded. -/
def tdC (pos : Bool) : Binary64 :=
  if pos then ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wOne64) (tdT x) m
  else ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne64) (tdT x) m
/-- `|c - 1|`. -/
def tdR (pos : Bool) : Binary64 :=
  if pos then ExecFloat.Binary.sub (tdC m x pos) (ExecFloat.Binary.ofNatBits wOne64) m
  else ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne64) (tdC m x pos) m
/-- `1` if the mode rounded away from `1`. -/
def tdUp (pos : Bool) : BitVec 64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tdT x))).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tdR m x pos)) &&& 0x7fffffffffffffff#64).toNat
  then 1#64 else 0#64
/-- The word of `g`. -/
def tdG (pos : Bool) : BitVec 64 :=
  if pos then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tdC m x pos)) - tdUp m x pos
  else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tdC m x pos)) + tdUp m x pos
/-- `D = |x| - |g - 1|`. -/
def tdD (pos : Bool) : Binary64 :=
  ExecFloat.Binary.sub (tdT x)
    (if pos then ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (tdG m x pos).toNat)
      (ExecFloat.Binary.ofNatBits wOne64) m
    else ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wOne64)
      (ExecFloat.Binary.ofNatBits (tdG m x pos).toNat) m) m
/-- The sum with the sign of `e^x - n`. -/
def tdS (pos : Bool) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.add
    (if pos then ExecFloat.Binary.add (ExecFloat.Binary.sub (tdD m x pos)
        (ExecFloat.Binary.ofNatBits wU52) m) (tdH m x) m
      else ExecFloat.Binary.sub (tdH m x) (tdD m x pos) m) (tdAB m x) m) (tdRest m x) m
/-- The double `n` next to `e^x`. -/
def tdN (pos : Bool) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if pos then tdG m x pos + 1#64 else tdG m x pos).toNat
/-- The ends. -/
def tdEnds (pos : Bool) : Binary64 × Binary64 :=
  endsSF (tdN m x pos) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tdS m x pos)))

/-- The model of `tinyDirIR`. -/
def tinyDir : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 then tdEnds m x true
  else tdEnds m x false

end

theorem tinyDirIR_evalM (m : Mode) (x : Binary64) :
    tinyDirIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((tinyDir m x).1, (tinyDir m x).2, ()) := by
  have h63 : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  have hE : ∀ Γ : List Ty, (endsSIR (Γ := Γ)).noRnd = true := fun _ => by
    simp only [endsSIR, Exp.noRnd, Bool.and_self]
  unfold tinyDirIR tinyDir
  simp only [Exp.evalM, Env.get, hi26IR, decide_eq_true_eq, h63]
  split
  · simp only [tinyPosIR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ (hE _), endsSIR_eval]
    rfl
  · simp only [tinyNegIR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ (hE _), endsSIR_eval]
    rfl

end Mathri.Exp.NoFmaAlt
