/-
The binary32 `rerf`, `1/erf x`, correctly rounded, and its interval version, as programs around one binary64
core on the cells of `mathri_erff_cr` (`Mathri.Erf.estKer`, docs/rerf.md):

    1858553·2^-149 ≤ |x| < 31/8     N/K, K the polynomial of the cell of x, near erf x; N = 1, but
                                    1 + 2^-52 for the one input whose quotient would be a midpoint
    |x| < 1858553·2^-149            ±2^200: the result overflows
    |x| ≥ 31/8                      ±(1 + 2^-30)

`mathri_rerff_cr` rounds the core once, `mathri_rerff_in` takes its ends (`Mathri.F32.tail2IR`). `±0`, `±∞`
and NaN are exact in the second.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.F32.EndsSelEx
public import Mathri.Tgamma.F32.Model
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Rerf.F32

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats
open Mathri.F32 (Ends32 tail2FM tail2IR tail2IR_evalM)
open Mathri.Tgamma (wHuge)

/-- The first word whose `1/erf` is not past `2^128`, and the word of `31/8`. -/
def wF : ℕ := 0x001c5bf9
def wHi : ℕ := 0x40780000

/-- The input with the numerator `1 + 2^-52`. -/
def exW : BitVec 32 := 0x3c2f51e8#32

/-- `1`, `1 + 2^-52` and `1 + 2^-30`. -/
def w1 : ℕ := 0x3ff0000000000000
def wN1 : ℕ := 0x3ff0000000000001
def wFar : ℕ := 0x3ff0000000400000

/-- The cells of `erff`. -/
abbrev W (f : Bool) (T : List (BitVec 64)) : EstW := ⟨4, 62, 125, T, f⟩

/-! ## The models -/

/-- The quotient. -/
def quotF (f : Bool) (T : List (BitVec 64)) (x : Binary32) (ax : BitVec 32) : Binary64 :=
  (if ax = exW then f64w wN1 else f64w w1) / estKer (W f T) x

/-- Off the cells, with the sign of the word `ux`. -/
def farF (ux ax : BitVec 32) : Binary64 :=
  let a := if ax.toNat < wF then f64w wHuge else f64w wFar
  if ux.toNat < 2 ^ 31 then a else -a

/-- Whether the cells serve `ax`. -/
abbrev Main (ax : BitVec 32) : Prop := (ax - BitVec.ofNat 32 wF).toNat < wHi - wF

/-- The model of `mathri_rerff_cr`. -/
def crF (f : Bool) (T : List (BitVec 64)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if Main ax then rndM .nearest (quotF f T x ax)
  else if 0x7f800000 < ax.toNat then x + x else rndM .nearest (farF ux ax)

/-- The special results, exact. -/
def exactF (x : Binary32) (ux ax : BitVec 32) : Binary32 :=
  if ax = 0#32 then ExecFloat.Binary.ofNatBits (ux ||| 0x7f800000#32).toNat
  else if ax = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (ux ^^^ 0x40000000#32).toNat
  else x + x

/-- The model of `mathri_rerff_in`. -/
def inF (f : Bool) (T : List (BitVec 64)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if Main ax then tail2FM .nearest (quotF f T x ax)
  else if (ax - 1#32).toNat < 0x7f7fffff then tail2FM .nearest (farF ux ax)
  else (exactF x ux ax, exactF x ux ax, ())

/-! ## The programs -/

/-- The quotient, on `[ax, ux, x]`. -/
def quotIR (f : Bool) (T : List (BitVec 64)) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem
      "s = x + 1.5*2^19 holds 16*x, rounded, in its low bits: the cell i of erf, and h = x - its \
          center, exact.") <|
  .let_ "s" (.add (v# 2) (.f32 (magW 4))) <|
  .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 (magW 4 - 62)))) <|
  .let_ "h" (.ext (.sub (v# 4) (.sub (v# 1) (.f32 (magW 4))))) <|
  .let_ "e" (estIR f T) <|
  -- [e, h, i, s, ax, ux, x]
  .note (.rem "1/erf(x); at one input 1/e is a midpoint of floats, and 1 + 2^-52 moves it to its side.") <|
  .let_ "n" (.ite (.eq (v# 4) (.word exW)) (.f64 wN1) (.f64 w1)) <|
  .div64 (v# 0) (v# 1)

/-- Off the cells, on `[ax, ux, x]`. -/
def farIR : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "The overflow near 0; 1 < 1/erf(|x|) < 1 + 2^-24 from 31/8 on.") <|
  .let_ "a" (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wF))) (.f64 wHuge) (.f64 wFar)) <|
  .ite (.ult (v# 2) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))

/-- The test of the cells, on `[ax, ux, x]`. -/
def mainIR : Exp [.u32, .u32, .f32] .bool :=
  .expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 32 wF))) (.word (BitVec.ofNat 32 (wHi - wF)))) true

/-- The words of `x` and `|x|` in front of a body. -/
def wordsIR {t : Ty} (b : Exp [.u32, .u32, .f32] t) : Exp [.f32] t :=
  .let_ "ux" (.bits (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) b

/-- `mathri_rerff_cr`. -/
def crFn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1 :=
  ⟨name, wordsIR <|
    .ite mainIR (.rnd (quotIR f T))
      (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.add (v# 2) (v# 2)) (.rnd farIR))⟩

/-- `mathri_rerff_in`. -/
def inFn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1I :=
  ⟨name, wordsIR <|
    .ite mainIR (.let_ "y" (quotIR f T) tail2IR) <|
    .ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) (.let_ "y" farIR tail2IR) <|
    .note (.rem "+-inf at +-0, +-1 at +-inf, NaN at NaN.") <|
    .let_ "z" (.ite (.eq (v# 0) (.word 0#32)) (.ofBits (.or (v# 1) (.word 0x7f800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.xor (v# 1) (.word 0x40000000#32)))
        (.add (v# 2) (v# 2)))) <|
    .tcons (v# 0) (.tcons (v# 0) .tnil)⟩

private abbrev pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private theorem quotIR_eval (f : Bool) (T : List (BitVec 64)) (ax ux : BitVec 32) (x : Binary32) :
    (quotIR f T).evalM .nearest pool (.cons ax (.cons ux (.cons x .nil))) = quotF f T x ax := by
  rw [Exp.evalM_nearest]
  simp only [quotIR, Exp.evalP, Env.get, estIR_evalP, decide_eq_true_eq]
  rfl

private theorem farIR_eval (ax ux : BitVec 32) (x : Binary32) :
    farIR.evalM .nearest pool (.cons ax (.cons ux (.cons x .nil))) = farF ux ax := by
  rw [Exp.evalM_nearest]
  simp only [farIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

/-- **`mathri_rerff_cr` is the model.** -/
theorem crFn_run (f : Bool) (T : List (BitVec 64)) (name : String) : (crFn f T name).run = crF f T := by
  funext x
  rw [← Fn1.runM_nearest]
  unfold crFn Fn1.runM crF wordsIR mainIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, quotIR_eval, farIR_eval]
  rfl

/-- **`mathri_rerff_in` is the model.** -/
theorem inFn_run (f : Bool) (T : List (BitVec 64)) (name : String) :
    (inFn f T name).run = fun x => ((inF f T x).1, (inF f T x).2.1) := by
  rw [← Fn1I.runM_nearest]
  funext x
  unfold inFn Fn1I.runM inF wordsIR mainIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, quotIR_eval, farIR_eval, tail2IR_evalM]
  rfl

end Mathri.Special.Rerf.F32
