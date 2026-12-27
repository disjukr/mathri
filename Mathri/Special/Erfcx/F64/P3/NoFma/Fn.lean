/-
The FMA-free binary64 `erfcx_p3` (`Mathri.Special.Erfcx.F64.P3.NoFma.p3`): a program that keeps the
promise in the caller's mode, whatever it is, on `erfc`'s pairs. No FMA.

    |x| < 2^-54:            y = 1
    |x| < 2^-30:            y = H + L                 H + L ~ erfc x   (`Mathri.Erfc.c64Tiny`)
    |x| < 7/16:             y = exp(x·x)·(H + L)      erf's kernel     (`Mathri.Erfc.c64Small`)
    7/16 ≤ x < 26:          y = Ph + Pl ~ erfcx x     `erfc`'s cells
    26 ≤ x < 2^30:          y = t + t·(w·P(w)),  t = C/x,  w = 32/x²,  C ~ 1/√π
    2^30 ≤ x:               y = C/x
    x² = p + e exactly, by Dekker's product:
    -95/16 < x ≤ -7/16:     y = exp(p)·(H + (L + (H + L)·e))
    -26 < x ≤ -95/16:       y = 2·(E + E·e), E = exp(p), since erfc x ~ 2
    -26.628… < x ≤ -26:     y = 2^65·(E + E·(e + δ)), E = exp(p - c), c = 64·log 2 + δ
    x ≤ -26.628…:           y = +∞
    +∞ → +0, -∞ → +∞, NaN → NaN
-/
module

public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Erfc.F64.Small
public import Mathri.Erfc.F64.Cell
public import Mathri.Erfc.F64.P0.Spec
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.Special.Erfcx.F64.Fn
import Mathri.Erf.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.NoFma

open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.IR Mathri.F64 Mathri.Special.Erfcx FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Ndtr (sqDDM sqDDIR sqDDM_spec)
open Mathri.Exp (expE expEIR expEIR_evalM expE_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Erf (e64KerIR e64KerIR_evalM e64KerM)
open Mathri.Erfc (c64CellM c64CellIR c64CellIR_evalM c64Cell_spec xB c64Tiny c64Small PairC
  c64Tiny_spec c64Small_spec wC1H)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `2^-54`, `2^-30`, `7/16`, `95/16` and `26` as word magnitudes. -/
def w54 : BitVec 64 := 0x3c90000000000000#64
def w30 : BitVec 64 := 0x3e10000000000000#64
def w716 : BitVec 64 := 0x3fdc000000000000#64
def w95 : BitVec 64 := 0x4017c00000000000#64
def w26 : BitVec 64 := 0x403a000000000000#64
def w230x : BitVec 64 := 0x41d0000000000000#64
def wOverx : BitVec 64 := 0x403aa0f4d2e063cf#64

/-- The pair of `erfc x`, `2^-30 ≤ |x|`, `-95/16 < x < 7/16`, then `k`. -/
def smallPairIR {t : Ty} (k : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .f64] t) :
    Exp [.u64, .u64, .f64] t :=
  .note (.rem "1 - erf(x) = H + L, erf(x) = s + l from the kernel of erf_p0.") <|
  .unpack (names := ["s", "l"]) (e64KerIR Mathri.Erf.F64.Data.words) <|
    .let_ "H" (.sub64 (.f64 Mathri.Erfc.wOne64) (v# 1)) <|
    .let_ "L" (.sub64 (.sub64 (.sub64 (.f64 Mathri.Erfc.wOne64) (v# 0)) (v# 2)) (v# 1)) k

def tinyIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "|x| < 2^-30: erfcx(x) ~ H + L = 1 - c1h*x.") <|
  .let_ "p" (.mul64 (.f64 wC1H) (v# 2)) <| .let_ "H" (.sub64 (.f64 Mathri.Erfc.wOne64) (v# 0)) <|
  .let_ "L" (.sub64 (.sub64 (.f64 Mathri.Erfc.wOne64) (v# 0)) (v# 1)) (.add64 (v# 1) (v# 0))

def midTailIR : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "erfcx(x) = exp(x^2)*erfc(x)") <|
  .mul64 (.let_ "" (.mul64 (v# 6) (v# 6)) (expEIR T512)) (.add64 (v# 1) (v# 0))

def negTailIR : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "x^2 = p + e exactly, erfcx(x) = exp(p)*exp(e)*erfc(x).") <|
  .unpack (names := ["p", "e"]) (.let_ "" (.ofBits64 (v# 4)) sqDDIR) <|
  -- [e, p, L, H, …]
  .mul64 (.let_ "" (v# 1) (expEIR T512))
    (.add64 (v# 3) (.add64 (v# 2) (.mul64 (.add64 (v# 3) (v# 2)) (v# 0))))

def smallIR : Exp [.u64, .u64, .f64] .f64 := smallPairIR midTailIR

def midIR : Exp [.u64, .u64, .f64] .f64 := smallPairIR negTailIR

def cellIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "7/16 <= x: erfc's cells give erfcx(x) = Ph + Pl itself.") <|
  .unpack (names := ["Ph", "Pl"]) (.let_ "" (v# 0) (c64CellIR Mathri.Erfc.F64.Data.words))
    (.add64 (v# 1) (v# 0))

def bigIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "x <= -95/16: erfc(x) ~ 2.") <|
  .unpack (names := ["p", "e"]) (.let_ "" (.ofBits64 (v# 0)) sqDDIR) <|
  .let_ "E" (.let_ "" (v# 1) (expEIR T512)) <|
  .let_ "t" (.add64 (v# 0) (.mul64 (v# 0) (v# 1))) (.add64 (v# 0) (v# 0))

/-- `64·log 2` on the grid of `p`, the excess of that over `64·log 2`, and `2^65`. -/
def wC64 : Nat := 0x40462e42fefa39f0
def wDC : Nat := 0x3cf950d871319ff0
def w265 : Nat := 0x4400000000000000

def asymCorrIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "26 <= x < 2^30: erfcx(x) = t + t*(w*P(w)), t = 1/(sqrt(pi)*x), w = 32/x^2.") <|
  .let_ "t" (.div64 (.f64 wISP) (v# 2)) <|
  .let_ "w" (.div64 (.f64 w32) (.mul64 (v# 3) (v# 3))) <|
  .add64 (v# 1) (.mul64 (v# 1) (.mul64 (v# 0) (hornerIR (v# 0) asymQ.tail)))

def farIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "2^30 <= x: erfcx(x) ~ 1/(sqrt(pi)*x).") <|
  .div64 (.f64 wISP) (v# 2)

def hugeIR : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "-26.62... < x <= -26: x^2 = p + e, erfcx(x) ~ 2*exp(x^2) = 2^65*exp(p - c + e + d).") <|
  .unpack (names := ["p", "e"]) (.let_ "" (.ofBits64 (v# 0)) sqDDIR) <|
  .let_ "E" (.let_ "" (.sub64 (v# 1) (.f64 wC64)) (expEIR T512)) <|
  .let_ "t" (.add64 (v# 0) (.mul64 (v# 0) (.add64 (v# 1) (.f64 wDC)))) <|
  .mul64 (v# 0) (.f64 w265)

/-- The program on the finite `x`, in `[ax, ux, x]`. -/
def bodyIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word w54)) (.f64 Mathri.Erfc.wOne64) <|
  .ite (.ult (v# 0) (.word w716)) (.ite (.ult (v# 0) (.word w30)) tinyIR smallIR) <|
  .ite (.ult (v# 1) (.word 0x8000000000000000#64))
    (.ite (.ult (v# 0) (.word w26)) cellIR (.ite (.ult (v# 0) (.word w230x)) asymCorrIR farIR)) <|
  .ite (.ult (v# 0) (.word wOverx))
    (.ite (.ult (v# 0) (.word w95)) midIR <| .ite (.ult (v# 0) (.word w26)) bigIR hugeIR)
    (.ofBits64 (.word 0x7ff0000000000000#64))

def ncIR : Exp [.f64] .f64 :=
  .note (.rem "erfcx(x), in every rounding mode. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) bodyIR <|
  .ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The program. -/
def fn : Fn1D := ⟨"mathri_erfcx_p3", ncIR⟩

/-- The same program as what the directed modes run, with no change of mode. -/
def anyFn : Fn1D := ⟨"mathri_erfcx_p3_any", ncIR⟩

/-! ## The model -/

/-- `exp(x·x)·(H + L)`. -/
noncomputable def smallM (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (expE T512 m (mul64M m x x))
    (add64M m (c64Small m Mathri.Erf.F64.Data.words x).1 (c64Small m Mathri.Erf.F64.Data.words x).2)

noncomputable def midM (m : Mode) (x a : Binary64) : Binary64 :=
  let H := (c64Small m Mathri.Erf.F64.Data.words x).1
  let L := (c64Small m Mathri.Erf.F64.Data.words x).2
  mul64M m (expE T512 m (sqDDM m a).1)
    (add64M m H (add64M m L (mul64M m (add64M m H L) (sqDDM m a).2)))

noncomputable def bigM (m : Mode) (a : Binary64) : Binary64 :=
  let E := expE T512 m (sqDDM m a).1
  let t := add64M m E (mul64M m E (sqDDM m a).2)
  add64M m t t

noncomputable def cellM (m : Mode) (ax : BitVec 64) : Binary64 :=
  add64M m (c64CellM m Mathri.Erfc.F64.Data.words ax).1
    (c64CellM m Mathri.Erfc.F64.Data.words ax).2

noncomputable def asymCorrM (m : Mode) (x : Binary64) : Binary64 :=
  let t := div64M m (f64w wISP) x
  let w := div64M m (f64w w32) (mul64M m x x)
  add64M m t (mul64M m t (mul64M m w (hornerM m w asymQ.tail)))

noncomputable def hugeM (m : Mode) (a : Binary64) : Binary64 :=
  let E := expE T512 m (sub64M m (sqDDM m a).1 (f64w wC64))
  let t := add64M m E (mul64M m E (add64M m (sqDDM m a).2 (f64w wDC)))
  mul64M m t (f64w w265)

noncomputable def bodyM (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < w54.toNat then f64w Mathri.Erfc.wOne64
  else if ax.toNat < w716.toNat then
    (if ax.toNat < w30.toNat then add64M m (c64Tiny m x).1 (c64Tiny m x).2 else smallM m x)
  else if ux.toNat < (0x8000000000000000#64).toNat then
    (if ax.toNat < w26.toNat then cellM m ax
     else if ax.toNat < w230x.toNat then asymCorrM m x else div64M m (f64w wISP) x)
  else if ax.toNat < wOverx.toNat then
    (if ax.toNat < w95.toNat then midM m x (f64w ax.toNat)
     else if ax.toNat < w26.toNat then bigM m (f64w ax.toNat) else hugeM m (f64w ax.toNat))
  else f64w 0x7ff0000000000000

/-- **The model**, in the mode `m`. -/
noncomputable def ncM (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then bodyM m x
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w 0x7ff0000000000000)
  else f64w 0x7ff8000000000000

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem sq_evalM {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (sqDDIR (Γ := Γ)).evalM m pool (.cons a ρ) = ((sqDDM m a).1, (sqDDM m a).2, ()) := by
  simp only [sqDDIR, Exp.evalM, dkPCall_evalM, Env.get]
  rfl

variable (x : Binary64) (ax ux : BitVec 64)

private theorem tiny_evalM : tinyIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
    add64M m (c64Tiny m x).1 (c64Tiny m x).2 := rfl

private theorem cell_evalM : cellIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
    cellM m ax := by
  simp only [cellIR, cellM, Exp.evalM, c64CellIR_evalM, Env.pushT, List.reverseAux, Env.get]

private theorem big_evalM : bigIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
    bigM m (f64w ax.toNat) := by
  simp only [bigIR, bigM, Exp.evalM, sq_evalM, expEIR_evalM, Env.pushT, List.reverseAux, Env.get]

private theorem asym_evalM : asymCorrIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
    asymCorrM m x := by
  simp only [asymCorrIR, asymCorrM, Exp.evalM, hornerIR_evalM, Env.get]

private theorem far_evalM : farIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
    div64M m (f64w wISP) x := rfl

private theorem huge_evalM : hugeIR.evalM m pool (.cons ax (.cons ux (.cons x .nil))) =
    hugeM m (f64w ax.toNat) := by
  simp only [hugeIR, hugeM, Exp.evalM, sq_evalM, expEIR_evalM, Env.pushT, List.reverseAux, Env.get]

end

private theorem small_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    smallIR.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      smallM m x := by
  simp only [smallIR, smallPairIR, midTailIR, smallM, c64Small, Exp.evalM, e64KerIR_evalM,
    expEIR_evalM, Env.pushT, List.reverseAux, Env.get]

private theorem mid_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    midIR.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      midM m x (f64w (bits64 x &&& 0x7fffffffffffffff#64).toNat) := by
  simp only [midIR, smallPairIR, negTailIR, midM, c64Small, Exp.evalM, e64KerIR_evalM,
    sq_evalM, expEIR_evalM, Env.pushT, List.reverseAux, Env.get]

private theorem body_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    bodyIR.evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      bodyM m x := by
  unfold bodyIR bodyM
  simp only [Exp.evalM, tiny_evalM, small_evalM, cell_evalM, mid_evalM, big_evalM, asym_evalM,
    far_evalM, huge_evalM, Env.get, decide_eq_true_eq]
  rfl

theorem fn_runM (name : String) (m : Mode) (x : Binary64) :
    (⟨name, ncIR⟩ : Fn1D).runM m x = ncM m x := by
  unfold Fn1D.runM ncIR ncM
  simp only [Exp.evalM, body_evalM, Env.get, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]

end Mathri.Special.Erfcx.F64.P3.NoFma
