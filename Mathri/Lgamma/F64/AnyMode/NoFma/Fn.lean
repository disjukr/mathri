/-
The ends of the range of the binary64 `lgamma` without FMA in the caller's rounding mode, from the
double-double of `log |x|` (`Mathri.Log.LFN.lfCoreNIR`, which both classes share):

* `2^-1022 ≤ |x| < 2^-70`: `lgamma x` is `-log |x|`, within `4|x|`;
* `2^70 ≤ x < 2^880`: `lgamma x` is `x (log x - 1)`, within `log x`, computed on the mantissa of `x`;
* `x ≥ 2^1015`: the overflow; `x ≤ -2^52`, a negative integer: `+∞` (not for `_cr`).

Elsewhere NaN (undecided). The three programs: `crFn` (`_cr`), `pnFn` (`_pN`), `inFn` (`_in`).
-/
module

public import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Log.F64.AnyMode.NoFma.Fn
public import Mathri.Tgamma.F64.AnyMode.NoFma.Fn
public import Mathri.Log.F64.CR.NoFma.Data
public import Mathri.F64.ModeEnds
public import Mathri.F64.TwoProdM
public import Mathri.Tgamma.F64.QuickIR

@[expose] public section

namespace Mathri.Lgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Tgamma FloatLib.Floats

/-- The tables and the polynomial of the kernel of `log`. -/
abbrev P : LFWords := Mathri.Log.F64.CR.FastData.P

/-- The constants of the kernel without FMA. -/
abbrev N : LFWordsN := Mathri.Log.F64.CR.NoFma.Data.N

/-- `2^-62`, the relative width of the tests. -/
def wE62 : Nat := 0x3c10000000000000

/-! ## The classes -/

/-- `2^-1022 ≤ |x| < 2^-70`, on the bits of `x`. -/
def tinyIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word 0x0010000000000000#64))
    (.word 0x3b80000000000000#64)

/-- `2^70 ≤ x < 2^880`. -/
def largeIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.bits64 x) (.word 0x4450000000000000#64)) (.word 0x32a0000000000000#64)

/-- `-∞ < x ≤ -2^52`: a negative integer. -/
def negIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.bits64 x) (.word 0xc330000000000000#64)) (.word 0x3cc0000000000000#64)

/-- `2^1015 ≤ x < ∞`. -/
def overIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.bits64 x) (.word 0x7f60000000000000#64)) (.word 0x0090000000000000#64)

/-! ## The kernel -/

/-- The context of the body of `lfCoreNIR` on `[|x|, x]`: `[l, v², h, …, |x|, x]`. -/
abbrev KCtx : List Ty :=
  [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u64, .u64,
    .f64, .f64]

/-- `(h, l, S)`: `lgamma x` is close to `(h + l)·S`. -/
def pairIR : Exp KCtx (.tup [.f64, .f64, .f64]) :=
  .ite (tinyIR (v# 17))
    (.note (.rem "Tiny: -log |x|.")
      (.tcons (.sub64 (.f64 0) (v# 2)) (.tcons (.sub64 (.f64 0) (v# 0))
        (.tcons (.f64 0x3ff0000000000000) .tnil))))
    (.note (.rem "\nLarge: x (log x - 1) = S (s h - s + s l), S a power of two and 1 <= s < 2.") <|
      .let_ "S" (.ofBits64 (.and (.bits64 (v# 17)) (.word 0x7ff0000000000000#64))) <|
      .let_ "s" (.ofBits64 (.or (.and (.bits64 (v# 18)) (.word 0x000fffffffffffff#64))
        (.word 0x3ff0000000000000#64))) <|
      .let_ "p" (.mul64 (v# 0) (v# 4)) <|
      .let_ "pe" (dkPCall (v# 1) (v# 5) (v# 0)) <|
      .unpack (names := ["q", "r"]) (f2sIR (v# 1) (.sub64 (.f64 0) (v# 2))) <|
      .tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (v# 2) (.mul64 (v# 4) (v# 6))))
        (.tcons (v# 5) .tnil)))

/-- Then `e` on `[l, h, …]`, the normalized double-double of `lgamma x`. -/
def bodyIR {T : Ty} (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: KCtx) T) :
    Exp KCtx T :=
  .unpack (names := ["H", "Lw", "S"]) pairIR <|
  .unpack (names := ["h1", "l1"]) (f2sIR (v# 2) (v# 1)) <|
  .let_ "H" (.mul64 (v# 1) (v# 2)) <|
  .let_ "L" (.mul64 (v# 1) (v# 3)) <|
  e

/-! ## The other classes and the ends -/

def nanIR {Γ : List Ty} : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)

def infIR {Γ : List Ty} : Exp Γ .f64 := .ofBits64 (.word 0x7ff0000000000000#64)

def nan2IR {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) := .tcons nanIR (.tcons nanIR .tnil)

/-- `MAX*MAX`: the overflow of the mode. -/
def ovfIR {Γ : List Ty} : Exp Γ .f64 := .mul64 (.f64 0x7fefffffffffffff) (.f64 0x7fefffffffffffff)

/-- `+∞`, which raises the division by zero. -/
def poleIR : Exp [.f64] .f64 := .flag .divByZero (.f64 0) infIR

def crNoIR : Exp [.f64] .f64 := .ite (overIR (v# 0)) ovfIR nanIR

def pnNoIR : Exp [.f64] .f64 :=
  .ite (negIR (v# 0)) poleIR
    (.ite (overIR (v# 0)) (.ite (.lt64 (.f64 0x3ff0000000000000) ovfIR) infIR nanIR) nanIR)

/-- The present `_in` raises neither the overflow nor the division by zero. -/
def inNoIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (negIR (v# 0)) (.tcons infIR (.tcons infIR .tnil))
    (.ite (overIR (v# 0)) (.tcons (.f64 0x7fefffffffffffff) (.tcons infIR .tnil)) nan2IR)

/-! ## The typical range

On `|x| < 4`, where the cells of `tgamma` without FMA apply, `lgamma x` is `log |s + t|` for their
double-double `s + t` of `Γ(x)`, `E` its relative width: the logarithm of `|s|` and `t / s`. -/

/-- `W < 31/32·2^-54·|h|` and `a ≠ 1`. -/
def gateIR {Γ : List Ty} (a W h : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 W (.mul64 (.ofBits64 (.and (.bits64 h) (.word 0x7fffffffffffffff#64)))
      (.f64 0x3c8f000000000000)))
    (.ite (.eq (.bits64 a) (.word 0x3ff0000000000000#64)) (.bconst false) (.bconst true))
    (.bconst false)

/-- The context of the body of `lfCoreNIR` on `[|s|, E, t, s, …]`. -/
abbrev TCtx : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Mathri.Tgamma.F64.AnyMode.NoFma.ECtx

/-- The double-double of `lgamma x` and the width of its error, then `fin` on `[W, l, h, …]` where
they are close enough, else `no`. -/
def tailIR {T : Ty} (fin : (Γ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Γ) T)
    (no : (Γ : List Ty) → Exp Γ T) : Exp TCtx T :=
  .let_ "c" (.div64 (v# 18) (v# 19)) <|
  .unpack (names := ["h", "l"]) (f2sIR (v# 3) (.add64 (v# 1) (v# 0))) <|
  .let_ "W" (.add64 (.add64 (.mul64 (v# 4) (.f64 (lnaW P)))
      (.mul64 (.ofBits64 (.and (.bits64 (v# 5)) (.word 0x7fffffffffffffff#64))) (.f64 lnaW67)))
    (.mul64 (v# 20) (.f64 0x3fdc28f5c28f5c29))) <|
  .ite (gateIR (v# 20) (v# 0) (v# 2)) (fin _) (no _)

/-- `tgamma`'s cells, then the logarithm of their double-double. -/
def typIR {T : Ty} (fin : (Γ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Γ) T)
    (no : (Γ : List Ty) → Exp Γ T) : Exp [.f64] T :=
  Mathri.Tgamma.F64.AnyMode.NoFma.kerIR
    (.let_ "a" (.ofBits64 (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)))
      (lfCoreNIR true P N (tailIR fin no))) no

/-! ## The program -/

/-- `|x| < 4`. -/
def smallIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word 0x4010000000000000#64)

/-- The kernel of `log` on `|x|` where `x` is tiny or large, `typ` where `|x| < 4`, else `no`. -/
def kerIR {T : Ty} (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: KCtx) T)
    (typ no : Exp [.f64] T) : Exp [.f64] T :=
  .ite (.ite (tinyIR (v# 0)) (.bconst true) (largeIR (v# 0)))
    (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
      (lfCoreNIR true P N (bodyIR e)))
    (.ite (smallIR (v# 0)) typ no)

/-- The rounding test of `_cr` on `[W, l, h]`. -/
def zivWIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If they \
      differ, return NaN (undecided).") <|
  .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `fixDD` on `[W, l, h]`. -/
def fixWIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "y" (.add64 (v# 2) (v# 1)) <|
  .let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) <|
  .add64 (v# 1) (.add64 (v# 0) (v# 0))

/-- `+∞` with the division by zero, for `_cr`. -/
def crPoleIR : Exp [.f64] .f64 := .ite (negIR (v# 0)) poleIR crNoIR

/-- `mathri_lgamma_cr` in the directed modes, without FMA. -/
def crFn : Fn1D :=
  ⟨"mathri_lgamma_cr_any", kerIR (zivDDNIR wE62) (typIR (fun _ => zivWIR) (fun _ => nanIR)) crPoleIR⟩

/-- `mathri_lgamma_pN` in the directed modes, without FMA. -/
def pnFn : Fn1D :=
  ⟨"mathri_lgamma_pn_any", kerIR fixDDIR (typIR (fun _ => fixWIR) (fun _ => nanIR)) pnNoIR⟩

/-- `mathri_lgamma_in` in the directed modes, without FMA. -/
def inFn : Fn1DI :=
  ⟨"mathri_lgamma_in", kerIR (endsDDIR wE62 nan2IR)
    (typIR (fun _ => Mathri.Log.endsWIR nan2IR) (fun _ => nan2IR)) inNoIR⟩

end Mathri.Lgamma.F64.AnyMode.NoFma
