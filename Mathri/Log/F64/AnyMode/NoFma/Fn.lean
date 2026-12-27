/-
The programs without FMA of every rounding mode of the binary64 `log`, `log2` and `log10`: the kernel
of `cr`'s FMA-free fast path (`Mathri.Log.LFN.lfCoreNIR`), every operation rounding in the caller's mode,
`h + l` within `w = v2·cW + |h|·2^-67` of the result, `cW` four times the constant of `cr`'s test with FMA.
From it:

* `lnaCRFn`: `h + (l - w)` if it is `h + (l + w)`, the result rounded in the mode, else NaN;
* `lnaPNFn`: `h + l` through `Mathri.F64.fixDD`, faithful;
* `lnaInFn`: the two ends, from the test and the sign of what `lb` lacks of `h + l`, else the accurate
  path of `_in` (integer arithmetic).
-/
module

public import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Log.F64.AnyMode.CrFn
public import Mathri.F64.ModeEnds
public import Mathri.F64.InShellM
public import Mathri.Log10.F64.Pow

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN FloatLib.Floats

set_option maxRecDepth 20000

/-- The word of `4·cE`. -/
def lnaW (P : LFWords) : Nat := P.cE + 0x0020000000000000

/-- `2^-67`. -/
def lnaW67 : Nat := 0x3bc0000000000000

/-- `52`. -/
def lnaW52 : Nat := 0x404a000000000000

/-- The width of the test, on `[l, v2, h, …]`. -/
def lnaWidthIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .add64 (.mul64 (v# 1) (.f64 (lnaW P))) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
    (.word 0x7fffffffffffffff#64))) (.f64 lnaW67))

/-- The width of the test, on `[l, h, _, v2, …]`. -/
def lnaWidthAtIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .add64 (.mul64 (v# 3) (.f64 (lnaW P))) (.mul64 (.ofBits64 (.and (.bits64 (v# 1))
    (.word 0x7fffffffffffffff#64))) (.f64 lnaW67))

/-- The test of `cr` on `[l, v2, h, …]`. -/
def lnaTestIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If \
      they differ, return NaN (undecided).") <|
    .let_ "w" (lnaWidthIR P)
  (.let_ "lb" (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- The condition of the kernel: `x` positive and normal. -/
def lnaNormIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.bits64 x) (.word wMinN)) (.word wNormW)

/-- `cr`: rounded in the mode, or NaN; `p2` for `log2`, whose powers of two are exact. -/
def lnaCRFn (e p2 : Bool) (P : LFWords) (N : LFWordsN) (name : String) : Fn1D :=
  ⟨name, .note (.rem "Positive normal x only; NaN (undecided) on all other inputs.") <|
    .ite (.expect (lnaNormIR (v# 0)) true)
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0)
        (if p2 then
          .ite (.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64))
            (.sub64 (.cvt64 (.shr (.bits64 (v# 0)) 52)) (.f64 0x408ff80000000000))
            (lfCoreNIR e P N (lnaTestIR P))
        else lfCoreNIR e P N (lnaTestIR P)))
      (.ofBits64 (.word 0x7ff8000000000000#64))⟩

/-- The special values of the logarithms: `-inf` at zeros, `+inf` at `+inf`, else NaN. -/
def lnaSpecIR : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
    (.flag .divByZero (v# 0) (.ofBits64 (.word 0xfff0000000000000#64)))
    (.ite (.eq (.bits64 (v# 0)) (.word 0x7ff0000000000000#64))
      (.ofBits64 (.word 0x7ff0000000000000#64))
      (.flag .invalid (v# 0) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- On a subnormal `x`: `h + l` of the kernel at `x·2^52`, less `52·log_b 2` in two parts. -/
def lnaSubEndIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Less 52 logs of 2: H = h - C, and the exact rest of that sum joins l.") <|
    .let_ "C" (.mul64 (.f64 lnaW52) (.f64 P.wCH))
  (.let_ "H" (.sub64 (v# 3) (v# 0))
  (.let_ "h'" (v# 0)
  (.let_ "l'" (.add64 (.sub64 (.sub64 (v# 5) (v# 1)) (v# 2)) (.sub64 (v# 3) (.mul64 (.f64 lnaW52)
      (.f64 P.wCL))))
    fixDDIR)))

/-- The accurate path on a subnormal `x`, from `[xp, x]`. -/
def lnaSubIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  truncEndsIR (.let_ "w" (.or (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (acc _))

/-- The faithful program. -/
def lnaPNFn (e : Bool) (P : LFWords) (N : LFWordsN) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (lnaNormIR (v# 0)) true)
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0)
        (lfCoreNIR e P N (.let_ "h" (v# 2) (.let_ "l" (v# 1) fixDDIR))))
      (.ite (.ult (.isub (.bits64 (v# 0)) (.word 1#64)) (.word 0x000fffffffffffff#64))
        (.note (.rem "A subnormal x: the kernel on x * 2^52 (exact).")
          (.let_ "xp" (.mul64 (v# 0) (.f64 w2p52)) (lfCoreNIR e P N (lnaSubEndIR P))))
        lnaSpecIR)⟩

/-- The two ends from `h + l` and the width `w`, on `[w, l, h, …]`; `slow` in the context
`[d, ub, lb, w, l, h, …]`. -/
def endsWIR {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
    (.tup [.f64, .f64])) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "lb and ub are h + l moved down and up by w, more than its error. If they are equal, no \
      double lies strictly between lb and the result, whatever the rounding mode.") <|
    .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.note (.rem "If d, what lb lacks of h + l, exceeds w too, its sign tells on which side of lb the \
      result lies. Else the accurate path decides.") <|
    .let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
    (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)))
      (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR)) slow)))

/-- `(NaN, NaN)` or `(-inf, -inf)` or `(inf, inf)`, and the ends of a subnormal `x`; `p2` for `log2`,
exact on the powers of two. -/
def lnaInRestIR (p2 : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (.ult (.isub (.bits64 (v# 0)) (.word 1#64)) (.word 0x000fffffffffffff#64))
    (.note (.rem "A subnormal x: xp = x * 2^52 (exact).")
      (.let_ "xp" (.mul64 (v# 0) (.f64 w2p52))
        (if p2 then
          .ite (.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64))
            (.let_ "k" (.sub64 (.cvt64 (.shr (.bits64 (v# 0)) 52)) (.f64 0x4090cc0000000000))
              (.tcons (v# 0) (.tcons (v# 0) .tnil)))
            (lnaSubIR acc)
        else lnaSubIR acc)))
    (.let_ "r" (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
        (.flag .divByZero (v# 0) (.ofBits64 (.word 0xfff0000000000000#64)))
        (.ite (.eq (.bits64 (v# 0)) (.word 0x7ff0000000000000#64))
          (.ofBits64 (.word 0x7ff0000000000000#64))
          (.flag .invalid (v# 0) (.ofBits64 (.word 0x7ff8000000000000#64)))))
      (.tcons (v# 0) (.tcons (v# 0) .tnil)))

/-- The exact results of `_in`: `log 1 = +0`; for `log2` (`p2`) the powers of two; for `log10` (`p10`)
the powers of ten, by the table of `log10_in`; `body` on the other inputs. -/
def lnaExactIR (p2 p10 : Bool) (body : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  if p10 then
    .note (.rem "x = 10^k (k = 0..22): both ends are k, from a table indexed by the exponent.") <|
      .ite (.eq (.table "" Mathri.Log10.lgPowT (.trunc (.shr (.bits64 (v# 0)) 52))) (.bits64 (v# 0)))
        (.let_ "k" (.ofBits64 (.table "" Mathri.Log10.lgPowK (.trunc (.shr (.bits64 (v# 0)) 52))))
          (.tcons (v# 0) (.tcons (v# 0) .tnil)))
        body
  else
    .ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.tcons (.f64 0) (.tcons (.f64 0) .tnil))
      (if p2 then
        .ite (.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64))
          (.let_ "k" (.sub64 (.cvt64 (.shr (.bits64 (v# 0)) 52)) (.f64 0x408ff80000000000))
            (.tcons (v# 0) (.tcons (v# 0) .tnil)))
          body
      else body)

/-- The interval version. -/
def lnaInFn (e p2 p10 : Bool) (P : LFWords) (N : LFWordsN) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1DI :=
  ⟨name, .note (.rem "The two neighboring doubles around the logarithm of x, the lower one first. The \
      float operations may round in any mode.") <|
    .ite (.expect (lnaNormIR (v# 0)) true)
      (lnaExactIR p2 p10
        (lfCoreNIR e P N (.let_ "h" (v# 2) (.let_ "l" (v# 1) (.let_ "w" (lnaWidthAtIR P)
          (endsWIR (truncEndsIR (.let_ "ux" (v# 21) (acc _)))))))))
      (lnaInRestIR p2 acc)⟩

end Mathri.Log
