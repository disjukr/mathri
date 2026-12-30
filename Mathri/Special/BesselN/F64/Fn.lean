/-
The binary64 `jn` and `yn` as MathriIR programs, for `a = |x|` and `N = |n|`, without a loop. With `s = a² - N²`

    N < 2                                   the programs of `j0`, `j1`, `y0`, `y1` (`Mathri.Special.BesselJ.F64`)
    s³ ≥ max(N², 0.024·22.9³)²/0.024²       an amplitude and a phase (`oscE`)
    N < 16                                  a power and a polynomial, or Lommel's polynomials (`smallE`)
    s < 0, w³·N²·(5w + 1) ≥ 511, w = -s/N²  an exponential (`expoE`)
    otherwise                               Airy's functions (`turnE`)

The sign follows from the parity of `n` and the signs of `n` and `x`.
-/
module

public import Mathri.Special.BesselN.F64.SmallFn
public import Mathri.Special.BesselN.F64.OscFn

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open B

/-- `N, a ↦ s³, h, σ³·(5σ + N²), 511·N⁶` with `σ = max(-s, 0)`: the regions. Where `a > 2^100`, that stands for `a`. -/
def regK : List Va → B (List Va)
  | [n, x] => do
    let n2 ← mul "n2" n n
    let c ← sel "xc" (.c 0x4630000000000000) x (.c 0x4630000000000000) x
    let s ← mul "s" (← sub "" c n) (← add "" c n)
    let s3 ← mul "s3" (← mul "" s s) s
    let n4 ← mul "n4" n2 n2
    let h ← sel "h" n4 (.c 0x40f447c4f7b7cd52) (.c 0x40f447c4f7b7cd52) n4
    let h ← mul "h" h (.c 0x409b2071c71c71c7)
    let t ← sel "t" (.c 0) s.neg s.neg (.c 0)
    let q ← mul "" (← mul "" t t) t
    let e ← mul "e" q (← add "" (← mul "" (.c 0x4014000000000000) t) n2)
    let f ← mul "f" (← mul "" (.c 0x407ff00000000000) n4) n2
    return [s3, h, e, f]
  | _ => return []

section
variable {Γ : List Ty}

/-- The orders from 2 on, on `[a, N]`. -/
def midE (b y : Bool) (W : Log2.L64Words) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .let_ "nd" (.cvt64 (.zext (v# 1))) <|
  .unpack (ts := f64s 4) (names := ["s3", "h", "e", "f"])
    (.call (ps := f64s 2) (params := ["n", "x"]) "bessel_region" .hot (kerP 2 4 regK) (.tcons (v# 0) (.tcons (v# 1) .tnil))) <|
  -- [f, e, h, s3, nd, a, N, …]
  .ite (.lt64 (v# 3) (v# 2))
    (.ite (.ult (v# 6) (.word 16#32))
      (.note (.rem "2 <= n < 16") <| smallE b y W (v# 5) (v# 6))
      (.ite (.lt64 (v# 1) (v# 0))
        (.note (.rem "about the turning point x = n") <| turnE b y (v# 4) (v# 5))
        (.note (.rem "x < n, away from the turning point") <| expoE b y W (v# 4) (v# 5))))
    (.note (.rem "x > n, away from the turning point") <| oscE b y (v# 4) (v# 5) (v# 6))

/-- `|n|` from the low word `v# 0`. -/
def absE : Exp (.u32 :: Γ) .u32 := .ite (.ult (v# 0) (.word 0x80000000#32)) (v# 0) (.isub (.word 0#32) (v# 0))

/-- The program of `j0`, … as a function, on `a`. -/
def ordE (b y : Bool) (W : Log2.L64Words) (k : ℕ) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) (nm b s!"{if y then "yn" else "jn"}_{k}") .dontCare
    (if y then (BesselJ.F64.yFn b W k (if k = 0 then BesselJ.F64.P0.Inst.dY0 else BesselJ.F64.P0.Inst.dY1) "").body
      else (BesselJ.F64.jFn b k (if k = 0 then BesselJ.F64.P0.Inst.dJ0 else BesselJ.F64.P0.Inst.dJ1) "").body) (.tcons a .tnil)

/-- Every order, on `[a, N]`. -/
def allE (b y : Bool) (W : Log2.L64Words) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 2#32))
    (.ite (.eq (v# 1) (.word 0#32)) (ordE b y W 0 (v# 0)) (ordE b y W 1 (v# 0)))
    (midE b y W)

end

/-- `jn` at `±0`, `±∞` and NaN, on `[n, x]`. -/
def coldJ : Exp [.u64, .f64] .f64 :=
  .note (.rem "+-0, +-inf and NaN") <|
  .let_ "u" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .ofBits64 (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.word 0x7ff8000000000000#64)
    (.ite (.eq (.or (v# 0) (.zext (.trunc (v# 1)))) (.word 0#64)) (.word 0x3ff0000000000000#64)
      (.and (.xor (.bits64 (v# 2)) (v# 1)) (.shl (v# 1) 63))))

/-- `yn` at `±0`, for `x < 0`, at `±∞` and NaN, on `[n, x]`. -/
def coldY : Exp [.u64, .f64] .f64 :=
  .note (.rem "+-0, x < 0, where Y is not real, +-inf and NaN") <|
  .let_ "u" (.bits64 (v# 1)) <|
  .ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64))
    (.flag .divByZero (.f64 0) (.ofBits64 (.xor (.and (v# 1) (.shl (v# 1) 63)) (.word 0xfff0000000000000#64)))) <|
  .ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.f64 0) (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- `jn`: `n` is C's `int`, as a 64-bit word. -/
def jnFn (b : Bool) (W : Log2.L64Words) (name : String) : Fn2ND := ⟨name,
  .let_ "u" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64)) true)
    (.let_ "k" (.trunc (v# 1)) <|
     .let_ "na" absE <|
     .let_ "a" (.ofBits64 (v# 2)) <|
     .let_ "v" (allE b false W) <|
     -- [v, a, na, k, u, n, x]
     .note (.rem "the sign: that of x for an odd n, and changed by a negative odd n") <|
     .ofBits64 (.xor (.bits64 (v# 0)) (.and (.xor (.bits64 (v# 6)) (v# 5)) (.shl (v# 5) 63))))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) "jn_cold" .cold coldJ (.tcons (v# 2) (.tcons (v# 1) .tnil)))⟩

/-- `yn`. -/
def ynFn (b : Bool) (W : Log2.L64Words) (name : String) : Fn2ND := ⟨name,
  .let_ "u" (.bits64 (v# 1)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64)) true)
    (.let_ "k" (.trunc (v# 1)) <|
     .let_ "na" absE <|
     .let_ "a" (v# 4) <|
     .let_ "v" (allE b true W) <|
     .note (.rem "the sign, changed by a negative odd n") <|
     .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 5) (.shl (v# 5) 63))))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) "yn_cold" .cold coldY (.tcons (v# 2) (.tcons (v# 1) .tnil)))⟩

end Mathri.Special.BesselN.F64
