/-
The program of the binary64 `powm1`, `x^y - 1`. For `a = |x|` and `|y| < 2^64`, with `log2 a ≈ hn + ln` and
`th + tl ≈ y·(hn + ln)` as in `pow` (`Mathri.Pow.pdTh`, `pdTl`), `core` gives `a^y + D` for `D = ±1`:

    2^-3 ≤ |th| < 2^6       2^(th + tl) = 2^ie·(k + fl); s + e = k + D·2^-ie exactly; (s + (e + fl))·2^ie   (`mid`)
    2^-30 ≤ |th| < 2^-3     p + q = (th + tl)·log 2, then the series of e^(p + q) - 1                 (`Near.lean`)
    |th| < 2^-30            y·(g + g·(y·g/2)) for g = log a, a double-double, for every size of the result  (`tiny`)
    |th| ≥ 2^6              `pow`'s core, plus D where it is below 1                                   (`far`)

`D = 1`, for a negative `x` and an odd `y` (the result is `-(a^y + 1)`), cancels nothing: `mid` serves every
`|th| < 2^6`. `nf` is true without FMA.
-/
module

public import Mathri.Special.Powm1.F64.Near
public import Mathri.Special.Powm1.Spec
public import Mathri.Special.F64.XLogDd
public import Mathri.Log.F64.Fn
public import Mathri.Pow.F64.Fn

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.IR Mathri.F64 Mathri.F64.XLog Mathri.NoFma FloatLib.Floats Mathri.Pow Mathri.Log
open Mathri.Exp2 (E64Words)
open Mathri.Log2 (L64Words wMinN w1076 w1024 w2p52 l64KerN l64KerNIR l64KerNIR_eval)

/- The products of the tiny path, which is cold, are Dekker's in both builds. -/
attribute [local instance] FmaChoice.no

/-- The words of `±1`, `1/2`; of `2^-3`, `2^6`, `2^-30`, `2^64`. -/
def wP1 : Nat := 0x3ff0000000000000
def wM1 : Nat := 0xbff0000000000000
def wHalf : Nat := 0x3fe0000000000000
def wLo : BitVec 64 := 0x3fc0000000000000#64
def wHi : BitVec 64 := 0x4050000000000000#64
def wTiny : BitVec 64 := 0x3e10000000000000#64
def wY64 : BitVec 64 := 0x43f0000000000000#64

/-- The magnitude word. -/
abbrev absWd (x : Binary64) : BitVec 64 := word64 x &&& 0x7fffffffffffffff#64

/-! ## The parts -/

/-- `log2 a ≈ hn + ln`, from the word of `a`. -/
def logP (nf : Bool) (L : L64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  let a := if decide (ax.toNat < wMinN.toNat) then d64 w1076 else d64 w1024
  let x' := if decide (ax.toNat < wMinN.toNat) then ofW64 ax * d64 w2p52 else ofW64 ax
  let r := l64KerN nf L x' a
  (r.1 + r.2, (r.1 - (r.1 + r.2)) + r.2)

/-- `k·2^-ie + D·2^-ie`, times `2^ie`. -/
def mid (nf : Bool) (E : E64Words) (D th tl : Binary64) : Binary64 :=
  let k := pdEK nf E th
  let fl := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
  let K := (k.2.2 >>> 12) <<< 52
  let r := t2s k.1 (D * ofW64 (0x3ff0000000000000#64 - K))
  (r.1 + (r.2 + fl)) * ofW64 (0x3ff0000000000000#64 + K)

/-- `(th + tl)·log 2`. -/
def expPair (nf : Bool) (th tl : Binary64) : Binary64 × Binary64 :=
  let p := th * d64 wLnH
  (p, pdTP nf th (d64 wLnH) p + (th * d64 wLnL + tl * d64 wLnH))

def near (nf : Bool) (th tl : Binary64) : Binary64 :=
  let r := expPair nf th tl
  r.1 + nearS (!nf) r.1 r.2

/-- `log a` from `log2 a = h + l`. -/
def natPair (h l : Binary64) : Binary64 × Binary64 :=
  let p := h * d64 wLnH
  (p, dkP h (d64 wLnH) p + (h * d64 wLnL + l * d64 wLnH))

def tiny (nf : Bool) (L : L64Words) (ax : BitVec 64) (y : Binary64) : Binary64 :=
  if decide (ax = 0x3ff0000000000000#64) then d64 0
  else
    let r := logP nf L ax
    let g := natPair r.1 r.2
    scaled y g.1 (g.2 + g.1 * (d64 wHalf * (y * g.1)))

def far (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y D : Binary64) : Binary64 :=
  if decide (ax = 0x3ff0000000000000#64) then d64 wP1 + D
  else
    let m := ofW64 (pdMagW nf L E ax y)
    if decide (m < d64 wP1) then m + D else m

/-- `a^y + D`, for `|y| < 2^64`. -/
def core (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y D : Binary64) : Binary64 :=
  let r := logP nf L ax
  let th := y * r.1
  let tl := pdTP nf y r.1 th + y * r.2
  let w := absWd th
  let lo := if decide (D < d64 0) then wLo else 0#64
  if decide ((w - lo).toNat < (wHi - lo).toNat) then mid nf E D th tl
  else if decide (w.toNat < wLo.toNat) then
    (if decide (w.toNat < wTiny.toNat) then tiny nf L ax y else near nf th tl)
  else far nf L E ax y D

/-- A core that is not reached. -/
def noMag (_ : BitVec 64) (_ : Binary64) : BitVec 64 := 0#64

/-- C's `pow` less 1, off the domain. -/
def cold (x y : Binary64) : Binary64 := powG noMag x y - one64

/-- `a^y + D` for every finite `y`. -/
def pw (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y D : Binary64) : Binary64 :=
  if decide ((absWd y).toNat < wY64.toNat) then core nf L E ax y D else far nf L E ax y D

/-- Everything but `x > 0` and `0 < |y| < 2^64`. -/
def slow (nf : Bool) (L : L64Words) (E : E64Words) (x y : Binary64) : Binary64 :=
  if decide ((absWd y - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then
    (if decide ((absWd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then
      (if decide ((0x7fffffffffffffff#64).toNat < (word64 x).toNat) then
        (if yNotIntD (absWd y) then cold x y
        else if yOddD (absWd y) then -pw nf L E (absWd x) y (d64 wP1)
        else pw nf L E (absWd x) y (d64 wM1))
      else pw nf L E (absWd x) y (d64 wM1))
    else cold x y)
  else cold x y

/-- `powm1`. -/
def powm1F (nf : Bool) (L : L64Words) (E : E64Words) (x y : Binary64) : Binary64 :=
  if decide ((absWd y - 1#64).toNat < (0x43efffffffffffff#64).toNat) then
    (if decide ((word64 x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then
      core nf L E (word64 x) y (d64 wM1)
    else slow nf L E x y)
  else slow nf L E x y

/-! ## The program -/

/-- The end of the names of the C functions that depend on `nf`. -/
def sfx (nf : Bool) : String := if nf then "_nofma" else ""

/-- `logP` on `[ax, …]`. -/
def logIR (nf : Bool) (L : L64Words) {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "log2|x| = hn + ln, from log2's kernel; a subnormal |x| is scaled by 2^52.")
  <| .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- [a, ax], [xp, a, ax]
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (.ofBits64 (v# 1)) (.f64 w2p52)) (.ofBits64 (v# 1)))
  (.unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- [l, h, xp, a, ax], [s, l, h, …]
  (.let_ "s" (.add64 (v# 1) (v# 0))
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) .tnil)))))

/-- `mid` on `[tl, th, D, …]`. -/
def midIR (nf : Bool) (E : E64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "2^(th + tl) = 2^ie*(k + fl), by exp2's kernel; K = ie as an exponent field.")
  <| .let_ "" (v# 1)
  -- [th, tl, th, D, …], [sb, f0, k, th, tl, th, D, …]
  (.unpack (names := ["k", "f0", "sb"]) (pdEKIR nf E)
  (.let_ "fl" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
  -- [K, fl, sb, f0, k, th, tl, th, D, …]
  (.let_ "K" (.shl (.shr (v# 1) 12) 52)
  (.note (.rem "s + e = k + D*2^-ie exactly.")
  <| .let_ "o" (.mul64 (v# 8) (.ofBits64 (.isub (.word 0x3ff0000000000000#64) (v# 0))))
  -- [o, K, fl, sb, f0, k, …], [s, o, K, fl, sb, f0, k, …], [t, s, o, K, fl, sb, f0, k, …]
  (.let_ "s" (.add64 (v# 5) (v# 0))
  (.let_ "t" (.sub64 (v# 0) (v# 6))
  (.let_ "e" (.add64 (.sub64 (v# 7) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
    -- [e, t, s, o, K, fl, …]
    (.mul64 (.add64 (v# 2) (.add64 (v# 0) (v# 5))) (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (v# 4)))))))))))

/-- `near` on `[tl, th, …]`. -/
def nearCIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "p + q = (th + tl)*log(2).")
  <| .let_ "p" (.mul64 (v# 1) (.f64 wLnH))
  (.let_ "q" (.add64 (pdTPIR nf (v# 2) (.f64 wLnH) (v# 0))
      (.add64 (.mul64 (v# 2) (.f64 wLnL)) (.mul64 (v# 1) (.f64 wLnH))))
    (nearIR (!nf)))

/-- `tiny` on `[y, ax]`. -/
def tinyIR (nf : Bool) (L : L64Words) : Exp [.f64, .u64] .f64 :=
  .ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.f64 0)
  (.unpack (names := ["hn", "ln"]) (.let_ "" (v# 1) (logIR nf L))
  -- [ln, hn, y, ax]
  (.note (.rem "g + d = log|x|; the result is y*(g + (d + g*(y*g/2))), y scaled where it is large or tiny.")
  <| .let_ "g" (.mul64 (v# 1) (.f64 wLnH))
  (.let_ "d" (.add64 (dkPCall (v# 2) (.f64 wLnH) (v# 0)) (.add64 (.mul64 (v# 2) (.f64 wLnL)) (.mul64 (v# 1) (.f64 wLnH))))
  -- [d, g, ln, hn, y, ax]
  (.call (ps := [.f64, .f64, .f64]) "powm1_scaled" .cold (scaledIR "powm1")
    (.tcons (v# 4) (.tcons (v# 1) (.tcons
      (.add64 (v# 0) (.mul64 (v# 1) (.mul64 (.f64 wHalf) (.mul64 (v# 4) (v# 1))))) .tnil)))))))

/-- `far` on `[D, y, ax]`. -/
def farIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.f64, .f64, .u64] .f64 :=
  .ite (.eq (v# 2) (.word 0x3ff0000000000000#64)) (.add64 (.f64 wP1) (v# 0))
  (.note (.rem "|x|^y is above 2^63, where D is less than half an ulp, or below 2^-63.")
  <| .let_ "m" (.ofBits64 (pdCallIR nf (if nf then "pow_core_nofma" else "pow_core") L E (v# 2) (v# 1)))
    (.ite (.lt64 (v# 0) (.f64 wP1)) (.add64 (v# 0) (v# 1)) (v# 0)))

def farC (nf : Bool) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64) (y D : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u64, .f64, .f64]) ("powm1_far" ++ sfx nf) .cold (farIR nf L E) (.tcons ax (.tcons y (.tcons D .tnil)))
    ["ax", "y", "D"]

/-- `core` on `[D, y, ax]`. -/
def coreIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.f64, .f64, .u64] .f64 :=
  .note (.rem "|x|^y + D for the word ax of |x|, 0 < |y| < 2^64 and D = 1 or -1.")
  <| .unpack (names := ["hn", "ln"]) (.let_ "" (v# 2) (logIR nf L))
  -- [ln, hn, D, y, ax], [th, ln, hn, D, y, ax], [tl, th, ln, hn, D, y, ax]
  (.note (.rem "th + tl = y*(hn + ln).")
  <| .let_ "th" (.mul64 (v# 3) (v# 1))
  (.let_ "tl" (.add64 (pdTPIR nf (v# 4) (v# 2) (v# 0)) (.mul64 (v# 4) (v# 1)))
  (.let_ "w" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  -- [w, tl, th, ln, hn, D, y, ax], [lo, w, tl, th, ln, hn, D, y, ax]
  (.note (.rem "Below |th| = 1/8 the sum cancels for D = -1.")
  <| .let_ "lo" (.ite (.lt64 (v# 5) (.f64 0)) (.word wLo) (.word 0#64))
  (.ite (.expect (.ult (.isub (v# 1) (v# 0)) (.isub (.word wHi) (v# 0))) true)
    (.let_ "" (v# 6) (.let_ "" (v# 4) (.let_ "" (v# 4) (midIR nf E))))
  (.ite (.expect (.ult (v# 1) (.word wLo)) true)
    (.ite (.expect (.ult (v# 1) (.word wTiny)) false)
      (.call (ps := [.u64, .f64]) ("powm1_tiny" ++ sfx nf) .cold (tinyIR nf L) (.tcons (v# 8) (.tcons (v# 7) .tnil))
        ["ax", "y"])
      (.let_ "" (v# 3) (.let_ "" (v# 3) (nearCIR nf))))
    (farC nf L E (v# 8) (v# 7) (v# 6))))))))

def coreC (nf : Bool) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64) (y D : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u64, .f64, .f64]) ("powm1_core" ++ sfx nf) .hot (coreIR nf L E) (.tcons ax (.tcons y (.tcons D .tnil)))
    ["ax", "y", "D"]

/-- `cold` on `[y, x]`. -/
def coldIR : Exp [.f64, .f64] .f64 :=
  .note (.rem "Off the domain of pow: its special value, less 1.") <|
  .sub64 (.call (ps := [.f64, .f64]) "powm1_pow" .cold (powIR fun _ _ => .word 0#64) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    (.f64 wP1)

def coldC {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) "powm1_cold" .cold coldIR (.tcons x (.tcons y .tnil))

/-- `pw` on expressions. -/
def pwIR (nf : Bool) (L : L64Words) (E : E64Words) {Γ : List Ty} (ay ax : Exp Γ .u64) (y : Exp Γ .f64) (D : Nat) :
    Exp Γ .f64 :=
  .ite (.ult ay (.word wY64)) (coreC nf L E ax y (.f64 D)) (farC nf L E ax y (.f64 D))

/-- `slow` on `[y, x]`. -/
def slowIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.f64, .f64] .f64 :=
  .note (.rem "x < 0: |x|^y - 1 for an even integer y, -(|x|^y + 1) for an odd one; |y| >= 2^64 is even.")
  <| .let_ "ax" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "ay" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  -- [ay, ax, y, x]
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.ite (.ult (.isub (v# 1) (.word 1#64)) (.word 0x7fefffffffffffff#64))
      (.ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 3)))
        (.ite (yNotIntDIR (v# 0)) (coldC (v# 3) (v# 2))
        (.ite (yOddDIR (v# 0)) (.neg64 (pwIR nf L E (v# 0) (v# 1) (v# 2) wP1)) (pwIR nf L E (v# 0) (v# 1) (v# 2) wM1)))
        (pwIR nf L E (v# 0) (v# 1) (v# 2) wM1))
      (coldC (v# 3) (v# 2)))
    (coldC (v# 3) (v# 2))))

/-- `powm1` on `[y, x]`. -/
def powm1IR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.f64, .f64] .f64 :=
  let s {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .f64 :=
    .call (ps := [.f64, .f64]) ("powm1_slow" ++ sfx nf) .cold (slowIR nf L E) (.tcons x (.tcons y .tnil))
  .let_ "ux" (.bits64 (v# 1))
  -- [ux, y, x], [ay, ux, y, x]
  (.let_ "ay" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word 0x43efffffffffffff#64)) true)
    (.ite (.expect (.ult (.isub (v# 1) (.word 1#64)) (.word 0x7fefffffffffffff#64)) true)
      (coreC nf L E (v# 1) (v# 2) (.f64 wM1)) (s (v# 3) (v# 2)))
    (s (v# 3) (v# 2))))

def powm1Fn (nf : Bool) (L : L64Words) (E : E64Words) (name : String) : Fn2D := ⟨name, powm1IR nf L E⟩

end Mathri.Special.Powm1.F64
