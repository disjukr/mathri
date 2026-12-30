/-
The binary64 `J_n` and `Y_n` for `x` well below `n ≥ 16`, as a program. With `r = √(n² - x²)`, `u = 1/r`, `w = (r/n)²`,
`g = n²u³` and `η = n·log((n + r)/x) - r`

    J_n = √(u/(2π))·e^(-η)·(1 + E(w, g)),   Y_n = -√(2u/π)·e^η·(1 + E(w, g)).

* `geoK`: `r`, `u`, `w`, `g` and `(n + r)/x`, a pair, whose logarithm is that of `Mathri.Special.F64.lnPair`;
* `etaK`: the exponent `±η = k·log(2)/64 + d`;        `cellE`: the cell of `(w, g)`, one of 6;
* `ejK`, `eyK`: `E` on the cell;                      `sumE`: all but `2^⌊k/64⌋`, which `scE` multiplies in two steps.
-/
module

public import Mathri.Exp2.F64.Data
public import Mathri.Special.BesselN.F64.TurnFn
public import Mathri.Special.F64.LnPair

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open B

/-- `n, x ↦ r, u, w, g, X`: `X = (n + r)/x`. -/
def geoK (b : Bool) : List Va → B (List Va)
  | [n, x0] => do
    let x ← sel "x1" x0 (.c 0x3b40000000000000) (.c 0x3b40000000000000) x0
    let d ← two "d" n x.neg
    let a ← two "a" n x
    let s ← nrm "s" (← mdd b "p" d a)
    let r ← rootd b "r" s
    let u ← div "u" one r.h
    let q ← div "" r.h n
    let w ← mul "w" q q
    let v ← mul "" n u
    let g ← mul "g" (← mul "" v v) u
    let t ← two "t" n r.h
    let l ← add "" t.l r.l
    let q ← div "" t.h x
    let p ← prd b "" q x
    let l ← div "" (← add "" (← sub "" (← sub "" t.h p.h) p.l) l) x
    let X ← fast "X" q l
    return [r.h, r.l, u, w, g, X.h, X.l]
  | _ => return []

/-- `n, r, u, X, log X ↦ d, a, k`: `±η = k·log(2)/64 + d`, `k` in the low bits, and `a` the amplitude. `η` above 1000 counts as 1000. -/
def etaK (b y : Bool) : List Va → B (List Va)
  | [n, rh, rl, u, Xh, Xl, h, l] => do
    let c ← add "c" l (← div "" Xl Xh)
    let p ← prd b "p" h n
    let e ← two "e" p.h rh.neg
    let m ← sub "" (← add "" p.l (← mul "" c n)) rl
    let e ← nrm "eta" ⟨e.h, ← add "" e.l m⟩
    let K := Va.c 0x408f400000000000
    let eh ← sel "eh" K e.h K e.h
    let el ← sel "el" K e.h (.c 0) e.l
    let eh := if y then eh else eh.neg
    let el := if y then el else el.neg
    let k ← add "k" (← mul "" eh (.c 0x40571547652b82fe)) cSh
    let j ← sub "j" k cSh
    let r ← ma b "" j (.c 0xbf862e42fefa0000) eh
    let d ← add "dl" r (← sub "" el (← mul "" j (.c 0x3d1cf79abc9e3b3a)))
    let a ← mul "am" (← sqrt "" u) (.c (if y then 0xbfe9884533d43651 else 0x3fd9884533d43651))
    return [d, a, k]
  | _ => return []

/-- `g, w ↦ E`, for `J`. -/
def ejK (b : Bool) : List Va → List Va → B (List Va)
  | [g, w], C :: r :: G :: q :: cs => do
    let t ← mul "wt" (← sub "" w C) r
    let s ← mul "gt" (← sub "" g G) q
    return [← tri b [12, 11, 10, 9, 8, 7, 6, 5] (cs.drop 4 ++ cs.take 4) s t]
  | _, _ => return []

/-- `g, w ↦ E`, for `Y`. -/
def eyK (b : Bool) : List Va → List Va → B (List Va)
  | [g, w], C :: r :: G :: q :: cs => do
    let t ← mul "wt" (← sub "" w C) r
    let s ← mul "gt" (← sub "" g G) q
    return [← tri b [14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10] cs s t]
  | _, _ => return []

/-- `d, a, E ↦ a·2^(i/64)·e^d·(1 + E)`. -/
def sumE (b : Bool) : List Va → List Va → B (List Va)
  | [d, a, E], [h, l] => do
    let p ← hor b [.c 0x3fe0000000000000, .c 0x3fc5555555555555, .c 0x3fa5555555555555, .c 0x3f81111111111111, .c 0x3f56c16c16c16c17] d
    let x ← add "ex" d (← mul "" (← mul "" d d) p)
    let c ← add "" (← add "" x E) (← mul "" x E)
    let v ← fast "v" h (← add "" l (← mul "" h c))
    let r ← prd b "r" a v.h
    return [← add "" r.h (← add "" r.l (← mul "" a v.l))]
  | _, _ => return []

section
variable {Γ : List Ty}

/-- `2^(k/64)`, rounded down to a power of two, times `a`, in two steps: `k ≥ -2^17` is in the low bits of `v# 1`, `a` is `v# 0`. -/
def scE : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "times 2^(k >> 6), in two steps: the result may be subnormal, or overflow") <|
  .let_ "e" (.and (.shr (.iadd (.bits64 (v# 1)) (.word 128000#64)) 6) (.word 0xfff#64)) <|
  .let_ "e1" (.shr (v# 0) 1) <|
  .mul64 (.mul64 (v# 2) (.ofBits64 (.shl (.iadd (v# 0) (.word 23#64)) 52)))
    (.ofBits64 (.shl (.iadd (.isub (v# 1) (v# 0)) (.word 23#64)) 52))

/-- The cell of `u` and `g`, on `[g, u]`. -/
def cellE : Exp [.f64, .f64] .u32 :=
  .let_ "a" (.ite (.lt64 (.f64 0x3fa0e5604189374c) (v# 0)) (.word 1#32) (.word 0#32)) <|
  .let_ "a2" (.ite (.lt64 (.f64 0x3fab22d0e5604189) (v# 1)) (.word 2#32) (v# 0)) <|
  .let_ "c" (.ite (.lt64 (.f64 0x3fa642c8590b2164) (v# 3)) (.word 4#32) (.word 3#32)) <|
  .let_ "c2" (.ite (.lt64 (.f64 0x3fabacf914c1bad0) (v# 4)) (.word 5#32) (v# 0)) <|
  .ite (.lt64 (.f64 0x3fa1f7047dc11f70) (v# 5)) (v# 0) (v# 2)

def ejLd : List Ld := [⟨"jn_small", ProgData.SmallJ, 3, List.range 8, 56⟩, ⟨"jn_exp", ProgData.ExpJ, 6, List.range 64, 0⟩]
def eyLd : List Ld := [⟨"jn_small", ProgData.SmallJ, 3, List.range 4, 56⟩, ⟨"yn_exp", ProgData.ExpY, 7, List.range 128, 0⟩, ⟨"yn_exp", ProgData.ExpY, 5, List.range 32, 24⟩]
def e2Ld : List Ld := [⟨"exp2_pow64_hi", Exp2.F64.Data.W.T0h, 0, [0], 0⟩, ⟨"exp2_pow64_lo", Exp2.F64.Data.W.T0l, 0, [0], 0⟩]

/-- `J_n(x)`, or `Y_n(x)` for `y`, on `[x, n]`; `W` are the words of the logarithm. -/
def expB (b y : Bool) (W : Log2.L64Words) : Exp [.f64, .f64] .f64 :=
  .note (.rem "r = sqrt(n^2 - x^2), u = 1/r, w = (r/n)^2, g = n^2*u^3") <|
  .unpack (ts := f64s 7) (names := ["rh", "rl", "u", "w", "g", "Xh", "Xl"])
    (.call (ps := f64s 2) (params := ["n", "x"]) (nm b "bessel_exp_geo") .hot (kerP 2 7 (geoK b)) (.tcons (v# 1) (.tcons (v# 0) .tnil))) <|
  -- [Xl, Xh, g, w, u, rl, rh, x, n]
  .note (.rem "eta = n*log((n + r)/x) - r; from 1000 on J underflows and Y overflows") <|
  .unpack (ts := f64s 2) (names := ["lh", "ll"]) (.let_ "" (v# 1) (Mathri.Special.F64.lnPairIR b W)) <|
  -- [ll, lh, Xl, Xh, g, w, u, rl, rh, x, n]
  .unpack (ts := f64s 3) (names := ["d", "am", "k"])
    (.call (ps := f64s 8) (params := ["n", "rh", "rl", "u", "Xh", "Xl", "lh", "ll"]) (nm b (if y then "yn_exp_eta" else "jn_exp_eta")) .hot (kerP 8 3 (etaK b y))
      (.tcons (v# 10) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))) <|
  -- [k, a, d, ll, lh, Xl, Xh, g, w, u, …]
  .note (.rem "the series in u, a polynomial on each of six cells") <|
  .let_ "cell" (.call (ps := f64s 2) (params := ["u", "g"]) "bessel_exp_cell" .hot cellE (.tcons (v# 9) (.tcons (v# 7) .tnil))) <|
  .let_ "E" (if y then .call (ps := [.u32, .f64, .f64]) (params := ["i", "g", "w"]) (nm b "yn_exp_series") .hot (kerE1 2 eyLd (eyK b))
        (.tcons (v# 0) (.tcons (v# 8) (.tcons (v# 9) .tnil)))
      else .call (ps := [.u32, .f64, .f64]) (params := ["i", "g", "w"]) (nm b "jn_exp_series") .hot (kerE1 2 ejLd (ejK b))
        (.tcons (v# 0) (.tcons (v# 8) (.tcons (v# 9) .tnil)))) <|
  -- [E, cell, k, a, d, …]
  .let_ "s" (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "d", "am", "E"]) (nm b "bessel_exp_sum") .hot (kerE1 3 e2Ld (sumE b))
      (.tcons (.and (loE (v# 2)) (.word 63#32)) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 0) .tnil))))) <|
  .let_ "k1" (v# 3) (.let_ "s1" (v# 1) scE)

def expoE (b y : Bool) (W : Log2.L64Words) (n x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["n", "x"]) (nm b (if y then "yn_exp" else "jn_exp")) .dontCare (expB b y W) (.tcons n (.tcons x .tnil))

end

end Mathri.Special.BesselN.F64
