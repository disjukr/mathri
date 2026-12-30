/-
The binary64 `J_n` and `Y_n` for `x` well above `n ≥ 2`, as a program, one for both. With `r = √(x² - n²)`, `u = 1/r`, `g = n²u³`
and `X = r - n·atan(r/n)`

    f = √(2/(πr))·(P(g, u)·cos θ - Q(g, u)·sin θ),   θ = X - π/4, or X - 3π/4 for `Y`.

* `geoO`: `r`, `u`, `g`, and `t` with `b(t²) = (atan t/t - 1)/t²`: `t = n/(x + r)` for `x > 2n`, else `t = r/(x + n)`;
* `farX`, `nearX`: `X`, but for a multiple of `π/2` for `x > 2n`;
* Payne and Hanek's reduction by `π/128` (`Mathri.NoFma.nfPHRIR`) of the high part of `X`, and `redO` with the low part;
* `serO`: `P` and `Q`;                                  `sumO`: the sum.

Beyond `2^500` the squares are those of `2^-540·x` and `2^-540·n`.
-/
module

public import Mathri.Special.BesselN.F64.Red64
public import Mathri.Special.BesselN.F64.TurnFn
public import Mathri.Sin.F64.NoFma.FnIR
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open B

def c500 : Va := .c 0x5f30000000000000

/-- `n, x ↦ r, u, g, t, z, q`: `z = t²` and `q = b(z)`. -/
def geoO (b : Bool) : List Va → B (List Va)
  | [n, x] => do
    let σ ← sel "sg" c500 x (.c 0x1e30000000000000) one
    let xs ← mul "xs" x σ
    let ns ← mul "ns" n σ
    let d ← two "d" xs ns.neg
    let a ← two "a" xs ns
    let s ← nrm "s" (← mdd b "p" d a)
    let r ← rootd b "r" s
    let i ← div "ir" one r.h
    let u ← mul "u" σ i
    let q ← mul "" ns i
    let g ← mul "g" (← mul "" q q) u
    let e ← two "e" xs r.h
    let e ← nrm "e" ⟨e.h, ← add "" e.l r.l⟩
    let a ← nrm "a" a
    let n2 ← mul "n2" (.c 0x4000000000000000) n
    let mh ← sel "mh" n2 x ns r.h
    let ml ← sel "ml" n2 x (.c 0) r.l
    let kh ← sel "kh" n2 x e.h a.h
    let kl ← sel "kl" n2 x e.l a.l
    let t ← nrm "t" (← divd b "" ⟨mh, ml⟩ ⟨kh, kl⟩)
    let z ← nrm "z" (← mdd b "" t t)
    let p ← hor b (ProgData.at_.map .c) z.h
    let q ← nrm "" (← addP "" ⟨.c 0x3fc999999999999a, .c 0xbc6999999999999a⟩ (← mds b "" z p))
    let q ← nrm "q" (← addP "" ⟨.c 0xbfd5555555555555, .c 0xbc75555555555555⟩ (← mdd b "" z q))
    return [r.h, r.l, u, g, t.h, t.l, z.h, z.l, q.h, q.l]
  | _ => return []

/-- `X` for `x > 2n`: `x + n·t·(1 + 2z·q)`. -/
def farX (b : Bool) : List Va → B (List Va)
  | [th, tl, zh, zl, qh, ql, n, x] => do
    let two' := Va.c 0x4000000000000000
    let c ← mdd b "" ⟨zh, zl⟩ ⟨qh, ql⟩
    let e ← two "" one (← mul "" two' c.h)
    let c ← nrm "" ⟨e.h, ← add "" e.l (← mul "" two' c.l)⟩
    let c ← nrm "c" (← mds b "" (← mdd b "" ⟨th, tl⟩ c) n)
    let X ← two "" x c.h
    let X ← nrm "X" ⟨X.h, ← add "" X.l c.l⟩
    return [X.h, X.l]
  | _ => return []

/-- `X` for `x ≤ 2n`: `z·(r - 2n·t·q)`. -/
def nearX (b : Bool) : List Va → B (List Va)
  | [th, tl, zh, zl, qh, ql, n, rh, rl] => do
    let c ← mds b "c" (← mdd b "" ⟨th, tl⟩ ⟨qh, ql⟩) (← mul "" (.c 0xc000000000000000) n)
    let d ← nrm "d" (← addP "" ⟨rh, rl⟩ c)
    let X ← nrm "X" (← mdd b "" ⟨zh, zl⟩ d)
    return [X.h, X.l]
  | _ => return []

/-- The rest `rh + rl` of `XH`, and `XL`: `f, k`, `rh + rl + XL = k·π/128 + f`, `k` in the low bits. -/
def redO (b : Bool) : List Va → B (List Va)
  | [l, rh, rl] => do
    let k ← add "k" (← mul "" (← add "" rh l) (.c 0x40445f306dc9c883)) cSh
    let j ← sub "j" k cSh
    let m ← prd b "m" j (.c 0x3f9921fb54442d18)
    let d ← two "d" l m.h.neg
    let e ← two "e" rh d.h
    let c ← sub "" (← add "" d.l (← sub "" rl m.l)) (← mul "" j (.c 0x3c31a62633145c07))
    let f ← fast "f" e.h (← add "" e.l c)
    return [f.h, f.l, k]
  | _ => return []

/-- `u, g ↦ P, Q`. -/
def serO (b : Bool) : List Va → List Va → B (List Va)
  | [u, g], cs => do
    let U ← mul "ut" (← sub "" u (.c (ProgData.occ.getD 0 0))) (.c (ProgData.occ.getD 1 0))
    let G ← mul "gt" (← sub "" g (.c (ProgData.occ.getD 2 0))) (.c (ProgData.occ.getD 3 0))
    return [← tri b [13, 12, 12, 11, 10, 10, 9, 8, 7, 7, 6] (cs.take 105) G U, ← tri b [12, 11, 11, 10, 9, 8, 8, 7, 6, 6] (cs.drop 105) G U]
  | _, _ => return []

/-- The value from the rest `f` of the phase, `P`, `Q`, `r` and `x`; the words are those of the sine and the cosine. -/
def sumO (b : Bool) : List Va → List Va → B (List Va)
  | [fh, fl, P, Q, rh, rl, x], [sh, sl, ch, cl] => do
    let r2 ← mul "r2" fh fh
    let p ← ma b "" r2 (.c 0xbf56c16c16c16c17) (.c 0x3fa5555555555555)
    let cm ← mul "cm" r2 (← ma b "" r2 p (.c 0xbfe0000000000000))
    let p ← ma b "" r2 (.c 0xbf2a01a01a01a01a) (.c 0x3f81111111111111)
    let sm ← mul "sm" (← mul "" fh r2) (← ma b "" r2 p (.c 0xbfc5555555555555))
    let p ← prd b "p" sh fh
    let v ← two "v" ch p.h.neg
    let e ← add "" (← mul "" sh cm) (← mul "" ch sm)
    let sn ← add "sn" (← ma b "" ch fh e) sh
    let l ← sub "" (← sub "" cl p.l) (← ma b "" sl fh (← mul "" sh fl))
    let lo ← add "lo" l (← sub "" (← mul "" ch cm) (← mul "" sh sm))
    let e ← ma b "" (← add "" v.h lo) P (← mul "" sn Q).neg
    let w ← two "w" v.h e
    let w ← nrm "w" ⟨w.h, ← add "" w.l (← add "" v.l lo)⟩
    let q ← nrm "q" (← divd b "" ⟨.c 0x3fe45f306dc9c883, .c 0xbc86b01ec5417056⟩ ⟨rh, rl⟩)
    let a ← rootd b "am" q
    let σ ← sel "so" c500 x (.c 0x2f10000000000000) one
    let ah ← mul "" a.h σ
    let al ← mul "" a.l σ
    let y ← mdd b "y" ⟨ah, al⟩ w
    return [← add "" y.h y.l]
  | _, _ => return []

section
variable {Γ : List Ty}

def serLd : List Ld := [⟨"jn_osc_m", ProgData.OscM, 7, List.range 105, 0⟩, ⟨"jn_osc_p", ProgData.OscP, 7, List.range 88, 0⟩]
def scLd : List Ld := [⟨"sin_sincos", Sin.F64.TableData.T.ws, 2, List.range 4, 0⟩]

/-- On `[r, x, n]`: `r` is `off + 64·n`, `off·π/128` what `θ` is less than `X`, negated. -/
def oscB (b : Bool) : Exp [.u32, .u32, .f64, .f64] .f64 :=
  -- [m, off, x, n]
  .note (.rem "r = sqrt(x^2 - n^2), u = 1/r, g = n^2*u^3") <|
  .unpack (ts := f64s 10) (names := ["rh", "rl", "u", "g", "th", "tl", "zh", "zl", "qh", "ql"])
    (.call (ps := f64s 2) (params := ["n", "x"]) (nm b "bessel_osc_geo") .hot (kerP 2 10 (geoO b)) (.tcons (v# 3) (.tcons (v# 2) .tnil))) <|
  -- [ql, qh, zl, zh, tl, th, g, u, rl, rh, m, off, x, n]
  .let_ "far" (.ite (.lt64 (.mul64 (.f64 0x4000000000000000) (v# 13)) (v# 12)) (.word 1#32) (.word 0#32)) <|
  .note (.rem "the phase X = r - n*atan(r/n), without the multiple of pi/2 for x > 2*n") <|
  .unpack (ts := f64s 2) (names := ["Xh", "Xl"])
    (.ite (.eq (v# 0) (.word 1#32))
      (.call (ps := f64s 8) (params := ["th", "tl", "zh", "zl", "qh", "ql", "n", "x"]) (nm b "bessel_osc_far") .hot (kerP 8 2 (farX b))
        (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 14) (.tcons (v# 13) .tnil)))))))))
      (.call (ps := f64s 9) (params := ["th", "tl", "zh", "zl", "qh", "ql", "n", "rh", "rl"]) (nm b "bessel_osc_near") .hot (kerP 9 2 (nearX b))
        (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 14) (.tcons (v# 10) (.tcons (v# 9) .tnil))))))))))) <|
  -- [Xl, Xh, far, ql, qh, zl, zh, tl, th, g, u, rl, rh, m, off, x, n]
  .note (.rem "X = k*pi/128 + f") <|
  .let_ "ux" (.bits64 (v# 1)) <|
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "ph", "pl"]) phRIR <|
  -- [pl, ph, i, ux, Xl, Xh, far, ql, qh, zl, zh, tl, th, g, u, rl, rh, m, off, x, n]
  .unpack (ts := f64s 3) (names := ["fh", "fl", "k"])
    (.call (ps := f64s 3) (params := ["l", "rh", "rl"]) (nm b "bessel_osc_red") .hot (kerP 3 3 (redO b)) (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) .tnil)))) <|
  -- [k, fl, fh, pl, ph, i, ux, Xl, Xh, far, ql, qh, zl, zh, tl, th, g, u, rl, rh, m, off, x, n]
  .let_ "j" (.iadd (.iadd (.iadd (loE (v# 0)) (v# 5)) (v# 21)) (.ite (.eq (v# 9) (.word 1#32)) (.shl (.isub (.word 0#32) (v# 20)) 6) (.word 0#32))) <|
  .note (.rem "f = sqrt(2*u/pi)*(P*cos - Q*sin) of the phase") <|
  .unpack (ts := f64s 2) (names := ["P", "Q"])
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "u", "g"]) (nm b "bessel_osc_series") .hot (kerE 2 2 serLd (serO b))
      (.tcons (.word 0#32) (.tcons (v# 18) (.tcons (v# 17) .tnil)))) <|
  -- [Q, P, j, k, fl, fh, …, rl, rh, m, off, x, n]
  .call (ps := [.u32, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["i", "fh", "fl", "P", "Q", "rh", "rl", "x"]) (nm b "bessel_osc_sum") .hot (kerE1 7 scLd (sumO b))
    (.tcons (v# 2) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 22) (.tcons (v# 21) (.tcons (v# 25) .tnil))))))))

/-- `J_n(x)`, or `Y_n(x)` for `y`; `m` is `n` as a word. -/
def oscE (b y : Bool) (n x : Exp Γ .f64) (m : Exp Γ .u32) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .u32, .u32]) (params := ["n", "x", "off", "m"]) (nm b "bessel_osc") .dontCare (oscB b)
    (.tcons n (.tcons x (.tcons (.word (if y then 160#32 else 224#32)) (.tcons m .tnil))))

end

end Mathri.Special.BesselN.F64
