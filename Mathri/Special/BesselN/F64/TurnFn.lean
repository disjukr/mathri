/-
The binary64 `J_n` and `Y_n` about the turning point `x = n`, `n ≥ 16`, as a program, one for both. With `s = x² - n²`,
`Z = s/(x² + n²)`, `y = n^(-1/3)`, `t = s·y⁴·H(Z)` and `R` the solution of Airy's equation (`Ai(-t)`, `Bi(-t)`)

    f = y·φ(Z)·(R(t)·(1 + A) - R'(t)·B)

* `sqK`: `s`, `Z` and the cell of `Z`;            `zmK`: `H` and `φ` from the cell;
* `cbK`: `y` as a pair, by a table;               `tK`:  `t` and the arguments of `A` and `B`, and the row of `R`;
* `abK`: `A` and `B`, polynomials in `t·y²` and `512/n² - 1`;
* `airyK`: `R` and `R'` from a row of Taylor's;   `outK`: the sum.
-/
module

public import Mathri.Special.BesselN.F64.KL
public import Mathri.Special.BesselN.F64.ProgData
public import Mathri.Special.BesselN.F32.TrnData

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open B

/-- `1.5·2^52`: a sum with it holds the nearest integer in its low bits. -/
def cSh : Va := .c 0x4338000000000000
def one : Va := .c 0x3ff0000000000000

/-- `x² - n²`, a pair, on `n`, `x`. -/
def sqD (b : Bool) (n x : Va) : B PV := do
  let d ← two "d" x n.neg
  let a ← two "a" x n
  nrm "s" (← mdd b "p" d a)

/-- `n, x ↦ s, z, c`: `z` the place in the cell of `Z`, whose number is in the low bits of `c`. -/
def sqK (b : Bool) : List Va → B (List Va)
  | [n, x] => do
    let s ← sqD b n x
    let m ← prd b "m" n n
    let m2 ← mul "m2" (.c 0x4000000000000000) m.h
    let q ← two "q" m2 s.h
    let l ← ma b "" (.c 0x4000000000000000) m.l s.l
    let l ← add "" q.l l
    let q ← nrm "e" ⟨q.h, l⟩
    let Z ← divd b "Z" s q
    let v ← ma b "" (← sub "" Z.h (.c 0xbfe3600000000000)) (.c 0x401ca4b3055ee191) (.c 0xbfe0000000000000)
    let c ← add "c" v cSh
    let k ← sub "k" c cSh
    let o ← ma b "o" k (.c 0x3fc1e00000000000) (.c 0xbfe1240000000000)
    let z ← mul "z" (← add "" (← sub "" Z.h o) Z.l) (.c 0x402ca4b3055ee191)
    return [s.h, s.l, z, c]
  | _ => return []

/-- A function on a cell: 16 words. -/
def zmP (b : Bool) (s : String) (cs : List Va) (z : Va) : B PV := do
  let r ← hor b (cs.drop 2) z
  let r ← ma b "" z r (cs.getD 1 z)
  fast s (cs.getD 0 z) r

/-- `z ↦ H, φ`. -/
def zmK (b : Bool) : List Va → List Va → B (List Va)
  | [z], cs => do
    let H ← zmP b "H" (cs.take 16) z
    let p ← zmP b "p" (cs.drop 16) z
    return [H.h, H.l, p.h, p.l]
  | _, _ => return []

/-- `n ↦ n^(-1/3)`. -/
def cbK (b : Bool) : List Va → List Va → B (List Va)
  | [n], [g, c] => do
    let f ← ma b "f" n g (.c 0xbff0000000000000)
    let p ← ma b "" (.c 0x3fbc67c9ff9c1ce0) f (.c 0xbfbff4c33f8fa07c)
    let p ← ma b "" p f (.c 0x3fc26fabb85cb534)
    let p ← ma b "" p f (.c 0xbfc61f9add3c0ca4)
    let p ← ma b "" p f (.c 0x3fcc71c71c71c71c)
    let p ← ma b "p" p f (.c 0xbfd5555555555555)
    let y ← ma b "y" (← mul "" c f) p c
    let y2 ← prd b "y2" y y
    let y3 ← prd b "y3" y2.h y
    let e3 ← ma b "" y2.l y y3.l
    let w ← prd b "w" y3.h n
    let e ← ma b "" e3 n w.l
    let r ← sub "r" (← sub "" one w.h) e
    let d ← mul "d" (← mul "" y r) (← ma b "" (.c 0x3fcc71c71c71c71c) r (.c 0x3fd5555555555555))
    let h ← fast "h" y d
    return [h.h, h.l]
  | _, _ => return []

/-- `s, H, y, δ, i ↦ t, q, τ, ν, w, k`: `q = y⁴`, `τ = t·y²`, `w` the place in the row of `R`, its number in the low bits of `k`; the
rows have the centers `δ + k·g`, `i = 1/g`. -/
def tK (b : Bool) : List Va → B (List Va)
  | [sh, sl, Hh, Hl, yh, yl, g, i, δ] => do
    let y2 ← nrm "u" (← mdd b "y2" ⟨yh, yl⟩ ⟨yh, yl⟩)
    let q2 ← nrm "q" (← mdd b "y4" y2 y2)
    let t ← nrm "t" (← mdd b "" (← nrm "" (← mdd b "" ⟨sh, sl⟩ q2)) ⟨Hh, Hl⟩)
    let τ ← mul "ta" t.h y2.h
    let ν ← ma b "nu" (← mul "" (← mul "" (.c 0x4080000000000000) y2.h) y2.h) y2.h (.c 0xbff0000000000000)
    let k ← add "k" (← mul "" (← sub "" t.h δ) i) cSh
    let j ← sub "j" k cSh
    let w ← add "w" (← sub "" t.h (← ma b "" g j δ)) t.l
    return [q2.h, τ, ν, w, k]
  | _ => return []

/-- `q, τ, ν ↦ A, B`. -/
def abK (b : Bool) : List Va → List Va → B (List Va)
  | [q, τ, ν], cs => do
    let u ← mul "u" (← sub "" τ (cs.getD 102 q)) (cs.getD 103 q)
    let A ← tri b [16, 13, 11, 8, 5] (cs.take 53) u ν
    let B ← tri b [16, 13, 10, 7, 3] ((cs.drop 53).take 49) u ν
    return [A, ← mul "B" B q]
  | _, _ => return []

/-- `w ↦ R, R'`: `R = h + l`. -/
def airyK (b : Bool) : List Va → List Va → B (List Va)
  | [w], T => do
    let c := T.drop 4
    let P ← hor b c w
    let D ← hor b (← (c.zipIdx.mapM fun (x, i) => mul "" (.c ([0x4000000000000000, 0x4008000000000000, 0x4010000000000000, 0x4014000000000000,
      0x4018000000000000, 0x401c000000000000, 0x4020000000000000, 0x4022000000000000, 0x4024000000000000, 0x4026000000000000, 0x4028000000000000,
      0x402a000000000000].getD i 0)) x)) w
    let p ← prd b "p" w (T.getD 2 w)
    let v ← two "v" (T.getD 0 w) p.h
    let D ← ma b "D" w D (T.getD 2 w)
    let m ← add "" (← add "" p.l (← ma b "" w (T.getD 3 w) (T.getD 1 w))) v.l
    let l ← ma b "l" (← mul "" w w) P m
    return [v.h, l, D]
  | _, _ => return []

/-- The value from `y`, `φ`, `R`, `R'`, `A`, `B`. -/
def outK (b : Bool) : List Va → B (List Va)
  | [yh, yl, ph, pl, h, l, D, A, B] => do
    let v ← two "v" h l
    let c ← ma b "" v.h A (← mul "" B D).neg
    let v ← nrm "f" ⟨v.h, ← add "" v.l c⟩
    let a ← nrm "a" (← mdd b "" ⟨yh, yl⟩ ⟨ph, pl⟩)
    let r ← mdd b "g" a v
    return [← add "" r.h r.l]
  | _ => return []

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The low 32 bits of a double. -/
def loE (a : Exp Γ .f64) : Exp Γ .u32 := .trunc (.bits64 a)

/-- The rows of `ExpFn`, `TurnFn` and the like: a table of rows of `2^s` words, all of `ks`. -/
def cbLd : Ld := ⟨"jnf_rcbrt", F32.TrnData.CB, 1, [0, 1], 0⟩
def zmLd : Ld := ⟨"jn_turn_z", ProgData.Zm, 5, List.range 32, 0⟩
def abLd : Ld := ⟨"jn_turn_ab", ProgData.TurnAB, 7, List.range 104, 0⟩
def airyLd : Ld := ⟨"jn_airy", ProgData.Airy, 4, List.range 16, 0⟩

/-- The part of `x^2 - n^2`: on `[x, n]`. -/
def turnB (b : Bool) : Exp [.u32, .f64, .f64, .f64, .f64, .f64] .f64 :=
  -- [r0, δ, i, g, x, n]
  .note (.rem "s = x^2 - n^2, Z = s/(x^2 + n^2), and the cell of Z") <|
  .unpack (ts := f64s 4) (names := ["sh", "sl", "z", "c"])
    (.call (ps := f64s 2) (params := ["n", "x"]) (nm b "bessel_turn_sq") .hot (kerP 2 4 (sqK b)) (.tcons (v# 5) (.tcons (v# 4) .tnil))) <|
  -- [c, z, sl, sh, r0, δ, i, g, x, n]
  .note (.rem "t = s*n^(-4/3)*H(Z)") <|
  .unpack (ts := f64s 4) (names := ["Hh", "Hl", "ph", "pl"])
    (.call (ps := [.u32, .f64]) (params := ["i", "z"]) (nm b "bessel_turn_z") .hot (kerE 1 4 [zmLd] (zmK b)) (.tcons (loE (v# 0)) (.tcons (v# 1) .tnil))) <|
  .unpack (ts := f64s 2) (names := ["yh", "yl"])
    (.call (ps := [.u32, .f64]) (params := ["i", "n"]) (nm b "bessel_rcbrt") .hot (kerE 1 2 [cbLd] (cbK b))
      (.tcons (.trunc (.shr (.bits64 (v# 13)) 50)) (.tcons (v# 13) .tnil))) <|
  -- [yl, yh, pl, ph, Hl, Hh, c, z, sl, sh, r0, δ, i, g, x, n]
  .unpack (ts := f64s 5) (names := ["q", "ta", "nu", "w", "k"])
    (.call (ps := f64s 9) (params := ["sh", "sl", "Hh", "Hl", "yh", "yl", "g", "i", "d"]) (nm b "bessel_turn_t") .hot (kerP 9 5 (tK b))
      (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 13) (.tcons (v# 12) (.tcons (v# 11) .tnil)))))))))) <|
  -- [k, w, ν, τ, q, yl, yh, pl, ph, Hl, Hh, c, z, sl, sh, r0, …]
  .note (.rem "Airy's function: f = n^(-1/3)*phi*(R*(1 + A) - R'*B)") <|
  .unpack (ts := f64s 2) (names := ["A", "B"])
    (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "q", "ta", "nu"]) (nm b "bessel_turn_ab") .hot (kerE 3 2 [abLd] (abK b))
      (.tcons (.ite (.lt64 (.f64 0) (v# 3)) (.word 1#32) (.word 0#32)) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) .tnil))))) <|
  -- [B, A, k, w, ν, τ, q, yl, yh, pl, ph, Hl, Hh, c, z, sl, sh, r0, …]
  .unpack (ts := f64s 3) (names := ["Rh", "Rl", "D"])
    (.call (ps := [.u32, .f64]) (params := ["i", "w"]) (nm b "bessel_airy") .hot (kerE 1 3 [airyLd] (airyK b))
      (.tcons (.iadd (loE (v# 2)) (v# 17)) (.tcons (v# 3) .tnil))) <|
  -- [D, Rl, Rh, B, A, k, w, ν, τ, q, yl, yh, pl, ph, …]
  .unpack (ts := f64s 1) (names := ["f"])
    (.call (ps := f64s 9) (params := ["yh", "yl", "ph", "pl", "Rh", "Rl", "D", "A", "B"]) (nm b "bessel_turn_out") .hot (kerP 9 1 (outK b))
      (.tcons (v# 11) (.tcons (v# 10) (.tcons (v# 13) (.tcons (v# 12) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 4) (.tcons (v# 3) .tnil)))))))))) (v# 0)

/-- `J_n(x)`, or `Y_n(x)` for `y`. -/
def turnE (b y : Bool) (n x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .u32]) (params := ["n", "x", "g", "i", "d", "r"]) (nm b "bessel_turn") .dontCare (turnB b)
    (.tcons n (.tcons x (.tcons (.f64 (if y then 0x3fd9000000000000 else 0x3fdb000000000000)) (.tcons (.f64 (if y then 0x40047ae147ae147b else 0x4002f684bda12f68))
      (.tcons (.f64 (if y then 0x3fb4000000000000 else 0x3fce000000000000)) (.tcons (.word (if y then 13#32 else 45#32)) .tnil))))))

end

end Mathri.Special.BesselN.F64
