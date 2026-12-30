/-
The binary64 `J_n` and `Y_n` for `2 ≤ n ≤ 15` and `x` not far above `n`, as programs. Below a bound of each order (`powE`), with
`x = m·2^e`

    J_n = m^n·A(x²)·2^(ne),   Y_n = -m^(-n)·B(x²)·2^(-ne) + (2/π)·log(x/2)·J_n,

and above it (`lomE`) Lommel's polynomials `P`, `Q` in `1/x²` times the rows of the orders 0 and 1 (`Mathri.Special.BesselJ.F64.rowV`).
-/
module

public import Mathri.Special.BesselN.F64.ExpFn
public import Mathri.Special.BesselJ.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open B

/-- `m, b₁, b₂, b₄, b₈ ↦ m^n`, a pair: `b_i` is 2 if `n` has the bit `i`, else 0. -/
def powK (b : Bool) : List Va → B (List Va)
  | [m, b1, b2, b4, b8] => do
    let z := Va.c 0
    let m2 ← nrm "m2" (← prd b "" m m)
    let m4 ← nrm "m4" (← mdd b "" m2 m2)
    let m8 ← nrm "m8" (← mdd b "" m4 m4)
    let s1 ← sel "s1" z b1 m one
    let p2 ← sel "s2" z b2 m2.h one; let q2 ← sel "t2" z b2 m2.l z
    let p4 ← sel "s4" z b4 m4.h one; let q4 ← sel "t4" z b4 m4.l z
    let p8 ← sel "s8" z b8 m8.h one; let q8 ← sel "t8" z b8 m8.l z
    let u ← nrm "u" (← mds b "" ⟨p2, q2⟩ s1)
    let v ← nrm "v" (← mdd b "" ⟨p4, q4⟩ ⟨p8, q8⟩)
    let r ← nrm "p" (← mdd b "" u v)
    return [r.h, r.l]
  | _ => return []

/-- `x²` as a pair, 0 below `2^-500`. -/
def xqD (b : Bool) (x : Va) : B PV := do
  let y ← sel "x1" x (.c 0x20b0000000000000) (.c 0) x
  prd b "xq" y y

/-- `x, m^n ↦ m^n·A(x²)`. -/
def pjK (b : Bool) : List Va → List Va → B (List Va)
  | [x, ph, pl], T => do
    let c := fun i => T.getD i x
    let z ← mds b "" (← xqD b x) (c 21)
    let y ← two "" (.c 0xbff0000000000000) z.h
    let z ← nrm "z" ⟨y.h, ← add "" y.l z.l⟩
    let H ← addP "" ⟨c 4, c 5⟩ (← mds b "" z (← hor b ((T.drop 6).take 15) z.h))
    let H ← mdd b "" (← nrm "" H) z
    let G ← two "" (c 2) H.h
    let G ← mdd b "" (← nrm "" ⟨G.h, ← add "" G.l (← add "" H.l (c 3))⟩) z
    let H ← two "" (c 0) G.h
    let H ← nrm "h" ⟨H.h, ← add "" H.l (← add "" G.l (c 1))⟩
    let J ← nrm "J" (← mds b "" (← mdd b "" ⟨ph, pl⟩ H) (c 22))
    return [J.h, J.l]
  | _, _ => return []

/-- `x, m^n ↦ -m^(-n)·B(x²)`: 16 words of `B`, then the two numbers of the row. -/
def pyK (b : Bool) : List Va → List Va → B (List Va)
  | [x, ph, pl], T => do
    let c := fun i => T.getD i x
    let z ← nrm "z" (← mds b "" (← xqD b x) (c 16))
    let y ← mds b "" z (c 1)
    let h ← mul "" (← mul "" z.h z.h) (← hor b ((T.drop 2).take 14) z.h)
    let H ← two "" one y.h
    let H ← nrm "h" ⟨H.h, ← add "" H.l (← add "" y.l h)⟩
    let Y ← nrm "Y" (← divd b "" (← nrm "" (← mds b "" H (c 17))) ⟨ph, pl⟩)
    return [Y.h, Y.l]
  | _, _ => return []

/-- A polynomial of 8 coefficients in the pair `t`, by Horner's scheme, a pair. -/
def chorn (b : Bool) (c : List Va) (t : PV) : B PV := do
  let rec go : List Va → Va → Option Va → B PV
    | [], h, e => fast "" h (e.getD (.c 0))
    | a :: l, h, e => do
      let p ← prd b "" h t.h
      let s ← two "" p.h a
      let d ← add "" (← mul "" h t.l) (← add "" p.l s.l)
      let e' ← match e with
        | none => pure d
        | some e => ma b "" e t.h d
      go l s.h (some e')
  go (c.take 7).reverse (c.getD 7 (.c 0)) none

/-- `x, f₁, f₀, o ↦ P·f₁ + Q·f₀`, `o` 2 for an odd order, else 0. -/
def lomK (b : Bool) : List Va → List Va → B (List Va)
  | [x, f1, g1, f0, g0, o], L => do
    let z := Va.c 0
    let q ← div "" one x
    let p ← prd b "" q x
    let l ← div "" (← sub "" (← sub "" one p.h) p.l) x
    let i ← fast "i" q l
    let t ← nrm "t" (← mdd b "" i i)
    let P ← chorn b (L.take 8) t
    let Q ← chorn b (L.drop 8) t
    let ph ← sel "ph" z o one i.h; let pl ← sel "pl" z o z i.l
    let qh ← sel "qh" z o i.h one; let ql ← sel "ql" z o i.l z
    let P ← nrm "P" (← mdd b "" P ⟨ph, pl⟩)
    let Q ← nrm "Q" (← mdd b "" Q ⟨qh, ql⟩)
    let u ← nrm "u" (← mdd b "" P ⟨f1, g1⟩)
    let v ← nrm "v" (← mdd b "" Q ⟨f0, g0⟩)
    let r ← addP "s" u v
    return [← add "" r.h r.l]
  | _, _ => return []

section
variable {Γ : List Ty}

def pjLd : List Ld := [⟨"jn_small", ProgData.SmallJ, 5, List.range 23, 0⟩]
def pyLd : List Ld := [⟨"yn_small", ProgData.SmallY, 4, List.range 16, 0⟩, ⟨"jn_small", ProgData.SmallJ, 5, [23, 24], 0⟩]
def lomLd : List Ld := [⟨"jn_lommel", ProgData.Lommel, 4, List.range 16, 0⟩]

/-- 2 if `m` has the bit `i`, else 0. -/
def bitE (m : Exp Γ .u32) (i : ℕ) : Exp Γ .f64 := .ofBits64 (.shl (.zext (.and (if i = 0 then m else .shr m i) (.word 1#32))) 62)

/-- `a·2^(k - 2000)` in two steps, on `[k, a, …]`, `k ≤ 4000`. -/
def sc2E : Exp (.u64 :: .f64 :: Γ) .f64 :=
  .let_ "e1" (.shr (v# 0) 1) <|
  .mul64 (.mul64 (v# 2) (.ofBits64 (.shl (.iadd (v# 0) (.word 23#64)) 52)))
    (.ofBits64 (.shl (.iadd (.isub (v# 1) (v# 0)) (.word 23#64)) 52))

/-- `J_n`, on `[J.l, J.h, ne, …]`: `ne` is `n·e + 2^20`. -/
def jEnd : Exp (.f64 :: .f64 :: .u64 :: Γ) .f64 :=
  .let_ "a" (.add64 (v# 1) (v# 0)) <|
  .let_ "k" (.isub (.ite (.ult (v# 3) (.word 0xff830#64)) (.word 0xff830#64) (v# 3)) (.word 0xff830#64)) <|
  .note (.rem "times 2^(n*e), in two steps: the result may be subnormal") sc2E

/-- `Y_n`, on `[Y.l, Y.h, J.l, J.h, ne, x, …]`. -/
def yEnd (b : Bool) (W : Log2.L64Words) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "(2/pi)*log(x/2)*J, negligible below 2^-30") <|
  .unpack (ts := f64s 2) (names := ["lh", "ll"])
    (.let_ "xh" (.ite (.lt64 (v# 5) (.f64 0x3e10000000000000)) (.f64 0x3e00000000000000) (.mul64 (v# 5) (.f64 0x3fe0000000000000)))
      (Mathri.Special.F64.lnPairIR b W)) <|
  -- [ll, lh, Yl, Yh, Jl, Jh, ne, x, …]
  .let_ "c" (.mul64 (.mul64 (.f64 0x3fe45f306dc9c883) (.add64 (v# 1) (v# 0))) (.add64 (v# 5) (v# 4))) <|
  .let_ "e2" (.shl (v# 7) 1) <|
  .let_ "e3" (.isub (.ite (.ult (v# 0) (.word 0x1ffc18#64)) (.word 0x1ffc18#64) (v# 0)) (.word 0x1ffc01#64)) <|
  -- [e3, e2, c, ll, lh, Yl, Yh, Jl, Jh, ne, x, …]
  .let_ "a" (.add64 (v# 6) (.add64 (v# 5) (.mul64 (v# 2) (.ofBits64 (.shl (v# 0) 52))))) <|
  .let_ "k0" (.isub (.word 0x1007d0#64) (v# 10)) <|
  .let_ "k" (.ite (.ult (.word 4000#64) (v# 0)) (.word 4000#64) (v# 0)) <|
  .let_ "a1" (v# 2) (.let_ "k1" (v# 1) (.note (.rem "times 2^(-n*e), in two steps: the result may overflow") sc2E))

/-- By powers, on `[x, m]`. -/
def powB (b y : Bool) (W : Log2.L64Words) : Exp [.f64, .u32] .f64 :=
  .note (.rem "x = t*2^e; from a subnormal x by way of 2^600*x") <|
  .let_ "sub" (.lt64 (v# 0) (.f64 0x0170000000000000)) <|
  .let_ "u" (.bits64 (.mul64 (v# 1) (.ite (v# 0) (.f64 0x6570000000000000) (.f64 0x3ff0000000000000)))) <|
  .let_ "e" (.isub (.shr (v# 0) 52) (.ite (v# 1) (.word 1623#64) (.word 1023#64))) <|
  .let_ "t" (.ofBits64 (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64))) <|
  .let_ "ne" (.iadd (.imul (v# 1) (.zext (v# 5))) (.word 0x100000#64)) <|
  -- [ne, t, e, u, sub, x, m]
  .let_ "i" (.isub (v# 6) (.word 2#32)) <|
  .unpack (ts := f64s 2) (names := ["ph", "pl"])
    (.call (ps := f64s 5) (params := ["t", "b1", "b2", "b4", "b8"]) (nm b "bessel_small_pow") .hot (kerP 5 2 (powK b))
      (.tcons (v# 2) (.tcons (bitE (v# 7) 0) (.tcons (bitE (v# 7) 1) (.tcons (bitE (v# 7) 2) (.tcons (bitE (v# 7) 3) .tnil)))))) <|
  -- [pl, ph, i, ne, t, e, u, sub, x, m]
  if y then
    .let_ "x1" (v# 8) <|
    .let_ "ne1" (v# 4) <|
    .unpack (ts := f64s 2) (names := ["Jh", "Jl"])
      (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "x", "ph", "pl"]) (nm b "jn_small") .hot (kerE 3 2 pjLd (pjK b))
        (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 3) (.tcons (v# 2) .tnil))))) <|
    -- [Jl, Jh, ne1, x1, pl, ph, i, …]
    .unpack (ts := f64s 2) (names := ["Yh", "Yl"])
      (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "x", "ph", "pl"]) (nm b "yn_small") .hot (kerE 3 2 pyLd (pyK b))
        (.tcons (v# 6) (.tcons (v# 3) (.tcons (v# 5) (.tcons (v# 4) .tnil))))) (yEnd b W)
  else
    .let_ "ne1" (v# 3) <|
    .unpack (ts := f64s 2) (names := ["Jh", "Jl"])
      (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "x", "ph", "pl"]) (nm b "jn_small") .hot (kerE 3 2 pjLd (pjK b))
        (.tcons (v# 3) (.tcons (v# 9) (.tcons (v# 2) (.tcons (v# 1) .tnil))))) jEnd

/-- By Lommel's polynomials, on `[x, m]`. -/
def lomB (b y : Bool) : Exp [.f64, .u32] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "x1" (v# 1) <|
  .let_ "r" (if y then BesselJ.F64.ixYIR b else BesselJ.F64.ixJIR b (v# 0)) <|
  -- [r, x1, ux, x, m]
  .note (.rem "the orders 0 and 1: the rows of their tables") <|
  .unpack (ts := f64s 2) (names := ["f0", "g0"])
    (if y then BesselJ.F64.rowCall "y0_p0" b "y0_rows" BesselJ.F64.Data.Y0T (v# 1) (v# 0) else BesselJ.F64.rowCall "j0_p0" b "j0_rows" BesselJ.F64.Data.J0T (v# 1) (v# 0)) <|
  .unpack (ts := f64s 2) (names := ["f1", "g1"])
    (if y then BesselJ.F64.rowCall "y1_p0" b "y1_rows" BesselJ.F64.Data.Y1T (v# 3) (v# 2) else BesselJ.F64.rowCall "j1_p0" b "j1_rows" BesselJ.F64.Data.J1T (v# 3) (v# 2)) <|
  -- [g1, f1, g0, f0, r, x1, ux, x, m]
  .note (.rem "Lommel's polynomials: P*f1 + Q*f0") <|
  .call (ps := [.u32, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["i", "x", "f1", "g1", "f0", "g0", "o"]) (nm b "bessel_lommel") .dontCare (kerE1 6 lomLd (lomK b))
    (.tcons (.isub (v# 8) (.word 2#32)) (.tcons (v# 7) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 3) (.tcons (v# 2) (.tcons (bitE (v# 8) 0) .tnil)))))))

/-- `J_n(x)`, or `Y_n(x)` for `y`; `m` is `n` as a word. -/
def smallE (b y : Bool) (W : Log2.L64Words) (x : Exp Γ .f64) (m : Exp Γ .u32) : Exp Γ .f64 :=
  .ite (.lt64 x (.ofBits64 (.table "jn_small" ProgData.SmallJ (.iadd (.shl (.isub m (.word 2#32)) 5) (.word (if y then 26#32 else 25#32))))))
    (.call (ps := [.u32, .f64]) (params := ["n", "x"]) (nm b (if y then "yn_power" else "jn_power")) .dontCare (powB b y W) (.tcons m (.tcons x .tnil)))
    (.call (ps := [.u32, .f64]) (params := ["n", "x"]) (nm b (if y then "yn_lommel" else "jn_lommel")) .dontCare (lomB b y) (.tcons m (.tcons x .tnil)))

end

end Mathri.Special.BesselN.F64
