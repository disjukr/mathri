/-
The binary64 Fresnel integrals `S` (`c = false`) and `C` (`c = true`) as a MathriIR program, in round-to-nearest, with
FMA (`b`) or without. For `a = |x|`, the sign of `x` put on the result:

    a < 1/2              S: a³·(1/2 + P(a⁴)), C: a - a·(a⁴·Q(a⁴))
    1/2 ≤ a < 5.875      the row of a: S or C at c + z, z = a - c exact
    5.875 ≤ a < 2^53     1/2 - F·cos θ - G·sin θ, 1/2 + F·sin θ - G·cos θ, θ = πa²/2, F and G in 1/a
    otherwise            1/2 for the large a; for the small, C: a, S: (π/6)·a³ by the mantissa and the exponent; NaN

For the auxiliary functions `a² = n + (g + l)` exactly below `2^21`, `n` the nearest integer: by the product and its
error (`redF`); from `2^21` on by the integer square of the mantissa, with one rounding of `g` (`redI`). With `φ = π(g + l)/2`
and the quadrant `j = n` for `S`, `n + 1` for `C`, the result is `1/2 + σV = σ·(σ/2 + V)`, `σ = -1` for `j = 0, 3` modulo 4:

    V = F·cos φ + G·sin φ  (j even),   V = F·sin φ - G·cos φ  (j odd).
-/
module

public import Mathri.Special.Fresnel.F64.Cells
public import Mathri.Special.Fresnel.F64.Ops
public import Mathri.F64.Hi26
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

/-- The words of `2^-40`, `2^-30`, `1/2`, `47/8`, `2^21`, `2^53`, `2^-360`, `∞`. -/
def wLS : BitVec 64 := 0x3d70000000000000#64
def wLC : BitVec 64 := 0x3e10000000000000#64
def wH : BitVec 64 := 0x3fe0000000000000#64
def wX0 : BitVec 64 := 0x4017800000000000#64
def w21 : BitVec 64 := 0x4140000000000000#64
def w53 : BitVec 64 := 0x4340000000000000#64
def wT0 : BitVec 64 := 0x2970000000000000#64
def wIn : BitVec 64 := 0x7ff0000000000000#64
/-- The mantissa. -/
def wM : BitVec 64 := 0x000fffffffffffff#64
/-- `1.5·2^52`, `2^-64`, `1/4`, `3/2`, `2^-540`. -/
def wS : ℕ := 0x4338000000000000
def w64 : ℕ := 0x3bf0000000000000
def wQ : ℕ := 0x3fd0000000000000
def wTh : ℕ := 0x3ff8000000000000
def wSc : ℕ := 0x1e30000000000000

/-- `a²` and its error. -/
def sqOps : List SL.Op := sl% [a] { (h, l) := a * a; }
def sqOpsN : List SL.Op := sl% [a] { (h, l) := dk(a, a); }

/-! ## The model -/

/-- The value `i` of a run. -/
def out (ops : List SL.Op) (as : List Binary64) (i : ℕ) : Binary64 := (SL.run ops as).getD i (SL.word 0)

/-- `q/2 + t`. -/
def halfF (b : Bool) (q t : Binary64) : Binary64 := if b then ExecFloat.Binary.fma q (d64 wH.toNat) t else q * d64 wH.toNat + t

/-- `a < 1/2`. -/
def smF (b c : Bool) (a : Binary64) : Binary64 :=
  if c then
    if b then ExecFloat.Binary.fma (-a) (out smallCOps [a] 0) a else a - a * out smallCOpsN [a] 0
  else halfF b (out (if b then smallSOps else smallSOpsN) [a] (if b then 12 else 19)) (out (if b then smallSOps else smallSOpsN) [a] 0)

/-- `a²` rounded and its error. -/
def sqF (b : Bool) (a : Binary64) : Binary64 × Binary64 :=
  if b then (out sqOps [a] 1, out sqOps [a] 0) else (out sqOpsN [a] 1, out sqOpsN [a] 0)

/-- `m`, `sl`: the functions of the reduced argument. -/
def trigF (b : Bool) (f l : Binary64) : Binary64 × Binary64 :=
  if b then (out farTOps [f, l] 0, out farTOps [f, l] 1) else (out farTOpsN [f, l] 0, out farTOpsN [f, l] 2)

/-- `G`, `F1`, `F`: the auxiliary functions. -/
def auxF (b : Bool) (r fh dr : Binary64) : Binary64 × Binary64 × Binary64 :=
  if b then (out farAOps [r, fh, dr] 0, out farAOps [r, fh, dr] 3, out farAOps [r, fh, dr] 2)
  else (out farAOpsN [r, fh, dr] 0, out farAOpsN [r, fh, dr] 3, out farAOpsN [r, fh, dr] 2)

/-- `h + F·(u + ul) + G·y`. -/
def comF (b : Bool) (h fh f1 F G u ul y : Binary64) : Binary64 :=
  if b then out farSOps [h, fh, f1, F, G, u, ul, y] 4 + out farSOps [h, fh, f1, F, G, u, ul, y] 0
  else out farSOpsN [h, fh, f1, F, G, u, ul, y] 7 + out farSOpsN [h, fh, f1, F, G, u, ul, y] 0

/-- `a² = n + (g + l)`, below `2^21`: `(g, l, n)`. -/
def redF (b : Bool) (a : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let q := sqF b a
  let k := q.1 + d64 wS
  (q.1 - (k - d64 wS), q.2, bits64 k)

/-- `2^62·a²` modulo `2^64`, from `2^21` on, by the word of `a`. -/
def sqW (ax : BitVec 64) : BitVec 64 :=
  let m := (ax &&& wM) ||| 0x0010000000000000#64
  (m * m) <<< (((ax >>> 52) * 2#64 - 2088#64).toNat % 64)

/-- `a² = n + g`, from `2^21` on. -/
def redI (ax : BitVec 64) : Binary64 × Binary64 × BitVec 64 :=
  (cvt64F (sqW ax <<< 2) * d64 w64, d64 0, (sqW ax + 0x2000000000000000#64) >>> 62)

/-- `1 - a·s`, `s` of 26 bits next to `1/a`. -/
noncomputable def resF (b : Bool) (a s : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (-a) s (d64 wO.toNat) else (d64 wO.toNat - hi26 a * s) - (a - hi26 a) * s

/-- `σ·(…)` for the reduced argument, `j` the quadrant. -/
noncomputable def farJ (b : Bool) (a g l : Binary64) (j : BitVec 64) : Binary64 :=
  let r := d64 wO.toNat / a
  let s := hi26 r
  let fh := s * d64 wQ
  let dr := resF b a s * (r * d64 wQ)
  let f := g + l
  let t := g * d64 wTh
  let q := trigF b f l
  let w := auxF b r fh dr
  let sg := ((j + 3#64) &&& 2#64) <<< 62
  let h : Binary64 := ExecFloat.Binary.ofNatBits (wH ^^^ sg).toNat
  let u := if (j &&& 1#64) = 0#64 then d64 wO.toNat else t
  let ul := if (j &&& 1#64) = 0#64 then -q.1 else q.2
  let y := if (j &&& 1#64) = 0#64 then t + q.2 else q.1 - d64 wO.toNat
  let v := comF b h fh w.2.1 w.2.2 w.1 u ul y
  ExecFloat.Binary.ofNatBits (bits64 v ^^^ sg).toNat

/-- `5.875 ≤ a < 2^53`. -/
noncomputable def farF (b c : Bool) (a : Binary64) : Binary64 :=
  let q := if (bits64 a).toNat < w21.toNat then redF b a else redI (bits64 a)
  farJ b a q.1 q.2.1 (if c then q.2.2 + 1#64 else q.2.2)

/-- `(π/6)·a³` for `2^-360 ≤ a < 2^-40`. -/
def tinyF (b : Bool) (ax : BitVec 64) : Binary64 :=
  let m : Binary64 := ExecFloat.Binary.ofNatBits ((ax &&& wM) ||| wO).toNat
  halfF b (out (if b then tinySOps else tinySOpsN) [m] (if b then 4 else 6)) (out (if b then tinySOps else tinySOpsN) [m] 0) *
    d64 wSc * ExecFloat.Binary.ofNatBits (((ax >>> 52) * 3#64 - 1506#64) <<< 52).toNat

/-- The large `a`. -/
def bigF (ax : BitVec 64) : Binary64 := if wIn.toNat < ax.toNat then d64 0x7ff8000000000000 else d64 wH.toNat

/-- The `a` out of the main range. -/
def coldF (b c : Bool) (ax : BitVec 64) : Binary64 :=
  if c then if ax.toNat < wO.toNat then ExecFloat.Binary.ofNatBits ax.toNat else bigF ax
  else if ax.toNat < wO.toNat then if ax.toNat < wT0.toNat then d64 0 else tinyF b ax else bigF ax

/-- The function of `a = |x|`, by its word. -/
noncomputable def absF (b c : Bool) (T : List (BitVec 64)) (ax : BitVec 64) : Binary64 :=
  let w := if c then wLC else wLS
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  if (ax - w).toNat < (w53 - w).toNat then
    if ax.toNat < wH.toNat then smF b c a
    else if ax.toNat < wX0.toNat then (rowF b T a).1 + (rowF b T a).2
    else farF b c a
  else coldF b c ax

/-- The model. -/
noncomputable def frF (b c : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 := a64Sgn (absF b c T (absW x)) x

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The value `i` after a run. -/
def oIR (ops : List SL.Op) (n i : ℕ) : Exp (SL.Ctx Γ (SL.after ops n)) .f64 := SL.varIR (SL.after ops n) i

theorem oIR_eval (ops : List SL.Op) (n i : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (oIR ops n i).evalP rwPool (SL.runEnv ops n ρ) = out ops (SL.vals n ρ) i := SL.varIR_run rwPool ops n i ρ

/-- `halfF`, on `[a, …]`, by the kernel with the results at `i` and `0`. -/
def halfIR (b : Bool) (ops : List SL.Op) (i : ℕ) : Exp (.f64 :: Γ) .f64 :=
  SL.compile (Γ := Γ) ops 1 (if b then .fma64 (oIR ops 1 i) (.f64 wH.toNat) (oIR ops 1 0)
    else .add64 (.mul64 (oIR ops 1 i) (.f64 wH.toNat)) (oIR ops 1 0))

/-- The value `0` of a run on `[a, …]`. -/
def out1 (ops : List SL.Op) : Exp (.f64 :: Γ) .f64 := SL.compile (Γ := Γ) ops 1 (oIR ops 1 0)

/-- `smF`, on `[a, …]`. -/
def smIR (b c : Bool) : Exp (.f64 :: Γ) .f64 :=
  .let_ "a1" (v# 0) <|
  if c then
    .let_ "u" (if b then out1 smallCOps else out1 smallCOpsN) <|
    if b then .fma64 (.neg64 (v# 1)) (v# 0) (v# 1) else .sub64 (v# 1) (.mul64 (v# 1) (v# 0))
  else if b then halfIR true smallSOps 12 else halfIR false smallSOpsN 19

/-- Two and three results of a run. -/
def out2 (ops : List SL.Op) (n i j : ℕ) : Exp (SL.Ctx Γ n) (.tup [.f64, .f64]) :=
  SL.compile ops n (.tcons (oIR ops n i) (.tcons (oIR ops n j) .tnil))
def out3 (ops : List SL.Op) (n i j k : ℕ) : Exp (SL.Ctx Γ n) (.tup [.f64, .f64, .f64]) :=
  SL.compile ops n (.tcons (oIR ops n i) (.tcons (oIR ops n j) (.tcons (oIR ops n k) .tnil)))

/-- `sqF`, on `[a, …]`. -/
def sqIR (b : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  if b then out2 (Γ := Γ) sqOps 1 1 0 else out2 (Γ := Γ) sqOpsN 1 1 0

/-- `trigF`, on `[f, l, …]`. -/
def trigIR (b : Bool) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  if b then out2 (Γ := Γ) farTOps 2 0 1 else out2 (Γ := Γ) farTOpsN 2 0 2

/-- `auxF`, on `[r, fh, dr, …]`. -/
def auxIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  if b then out3 (Γ := Γ) farAOps 3 0 3 2 else out3 (Γ := Γ) farAOpsN 3 0 3 2

/-- `redF`, on `[a, …]`. -/
def redFIR (b : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  .note (.rem "a^2 = h + l = n + (g + l), n the integer next to h, in the low bits of k.") <|
  .let_ "a1" (v# 0) <|
  .unpack (names := ["h", "l"]) (sqIR b) <|
  -- [l, h, a1, a, …]
  .let_ "k" (.add64 (v# 1) (.f64 wS)) <|
  .tcons (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wS))) (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))

/-- `redI`, on `[a, ax, …]`. -/
def redIIR : Exp (.f64 :: .u64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  .note (.rem "a >= 2^21: w = 2^62*a^2 modulo 2^64 by the integer mantissa.") <|
  .let_ "m" (.or (.and (v# 1) (.word wM)) (.word 0x0010000000000000#64)) <|
  .let_ "w" (.shlv (.imul (v# 0) (v# 0)) (.isub (.imul (.shr (v# 2) 52) (.word 2#64)) (.word 2088#64))) <|
  .tcons (.mul64 (.cvt64 (.shl (v# 0) 2)) (.f64 w64)) (.tcons (.f64 0) (.tcons (.shr (.iadd (v# 0) (.word 0x2000000000000000#64)) 62) .tnil))

/-- `resF`, on `[s, r, …, a]`. -/
def resIR (b : Bool) (a s : Exp Γ .f64) (a' s' : Exp (.f64 :: Γ) .f64) : Exp Γ .f64 :=
  if b then .fma64 (.neg64 a) s (.f64 wO.toNat)
  else .let_ "ah" (hi26IR a) <| .sub64 (.sub64 (.f64 wO.toNat) (.mul64 (v# 0) s')) (.mul64 (.sub64 a' (v# 0)) s')

/-- The sum of the two results of the last kernel. -/
def sumIR (ops : List SL.Op) (n i : ℕ) : Exp (SL.Ctx Γ n) .f64 := SL.compile ops n (.add64 (oIR ops n i) (oIR ops n 0))

/-- `comF`, on `[h, fh, f1, F, G, u, ul, y, …]`. -/
def comIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if b then sumIR (Γ := Γ) farSOps 8 4 else sumIR (Γ := Γ) farSOpsN 8 7

/-- `farJ`, on `[j, l, g, a, …]`. -/
def farJIR (b : Bool) : Exp (.u64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nr = 1/a; fh + dr = r/4, fh of 26 bits.") <|
  .let_ "r" (.div64 (.f64 wO.toNat) (v# 3)) <|
  .let_ "rs" (hi26IR (v# 0)) <|
  -- [rs, r, j, l, g, a, …]
  .let_ "d" (resIR b (v# 5) (v# 0) (v# 6) (v# 1)) <|
  .let_ "dr" (.mul64 (v# 0) (.mul64 (v# 2) (.f64 wQ))) <|
  .let_ "fh" (.mul64 (v# 2) (.f64 wQ)) <|
  .let_ "r1" (v# 4) <|
  .note (.rem "The auxiliary functions: F = fh + F1 = r*(1/4 + P(r^4)), G = r^3*Q(r^4).") <|
  .unpack (names := ["G", "F1", "F"]) (auxIR b) <|
  -- [F, F1, G, r1, fh, dr, d, rs, r, j, l, g, a, …]
  .note (.rem "cos(pi/2*(g + l)) = 1 - m, sin(pi/2*(g + l)) = t + sl.") <|
  .let_ "t" (.mul64 (v# 11) (.f64 wTh)) <|
  .let_ "l1" (v# 11) <|
  .let_ "f" (.add64 (v# 13) (v# 0)) <|
  .unpack (names := ["m", "sl"]) (trigIR b) <|
  -- [sl, m, f, l1, t, F, F1, G, r1, fh, dr, d, rs, r, j, l, g, a, …]
  .note (.rem "By the quadrant: s*(h + F*(u + ul) + G*y), h = 1/2 with the sign s.") <|
  .let_ "sg" (.shl (.and (.iadd (v# 14) (.word 3#64)) (.word 2#64)) 62) <|
  .let_ "o" (.and (v# 15) (.word 1#64)) <|
  .let_ "ye" (.add64 (v# 6) (v# 2)) <|
  .let_ "yo" (.sub64 (v# 4) (.f64 wO.toNat)) <|
  .let_ "mn" (.neg64 (v# 5)) <|
  .let_ "one" (.f64 wO.toNat) <|
  -- [one, mn, yo, ye, o, sg, sl, m, f, l1, t, F, F1, G, r1, fh, …]
  .let_ "y" (.ite (.eq (v# 4) (.word 0#64)) (v# 3) (v# 2)) <|
  .let_ "ul" (.ite (.eq (v# 5) (.word 0#64)) (v# 2) (v# 7)) <|
  .let_ "u" (.ite (.eq (v# 6) (.word 0#64)) (v# 2) (v# 12)) <|
  -- [u, ul, y, one, mn, yo, ye, o, sg, sl, m, f, l1, t, F, F1, G, r1, fh, …]
  .let_ "G1" (v# 16) <| .let_ "F2" (v# 15) <| .let_ "f1" (v# 17) <| .let_ "fh1" (v# 21) <|
  .let_ "h" (.ofBits64 (.xor (.word wH) (v# 12))) <|
  -- [h, fh1, f1, F2, G1, u, ul, y, one, mn, yo, ye, o, sg, …]
  .let_ "v" (comIR b) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (v# 14))

/-- `farF`, on `[a, ax, …]`. -/
def farIR (b c : Bool) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .unpack (names := ["g", "l", "n"]) (.ite (.ult (v# 1) (.word w21)) (redFIR b) redIIR) <|
  -- [n, l, g, a, ax, …]
  .let_ "a2" (v# 3) <| .let_ "g1" (v# 3) <| .let_ "l2" (v# 3) <|
  .let_ "j" (if c then .iadd (v# 3) (.word 1#64) else v# 3) <| farJIR b

/-- `tinyF`, on `[ax, …]`. -/
def tinyIR (b : Bool) : Exp (.u64 :: Γ) .f64 :=
  .note (.rem "pi/6*a^3 by the mantissa, times 2^-540 and the rest of the power of two.") <|
  .let_ "m" (.ofBits64 (.or (.and (v# 0) (.word wM)) (.word wO))) <|
  .let_ "y" (if b then halfIR true tinySOps 4 else halfIR false tinySOpsN 6) <|
  .mul64 (.mul64 (v# 0) (.f64 wSc)) (.ofBits64 (.shl (.isub (.imul (.shr (v# 2) 52) (.word 3#64)) (.word 1506#64)) 52))

/-- `coldF`, on `[a, ax, …]`. -/
def coldIR (b c : Bool) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) <| .let_ "half" (.f64 wH.toNat) <|
  .let_ "big" (.ite (.ult (.word wIn) (v# 3)) (v# 1) (v# 0)) <|
  if c then .ite (.ult (v# 4) (.word wO)) (v# 3) (v# 0)
  else
    .let_ "x3" (.let_ "" (v# 4) (tinyIR b)) <| .let_ "zero" (.f64 0) <|
    .let_ "low" (.ite (.ult (v# 6) (.word wT0)) (v# 0) (v# 1)) <|
    .ite (.ult (v# 7) (.word wO)) (v# 0) (v# 3)

/-- The sum of a row, on `[a, …]`. -/
def rowIR (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "1/2 <= a < 5.875: a table of centers c, one for each multiple of 1/8 next to v = 2a or a^2 + 1.") <|
  .let_ "a1" (.add64 (v# 0) (v# 0)) <|
  .let_ "a2" (if b then .fma64 (v# 1) (v# 1) (.f64 wO.toNat) else .add64 (.mul64 (v# 1) (v# 1)) (.f64 wO.toNat)) <|
  .let_ "v" (.ite (.ult (.bits64 (v# 2)) (.word wO)) (v# 1) (v# 0)) <|
  .let_ "r" (.imul (.isub (.trunc (.bits64 (.add64 (v# 0) (.f64 wK)))) (.word 8#32)) (.word 13#32)) <|
  .let_ "z" (.sub64 (v# 4) (rwIR T (v# 0) 12)) <|
  .let_ "r1" (v# 1) <| .let_ "r2" (v# 2) <| .let_ "z1" (v# 2) <| .let_ "z2" (v# 3) <|
  .unpack (names := ["s", "l"]) (rowKerIR b T) <|
  .add64 (v# 1) (v# 0)

/-- `absF`, on `[a, ax, …]`. -/
def absIR (b c : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (.isub (v# 1) (.word (if c then wLC else wLS))) (.word (w53 - if c then wLC else wLS)))
    (.ite (.ult (v# 1) (.word wH)) (smIR b c) <| .ite (.ult (v# 1) (.word wX0)) (rowIR b T) (farIR b c)) (coldIR b c)

end

/-- The program. -/
def frFn (b c : Bool) (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "a" (.ofBits64 (v# 0)) <|
  -- [a, ax, ux, x]
  .let_ "y" (absIR b c T) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn64)))⟩

/-! ## The program is the model -/

section
variable {Γ : List Ty}

theorem out2_eval (ops : List SL.Op) (n i j : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (out2 ops n i j).evalP rwPool ρ = (out ops (SL.vals n ρ) i, out ops (SL.vals n ρ) j, ()) := by
  unfold out2; rw [SL.compile_eval]
  simp only [Exp.evalP, oIR_eval]

theorem out3_eval (ops : List SL.Op) (n i j k : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (out3 ops n i j k).evalP rwPool ρ = (out ops (SL.vals n ρ) i, out ops (SL.vals n ρ) j, out ops (SL.vals n ρ) k, ()) := by
  unfold out3; rw [SL.compile_eval]
  simp only [Exp.evalP, oIR_eval]

theorem sumIR_eval (ops : List SL.Op) (n i : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (sumIR ops n i).evalP rwPool ρ = out ops (SL.vals n ρ) i + out ops (SL.vals n ρ) 0 := by
  unfold sumIR; rw [SL.compile_eval]
  exact congrArg₂ (fun p q : Binary64 => p + q) (oIR_eval ops n i ρ) (oIR_eval ops n 0 ρ)

theorem halfIR_eval (b : Bool) (ops : List SL.Op) (i : ℕ) (a : Binary64) (ρ : Env Γ) :
    (halfIR b ops i).evalP rwPool (.cons a ρ) = halfF b (out ops [a] i) (out ops [a] 0) := by
  unfold halfIR
  refine (SL.compile_eval (Γ := Γ) rwPool ops 1 _ (Env.cons (t := .f64) a ρ)).trans ?_
  have h1 := oIR_eval ops 1 i (Γ := Γ) (Env.cons (t := .f64) a ρ)
  have h2 := oIR_eval ops 1 0 (Γ := Γ) (Env.cons (t := .f64) a ρ)
  cases b
  · exact congrArg₂ (fun p q : Binary64 => p * d64 wH.toNat + q) h1 h2
  · exact congrArg₂ (fun p q : Binary64 => ExecFloat.Binary.fma p (d64 wH.toNat) q) h1 h2

theorem out1_eval (ops : List SL.Op) (a : Binary64) (ρ : Env Γ) : (out1 ops).evalP rwPool (.cons a ρ) = out ops [a] 0 :=
  (SL.compile_eval (Γ := Γ) rwPool ops 1 _ (Env.cons (t := .f64) a ρ)).trans (oIR_eval ops 1 0 _)

theorem smIR_eval (b c : Bool) (a : Binary64) (ρ : Env Γ) : (smIR b c).evalP rwPool (.cons a ρ) = smF b c a := by
  cases b <;> cases c <;>
  simp only [smIR, smF, Exp.evalP, Env.get, halfIR_eval, out1_eval, Bool.false_eq_true, ite_false, ite_true]

theorem sqIR_eval (b : Bool) (a : Binary64) (ρ : Env Γ) : (sqIR b).evalP rwPool (.cons a ρ) = ((sqF b a).1, (sqF b a).2, ()) := by
  cases b
  · exact out2_eval sqOpsN 1 1 0 (Γ := Γ) (.cons a ρ)
  · exact out2_eval sqOps 1 1 0 (Γ := Γ) (.cons a ρ)

theorem trigIR_eval (b : Bool) (f l : Binary64) (ρ : Env Γ) :
    (trigIR b).evalP rwPool (.cons f (.cons l ρ)) = ((trigF b f l).1, (trigF b f l).2, ()) := by
  cases b
  · exact out2_eval farTOpsN 2 0 2 (Γ := Γ) (.cons f (.cons l ρ))
  · exact out2_eval farTOps 2 0 1 (Γ := Γ) (.cons f (.cons l ρ))

theorem auxIR_eval (b : Bool) (r fh dr : Binary64) (ρ : Env Γ) :
    (auxIR b).evalP rwPool (.cons r (.cons fh (.cons dr ρ))) = ((auxF b r fh dr).1, (auxF b r fh dr).2.1, (auxF b r fh dr).2.2, ()) := by
  cases b
  · exact out3_eval farAOpsN 3 0 3 2 (Γ := Γ) (.cons r (.cons fh (.cons dr ρ)))
  · exact out3_eval farAOps 3 0 3 2 (Γ := Γ) (.cons r (.cons fh (.cons dr ρ)))

theorem comIR_eval (b : Bool) (h fh f1 F G u ul y : Binary64) (ρ : Env Γ) :
    (comIR b).evalP rwPool (.cons h (.cons fh (.cons f1 (.cons F (.cons G (.cons u (.cons ul (.cons y ρ)))))))) = comF b h fh f1 F G u ul y := by
  cases b
  · exact sumIR_eval farSOpsN 8 7 (Γ := Γ) _
  · exact sumIR_eval farSOps 8 4 (Γ := Γ) _

theorem redFIR_eval (b : Bool) (a : Binary64) (ρ : Env Γ) :
    (redFIR b).evalP rwPool (.cons a ρ) = ((redF b a).1, (redF b a).2.1, (redF b a).2.2, ()) := by
  simp only [redFIR, redF, Exp.evalP, Env.get, sqIR_eval, Env.pushT, List.reverseAux]

theorem redIIR_eval (a : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (redIIR).evalP rwPool (.cons a (.cons ax ρ)) = ((redI ax).1, (redI ax).2.1, (redI ax).2.2, ()) := by
  simp only [redIIR, redI, sqW, cvt64F, Exp.evalP, Env.get]

theorem farJIR_eval (b : Bool) (a g l : Binary64) (j : BitVec 64) (ρ : Env Γ) :
    (farJIR b).evalP rwPool (.cons j (.cons l (.cons g (.cons a ρ)))) = farJ b a g l j := by
  cases b <;>
  simp only [farJIR, farJ, resIR, resF, hi26IR, hi26, Exp.evalP, Env.get, trigIR_eval, auxIR_eval, comIR_eval, Env.pushT, List.reverseAux,
    decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true]

theorem farIR_eval (b c : Bool) (a : Binary64) (ρ : Env Γ) :
    (farIR b c).evalP rwPool (.cons a (.cons (bits64 a) ρ)) = farF b c a := by
  unfold farIR
  rw [unpack_eval, ite_eval (P := (bits64 a).toNat < w21.toNat) rfl (redFIR_eval b a _) (redIIR_eval a _ _)]
  unfold farF
  cases c <;> split_ifs <;> exact farJIR_eval b a _ _ _ _

theorem tinyIR_eval (b : Bool) (ax : BitVec 64) (ρ : Env Γ) : (tinyIR b).evalP rwPool (.cons ax ρ) = tinyF b ax := by
  cases b <;>
  simp only [tinyIR, tinyF, Exp.evalP, Env.get, halfIR_eval, Bool.false_eq_true, ite_false, ite_true]

theorem coldIR_eval (b c : Bool) (a : Binary64) (ρ : Env Γ) :
    (coldIR b c).evalP rwPool (.cons a (.cons (bits64 a) ρ)) = coldF b c (bits64 a) := by
  have e : (ExecFloat.Binary.ofNatBits (bits64 a).toNat : Binary64) = a := by rw [sp64_bits, ExecFloat.Binary.ofNatBits_toNatBits]
  cases c
  · simp only [coldIR, coldF, bigF, Exp.evalP, Env.get, tinyIR_eval, decide_eq_true_eq, Bool.false_eq_true, ite_false]; rfl
  · simp only [coldIR, coldF, bigF, Exp.evalP, Env.get, decide_eq_true_eq, ite_true, e]; rfl

theorem rowIR_eval (b : Bool) (T : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (rowIR b T).evalP rwPool (.cons a ρ) = (rowF b T a).1 + (rowF b T a).2 := by
  cases b <;>
  simp only [rowIR, rowF, rowR, vF, rwIR, rwAt, Exp.evalP, Env.get, rowKerIR_eval, Env.pushT, List.reverseAux, decide_eq_true_eq,
    Bool.false_eq_true, ite_false, ite_true]

theorem absIR_eval (b c : Bool) (T : List (BitVec 64)) (ax : BitVec 64) (ρ : Env Γ) :
    (absIR b c T).evalP rwPool (.cons (ExecFloat.Binary.ofNatBits ax.toNat : Binary64) (.cons ax ρ)) = absF b c T ax := by
  have e : bits64 (ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = ax := by
    apply BitVec.eq_of_toNat_eq
    rw [sp64_bits, toNatBits_ofNatBits_lt _ ax.isLt]
  unfold absF
  generalize (ExecFloat.Binary.ofNatBits ax.toNat : Binary64) = a at e ⊢
  subst e
  have h1 := smIR_eval b c a (Env.cons (t := .u64) (bits64 a) ρ)
  have h2 := rowIR_eval b T a (Env.cons (t := .u64) (bits64 a) ρ)
  have k3 := ite_eval (P := (bits64 a).toNat < wX0.toNat) (c := .ult (v# 1) (.word wX0)) rfl h2 (farIR_eval b c a ρ)
  have k2 := ite_eval (P := (bits64 a).toNat < wH.toNat) (c := .ult (v# 1) (.word wH)) rfl h1 k3
  exact ite_eval (P := (bits64 a - if c then wLC else wLS).toNat < (w53 - if c then wLC else wLS).toNat) rfl k2 (coldIR_eval b c a ρ)

end

/-- **The program is the model.** -/
theorem frFn_run (b c : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) : (frFn b c T name).run x = frF b c T x := by
  simp only [frFn, Fn1D.run, Exp.eval, Exp.evalP, Env.get, absIR_eval, frF, a64Sgn]

end Mathri.Special.Fresnel.F64
