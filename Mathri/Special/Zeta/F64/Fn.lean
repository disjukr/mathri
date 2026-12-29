/-
The binary64 Hurwitz zeta function (docs/zeta.md). For `1 < s < 2048` and a normal `q > 0`, with `x` and `N` as below,

    ζ(s, q) = Σ_{n<N} (q+n)^-s + x^-s·(x/(s-1) + 1/2 + a(B2/2! + g1(B4/4! + g2(…)))),   x = q + N,

Euler–Maclaurin's formula to `B26`, `v = 1/x`, `a = sv`, `gk = (a + (2k-1)v)(a + 2kv)`:

* `farF`: `N = 0` for `q ≥ 14` and `s ≤ 3q/8`, with the one power `q^(1-s)`;
* `nearF`: else `N = 7`, for `q^-s` below `2^890`.

Every power is a pair `T + W` with the kernel of `mathri_pow_p0`, scaled by `2^256` for `q > 1`, and the sum of the
`T` keeps its rounding errors. Beyond (`coldF`), `ζ(s, q)` is `q^-s` as far as binary64 can tell, or no number:
the slow path of `mathri_pow_p0` and the special values.
-/
module

public import Mathri.Special.Zeta.F64.Term
public import Mathri.Special.Zeta.F64.Corr
public import Mathri.Special.Zeta.F64.Split
public import Mathri.Special.Zeta.F64.Run
public import Mathri.Pow.F64.Fn
public import Mathri.Pow.F64.P0.Inst
public import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `(q+n)^-s` added to the sum, for `X` next to `q + n` and `c = ((q+n) - X)/ln 2`. -/
def termF (b : Bool) (up : BitVec 64) (thr y c X S L : Binary64) : Binary64 × Binary64 :=
  addF S L (pkF b up thr y (c / X) X)

/-- The word of `2^K`: `256 K`. -/
def upF (q : Binary64) : BitVec 64 := if d64 wOne < q then 0x10000#64 else 0#64
/-- Below `2^thr` a term is dropped. -/
def thrF (q : Binary64) : Binary64 := if d64 wOne < q then d64 wLo else d64 wLo1
/-- `2^-K`. -/
def backF (q : Binary64) : Binary64 := if d64 wOne < q then d64 wBack else d64 wOne

/-- The last step: the rest of the sum from `x = X + ql` on, `X` next to `q + 7`, on the sum `(S, L)`. -/
def tailF (b : Bool) (s ql X S L : Binary64) (P : Binary64 × Binary64 × Binary64) : Binary64 :=
  let v := d64 wOne / X
  let s1 := s - d64 wOne
  let iv := d64 wOne / s1
  let j := X * iv
  let jl := (ql - pdTP (!b) j s1 X) * iv
  let h := t2s j (d64 wHalf)
  let hl := h.2 + (jl + corrF b (s * v) v)
  let p := P.1 * h.1
  let pl := ma b P.1 hl (pdTP (!b) P.1 h.1 p) + P.2.1 * (h.1 + hl)
  let R := t2s S p
  R.1 + (R.2 + (L + pl))

/-- `nearF` after the first power `P0`. -/
def sumF (b : Bool) (s q : Binary64) (P0 : Binary64 × Binary64 × Binary64) : Binary64 :=
  let y := -s
  let qh := qhF q
  let ql := q - qh
  let cl := ql * d64 wC
  let c1 := if q < d64 wT8 then d64 0 else cl
  let r1 := termF b (upF q) (thrF q) y c1 (qh + d64 (wN 1)) P0.1 P0.2.1
  let r2 := termF b (upF q) (thrF q) y cl (qh + d64 (wN 2)) r1.1 r1.2
  let r3 := termF b (upF q) (thrF q) y cl (qh + d64 (wN 3)) r2.1 r2.2
  let r4 := termF b (upF q) (thrF q) y cl (qh + d64 (wN 4)) r3.1 r3.2
  let r5 := termF b (upF q) (thrF q) y cl (qh + d64 (wN 5)) r4.1 r4.2
  let r6 := termF b (upF q) (thrF q) y cl (qh + d64 (wN 6)) r5.1 r5.2
  let X := qh + d64 (wN 7)
  tailF b s ql X r6.1 r6.2 (pkF b (upF q) (thrF q) y (cl * (d64 wOne / X)) X)

/-- `min(q, 2^75)`. -/
def capF (q : Binary64) : Binary64 := if q < d64 wQ then q else d64 wQ

/-- Without direct terms, for `q ≥ 14` and `s ≤ 3q/8`. -/
def farF (b : Bool) (s q : Binary64) : Binary64 :=
  let Q := capF q
  let v := d64 wOne / Q
  let s1 := s - d64 wOne
  let iv := d64 wOne / s1
  let P := pkF b 0x10000#64 (d64 wLo) (-s1) (d64 0) q
  let hv := d64 wHalf * v
  let h := iv + hv
  let l := (hv - (h - iv)) + (v * ma b (d64 wNHalf) (pdTP (!b) v Q (d64 wOne)) (corrF b (s * v) v) -
    pdTP (!b) iv s1 (d64 wOne) * iv)
  let p := P.1 * h
  (p + (ma b P.1 l (pdTP (!b) P.1 h p) + P.2.1 * (h + l))) * d64 wBack

/-- `q^-s` by the slow path of `mathri_pow_p0`. -/
def powF (b : Bool) (uq : BitVec 64) (s : Binary64) : Binary64 :=
  ofW64 (Mathri.Pow.pdMagW (!b) Log2.F64.Data.W Exp2.F64.Data.W uq (-s))

/-- The rest, from the words of `s` and `q`. -/
def coldF (b : Bool) (us uq : BitVec 64) (s : Binary64) : Binary64 :=
  if (us - 0x3ff0000000000000#64).toNat < (0x4000000000000001#64).toNat then
    if us = 0x3ff0000000000000#64 then
      if (0x7ff0000000000000#64).toNat < (uq &&& 0x7fffffffffffffff#64).toNat then ofW64 0x7ff8000000000000#64
      else ofW64 0x7ff0000000000000#64
    else if (uq - 1#64).toNat < (0x7ff0000000000000#64).toNat then
      if uq = 0x7ff0000000000000#64 then ofW64 0#64
      else if us = 0x7ff0000000000000#64 then
        if uq = 0x3ff0000000000000#64 then ofW64 0x3ff0000000000000#64
        else if uq.toNat < (0x3ff0000000000000#64).toNat then ofW64 0x7ff0000000000000#64
        else ofW64 0#64
      else powF b uq s
    else if uq &&& 0x7fffffffffffffff#64 = 0#64 then ofW64 0x7ff0000000000000#64
    else if (uq &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat then
      if Mathri.Pow.yNotIntD (uq &&& 0x7fffffffffffffff#64) then ofW64 0x7ff8000000000000#64 else ofW64 0x7ff0000000000000#64
    else ofW64 0x7ff8000000000000#64
  else ofW64 0x7ff8000000000000#64

/-- With direct terms, unless the first is `2^890` or more. -/
def nearF (b : Bool) (s q : Binary64) : Binary64 :=
  let P0 := pkF b (upF q) (thrF q) (-s) (d64 0) q
  if d64 wCold < P0.2.2 then coldF b (word64 s) (word64 q) s
  else sumF b s q P0 * backF q

/-- The model. -/
def zetaF (b : Bool) (s q : Binary64) : Binary64 :=
  if (if (word64 s - 0x3ff0000000000001#64).toNat < (0xafffffffffffff#64).toNat then
      decide ((word64 q - 0x10000000000000#64).toNat < (0x7fe0000000000000#64).toNat) else false) then
    if (if q < d64 w14 then true else decide (q * d64 w38 < s)) then nearF b s q else farF b s q
  else coldF b (word64 s) (word64 q) s

/-! ## The program -/

/-- `pkF` as a call. -/
def callPk (b : Bool) {Γ : List Ty} (up : Exp Γ .u64) (thr y dl X : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .call (ps := [.u64, .f64, .f64, .f64, .f64]) (params := ["up", "thr", "y", "dl", "X"])
    (if b then "zeta_pow" else "zeta_pow_nofma") .hot (pkIR b) (.tcons up (.tcons thr (.tcons y (.tcons dl (.tcons X .tnil)))))

/-- `corrF` as a call. -/
def callCorr (b : Bool) {Γ : List Ty} (a v : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["a", "v"]) (if b then "zeta_corr" else "zeta_corr_nofma") .hot (corrIR b)
    (.tcons a (.tcons v .tnil))

/-- `termF`, a function of `(up, thr, y, c, X, S, L)`: on `[L, S, X, c, y, thr, up]`. -/
def termIR (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64] (.tup [.f64, .f64]) :=
  .note (.rem "The term X^y 2^(c/X) of the sum S + L; S keeps the leading parts, and L their rounding errors.") <|
  .unpack (names := ["T", "W", "th"]) (callPk b (v# 6) (v# 5) (v# 4) (.div64 (v# 3) (v# 2)) (v# 2)) <|
  .let_ "S1" (.add64 (v# 4) (v# 2)) <|
  .tcons (v# 0) (.tcons (.add64 (v# 4) (.add64 (.sub64 (v# 3) (.sub64 (v# 0) (v# 5))) (v# 2))) .tnil)

/-- `termF` as a call. -/
def callTerm (b : Bool) {Γ : List Ty} (up : Exp Γ .u64) (thr y c X S L : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["up", "thr", "y", "c", "X", "S", "L"])
    (if b then "zeta_term" else "zeta_term_nofma") .hot (termIR b)
    (.tcons up (.tcons thr (.tcons y (.tcons c (.tcons X (.tcons S (.tcons L .tnil)))))))

/-- `tailF`, on `[th, W, T, X, L, S, ql, s]`. -/
def tailIR (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "The rest from x = X + ql on, x^-s(x/(s-1) + 1/2 + a(B2/2! + ...)), v = 1/x, a = s v; the bracket") <|
  .note (.rem "is h + hl.") <|
  .let_ "v" (.div64 (.f64 wOne) (v# 3)) <|
  .let_ "s1" (.sub64 (v# 8) (.f64 wOne)) <|
  .let_ "iv" (.div64 (.f64 wOne) (v# 0)) <|
  -- [iv, s1, v, th, W, T, X, L, S, ql, s]
  .let_ "j" (.mul64 (v# 6) (v# 0)) <|
  .let_ "jl" (.mul64 (.sub64 (v# 10) (pdTPIR (!b) (v# 0) (v# 2) (v# 7))) (v# 1)) <|
  .let_ "h" (.add64 (v# 1) (.f64 wHalf)) <|
  .let_ "hb" (.sub64 (v# 0) (v# 2)) <|
  -- [hb, h, jl, j, iv, s1, v, th, W, T, X, L, S, ql, s]
  .let_ "hl" (.add64 (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (.f64 wHalf) (v# 0)))
    (.add64 (v# 2) (callCorr b (.mul64 (v# 14) (v# 6)) (v# 6)))) <|
  .note (.rem "(T + W)(h + hl) = p + pl, added to S + L") <|
  -- [hl, hb, h, jl, j, iv, s1, v, th, W, T, X, L, S, ql, s]
  .let_ "p" (.mul64 (v# 10) (v# 2)) <|
  .let_ "pl" (.add64 (maIR b (v# 11) (v# 1) (pdTPIR (!b) (v# 11) (v# 3) (v# 0)))
    (.mul64 (v# 10) (.add64 (v# 3) (v# 1)))) <|
  -- [pl, p, hl, hb, h, jl, j, iv, s1, v, th, W, T, X, L, S, ql, s]
  .let_ "R" (.add64 (v# 15) (v# 1)) <|
  .let_ "Rb" (.sub64 (v# 0) (v# 16)) <|
  -- [Rb, R, pl, p, …, L, S, ql, s]
  .add64 (v# 1) (.add64 (.add64 (.sub64 (v# 17) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 3) (v# 0)))
    (.add64 (v# 16) (v# 2)))

/-- `tailF` as a call. -/
def callTail (b : Bool) {Γ : List Ty} (s ql S L X T W th : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["s", "ql", "S", "L", "X", "T", "W", "th"])
    (if b then "zeta_tail" else "zeta_tail_nofma") .hot (tailIR b)
    (.tcons s (.tcons ql (.tcons S (.tcons L (.tcons X (.tcons T (.tcons W (.tcons th .tnil))))))))

/-- `coldF`, on `[uq, us, q, s]`. -/
def coldIR (b : Bool) : Exp [.u64, .u64, .f64, .f64] .f64 :=
  .note (.rem "s = 1, the pole, gives +inf, and s < 1 NaN. An integer q <= 0 gives +inf, any other q < 0 NaN.") <|
  .note (.rem "At s = +inf the limit, and 0 at q = +inf. Else zeta(s, q) is q^-s to far below an ulp.") <|
  .ite (.ult (.isub (v# 1) (.word 0x3ff0000000000000#64)) (.word 0x4000000000000001#64))
    (.ite (.eq (v# 1) (.word 0x3ff0000000000000#64))
      (.ite (.ult (.word 0x7ff0000000000000#64) (.and (v# 0) (.word 0x7fffffffffffffff#64)))
        (.ofBits64 (.word 0x7ff8000000000000#64))
        (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))))
      (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7ff0000000000000#64))
        (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0#64))
          (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
            (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
              (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
                (.ofBits64 (.word 0#64))))
            (.ofBits64 (Mathri.Pow.F64.P0.Inst.mag (!b) (v# 0) (.neg64 (v# 3))))))
        (.ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64))
          (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
            (.ite (Mathri.Pow.yNotIntDIR (.and (v# 0) (.word 0x7fffffffffffffff#64)))
              (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))
              (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))))
            (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))
    (.flag .invalid (v# 3) (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- `coldF` as a call. -/
def callCold (b : Bool) {Γ : List Ty} (s q : Exp Γ .f64) (us uq : Exp Γ .u64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .u64, .u64]) (params := ["s", "q", "us", "uq"])
    (if b then "zeta_cold" else "zeta_cold_nofma") .cold (coldIR b) (.tcons s (.tcons q (.tcons us (.tcons uq .tnil))))

/-- `nearF`, on `[q, s]`. -/
def nearIR (b : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Seven terms, and the rest of the sum from q + 7 on. For q > 1 everything is 2^256 times larger:") <|
  .note (.rem "up = 256 log2 of the scale.") <|
  .let_ "g" (.lt64 (.f64 wOne) (v# 0)) <|
  .let_ "up" (.ite (v# 0) (.word 0x10000#64) (.word 0#64)) <|
  .let_ "thr" (.ite (v# 1) (.f64 wLo) (.f64 wLo1)) <|
  .let_ "back" (.ite (v# 2) (.f64 wBack) (.f64 wOne)) <|
  .let_ "y" (.neg64 (v# 5)) <|
  -- [y, back, thr, up, g, q, s]
  .unpack (names := ["S", "L", "th"]) (callPk b (v# 3) (v# 2) (v# 0) (.f64 0) (v# 5)) <|
  -- [th, L, S, y, back, thr, up, g, q, s]
  .ite (.expect (.lt64 (.f64 wCold) (v# 0)) false) (callCold b (v# 9) (v# 8) (.bits64 (v# 9)) (.bits64 (v# 8))) <|
  .note (.rem "") <|
  .note (.rem "q = qh + ql, qh + n exact for n <= 7; c = ql/ln 2 is for the logarithms of q + n.") <|
  .let_ "A" (.add64 (v# 8) (.f64 (wN 7))) <|
  .let_ "qh" (.sub64 (.add64 (v# 9) (v# 0)) (v# 0)) <|
  .let_ "ql" (.sub64 (v# 10) (v# 0)) <|
  .let_ "c" (.mul64 (v# 0) (.f64 wC)) <|
  .let_ "z" (.f64 0) <|
  .let_ "c1" (.ite (.lt64 (v# 13) (.f64 wT8)) (v# 0) (v# 1)) <|
  -- [c1, z, c, ql, qh, A, th, L, S, y, back, thr, up, g, q, s]
  .unpack (names := ["S", "L"]) (callTerm b (v# 12) (v# 11) (v# 9) (v# 0) (.add64 (v# 4) (.f64 (wN 1))) (v# 8) (v# 7)) <|
  .unpack (names := ["S", "L"]) (callTerm b (v# 14) (v# 13) (v# 11) (v# 4) (.add64 (v# 6) (.f64 (wN 2))) (v# 1) (v# 0)) <|
  .unpack (names := ["S", "L"]) (callTerm b (v# 16) (v# 15) (v# 13) (v# 6) (.add64 (v# 8) (.f64 (wN 3))) (v# 1) (v# 0)) <|
  .unpack (names := ["S", "L"]) (callTerm b (v# 18) (v# 17) (v# 15) (v# 8) (.add64 (v# 10) (.f64 (wN 4))) (v# 1) (v# 0)) <|
  .unpack (names := ["S", "L"]) (callTerm b (v# 20) (v# 19) (v# 17) (v# 10) (.add64 (v# 12) (.f64 (wN 5))) (v# 1) (v# 0)) <|
  .unpack (names := ["S", "L"]) (callTerm b (v# 22) (v# 21) (v# 19) (v# 12) (.add64 (v# 14) (.f64 (wN 6))) (v# 1) (v# 0)) <|
  -- [L, S, 5 × (L, S), c1, z, c, ql, qh, A, th, L, S, y, back, thr, up, g, q, s]
  .let_ "X" (.add64 (v# 16) (.f64 (wN 7))) <|
  .unpack (names := ["T", "W", "tt"]) (callPk b (v# 25) (v# 24) (v# 22) (.mul64 (v# 15) (.div64 (.f64 wOne) (v# 0))) (v# 0)) <|
  -- [tt, W, T, X, L, S, …]
  .mul64 (callTail b (v# 31) (v# 19) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) (v# 26)

/-- `farF`, on `[q, s]`. -/
def farIR (b : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "q^(1-s)(1/(s-1) + 1/(2q) + (1/q)a(B2/2! + ...)), a = s/q <= 3/8, with q cut to 2^75 but in the") <|
  .note (.rem "power, which is 2^256 times larger.") <|
  .let_ "Q" (.ite (.lt64 (v# 0) (.f64 wQ)) (v# 0) (.f64 wQ)) <|
  .let_ "v" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "s1" (.sub64 (v# 3) (.f64 wOne)) <|
  .let_ "iv" (.div64 (.f64 wOne) (v# 0)) <|
  -- [iv, s1, v, Q, q, s]
  .unpack (names := ["T", "W", "th"]) (callPk b (.word 0x10000#64) (.f64 wLo) (.neg64 (v# 1)) (.f64 0) (v# 4)) <|
  -- [th, W, T, iv, s1, v, Q, q, s]
  .let_ "hv" (.mul64 (.f64 wHalf) (v# 5)) <|
  .let_ "h" (.add64 (v# 4) (v# 0)) <|
  -- [h, hv, th, W, T, iv, s1, v, Q, q, s]
  .let_ "l" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 5)))
    (.sub64 (.mul64 (v# 7) (maIR b (.f64 wNHalf) (pdTPIR (!b) (v# 7) (v# 8) (.f64 wOne))
        (callCorr b (.mul64 (v# 10) (v# 7)) (v# 7))))
      (.mul64 (pdTPIR (!b) (v# 5) (v# 6) (.f64 wOne)) (v# 5)))) <|
  -- [l, h, hv, th, W, T, …]
  .let_ "p" (.mul64 (v# 5) (v# 1)) <|
  .mul64 (.add64 (v# 0) (.add64 (maIR b (v# 6) (v# 1) (pdTPIR (!b) (v# 6) (v# 2) (v# 0)))
    (.mul64 (v# 5) (.add64 (v# 2) (v# 1))))) (.f64 wBack)

/-- The program: `s` is the first argument. -/
def fn (b : Bool) (name : String) : Fn2D :=
  ⟨name, .let_ "us" (.bits64 (v# 1)) <| .let_ "uq" (.bits64 (v# 1)) <|
    .ite (.expect (.ite (.ult (.isub (v# 1) (.word 0x3ff0000000000001#64)) (.word 0xafffffffffffff#64))
        (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) (.bconst false)) true)
      (.ite (.ite (.lt64 (v# 2) (.f64 w14)) (.bconst true) (.lt64 (.mul64 (v# 2) (.f64 w38)) (v# 3)))
        (.call (ps := [.f64, .f64]) (params := ["s", "q"]) (if b then "zeta_near" else "zeta_near_nofma") .dontCare (nearIR b)
          (.tcons (v# 3) (.tcons (v# 2) .tnil)))
        (.call (ps := [.f64, .f64]) (params := ["s", "q"]) (if b then "zeta_far" else "zeta_far_nofma") .hot (farIR b)
          (.tcons (v# 3) (.tcons (v# 2) .tnil))))
      (callCold b (v# 3) (v# 2) (v# 1) (v# 0))⟩

/-! ## The program is the model -/

local notation "PL" => (fun w : Nat => (ExecFloat.Binary.ofNatBits w : Binary32))

private theorem ma_eval (b : Bool) {Γ : List Ty} (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (maIR b x y z).evalP PL ρ = ma b (x.evalP PL ρ) (y.evalP PL ρ) (z.evalP PL ρ) := by cases b <;> rfl

theorem callPk_eval (b : Bool) {Γ : List Ty} (up : Exp Γ .u64) (thr y dl X : Exp Γ .f64) (ρ : Env Γ) :
    (callPk b up thr y dl X).evalP PL ρ =
      t3 (pkF b (up.evalP PL ρ) (thr.evalP PL ρ) (y.evalP PL ρ) (dl.evalP PL ρ) (X.evalP PL ρ)) := pkIR_eval b _ _ _ _ _

theorem callCorr_eval (b : Bool) {Γ : List Ty} (a v : Exp Γ .f64) (ρ : Env Γ) :
    (callCorr b a v).evalP PL ρ = corrF b (a.evalP PL ρ) (v.evalP PL ρ) := corrIR_eval b _ _

theorem termIR_eval (b : Bool) (up : BitVec 64) (thr y c X S L : Binary64) :
    (termIR b).evalP PL (.cons L (.cons S (.cons X (.cons c (.cons y (.cons thr (.cons up .nil))))))) =
      ((termF b up thr y c X S L).1, (termF b up thr y c X S L).2, ()) := by
  simp only [termIR, Exp.evalP, Env.get, callPk_eval, Env.pushT]
  rfl

theorem callTerm_eval (b : Bool) {Γ : List Ty} (up : Exp Γ .u64) (thr y c X S L : Exp Γ .f64) (ρ : Env Γ) :
    (callTerm b up thr y c X S L).evalP PL ρ =
      ((termF b (up.evalP PL ρ) (thr.evalP PL ρ) (y.evalP PL ρ) (c.evalP PL ρ) (X.evalP PL ρ) (S.evalP PL ρ) (L.evalP PL ρ)).1,
        (termF b (up.evalP PL ρ) (thr.evalP PL ρ) (y.evalP PL ρ) (c.evalP PL ρ) (X.evalP PL ρ) (S.evalP PL ρ) (L.evalP PL ρ)).2,
        ()) := termIR_eval b _ _ _ _ _ _ _

theorem tailIR_eval (b : Bool) (s ql S L X T W th : Binary64) :
    (tailIR b).evalP PL (.cons th (.cons W (.cons T (.cons X (.cons L (.cons S (.cons ql (.cons s .nil)))))))) =
      tailF b s ql X S L (T, W, th) := by
  simp only [tailIR, Exp.evalP, Env.get, ma_eval, pdTPIR_eval, callCorr_eval]
  rfl

theorem callTail_eval (b : Bool) {Γ : List Ty} (s ql S L X T W th : Exp Γ .f64) (ρ : Env Γ) :
    (callTail b s ql S L X T W th).evalP PL ρ = tailF b (s.evalP PL ρ) (ql.evalP PL ρ) (X.evalP PL ρ) (S.evalP PL ρ)
      (L.evalP PL ρ) (T.evalP PL ρ, W.evalP PL ρ, th.evalP PL ρ) := tailIR_eval b _ _ _ _ _ _ _ _

private theorem notInt_eval {Γ : List Ty} (ay : Exp Γ .u64) (ρ : Env Γ) :
    (Mathri.Pow.yNotIntDIR ay).evalP PL ρ = Mathri.Pow.yNotIntD (ay.evalP PL ρ) := by
  simp only [Mathri.Pow.yNotIntDIR, Mathri.Pow.yNotIntD, Mathri.Pow.yShiftD, Exp.evalP, Env.get]
  rfl

private theorem mag_eval (b : Bool) {Γ : List Ty} (ax : Exp Γ .u64) (y : Exp Γ .f64) (ρ : Env Γ) :
    (Mathri.Pow.F64.P0.Inst.mag (!b) ax y).evalP PL ρ =
      Mathri.Pow.pdMagW (!b) Log2.F64.Data.W Exp2.F64.Data.W (ax.evalP PL ρ) (y.evalP PL ρ) :=
  Mathri.Pow.F64.P0.Inst.mag_ok (!b) ax y ρ

theorem coldIR_eval (b : Bool) (uq us : BitVec 64) (q s : Binary64) :
    (coldIR b).evalP PL (.cons uq (.cons us (.cons q (.cons s .nil)))) = coldF b us uq s := by
  simp only [coldIR, notInt_eval, mag_eval, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem callCold_eval (b : Bool) {Γ : List Ty} (s q : Exp Γ .f64) (us uq : Exp Γ .u64) (ρ : Env Γ) :
    (callCold b s q us uq).evalP PL ρ = coldF b (us.evalP PL ρ) (uq.evalP PL ρ) (s.evalP PL ρ) := coldIR_eval b _ _ _ _

theorem nearIR_eval (b : Bool) (q s : Binary64) :
    (nearIR b).evalP PL (.cons q (.cons s .nil)) = nearF b s q := by
  unfold nearIR nearF sumF
  simp only [Exp.evalP, Env.get, callPk_eval, callTerm_eval, callTail_eval, callCold_eval, Env.pushT, List.reverseAux,
    decide_eq_true_eq]
  rfl

theorem farIR_eval (b : Bool) (q s : Binary64) : (farIR b).evalP PL (.cons q (.cons s .nil)) = farF b s q := by
  unfold farIR farF
  simp only [Exp.evalP, Env.get, callPk_eval, callCorr_eval, ma_eval, pdTPIR_eval, Env.pushT, List.reverseAux,
    decide_eq_true_eq]
  rfl

/-- **The program is the model.** -/
theorem fn_run (b : Bool) (name : String) (s q : Binary64) : (fn b name).run s q = zetaF b s q := by
  have h1 := nearIR_eval b q s
  have h2 := farIR_eval b q s
  have h3 := coldIR_eval b (word64 q) (word64 s) q s
  change (fn b name).body.evalP PL (.cons q (.cons s .nil)) = _
  unfold fn zetaF callCold
  dsimp only
  rw [← h1, ← h2, ← h3]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Zeta.F64
