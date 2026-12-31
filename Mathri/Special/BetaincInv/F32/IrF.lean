/-
The program of the fraction, the uniform form and the comparison of the slow path (`AtF.lean`, `UFn.lean`, `Res.lean`).
-/
module

public import Mathri.Special.BetaincInv.F32.IrS
public import Mathri.Special.BetaincInv.F32.Res

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32


/-- `frU` and the slope. -/
def farB (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a >= 2: log(v/I) and the slope, I = x^a y^b/B(a, b) p/q by the continued fraction, x^a y^b/B(a, b) = sqrt(A B/R) G(a) G(b)/G(r) e^e as in") <|
  .note (.rem "betainc_regf. A step beyond +124 is +inf: there p/q may have overflowed.") <|
  .let_ "ca" (ge8I (v# 6)) <|
  .let_ "cb" (ge8I (v# 6)) <|
  .let_ "c" (crI (v# 8) (v# 7) (v# 3)) <|
  .let_ "ia" (.div64 (.f64 (wN 1)) (v# 9)) <|
  .let_ "ib" (.div64 (.f64 (wN 1)) (v# 9)) <|
  .let_ "q" (.mul64 (v# 7) (v# 1)) <|
  .let_ "q2" (.mul64 (.neg64 (v# 8)) (v# 1)) <|
  .let_ "g" (gflI (v# 1) (v# 6)) <|
  .let_ "f1" (.add64 (.f64 (wN 1)) (v# 2)) <|
  .let_ "f2" (.add64 (.f64 (wN 1)) (v# 2)) <|
  .let_ "c1" (.sub64 (v# 4) (.sub64 (v# 1) (.f64 (wN 1)))) <|
  .let_ "c2" (.sub64 (v# 4) (.sub64 (v# 1) (.f64 (wN 1)))) <|
  .let_ "r1" (.ite (v# 9) (v# 13) (.f64 (wN 1))) <|
  .let_ "p1" (.mul64 (.mul64 (v# 17) (v# 0)) (.ite (v# 12) (v# 9) (.f64 (wN 1)))) <|
  .let_ "p2" (.mul64 (v# 17) (v# 1)) <|
  .let_ "l1" (call2n n.b.lg ["h", "l"] (lgBody n.b) (.ite (v# 7) (v# 6) (v# 1)) (.ite (v# 7) (v# 4) (.f64 (wN 0)))) <|
  .let_ "l2" (call2n n.b.lg ["h", "l"] (lgBody n.b) (.ite (v# 14) (v# 6) (v# 1)) (.ite (v# 14) (v# 4) (.f64 (wN 0)))) <|
  .let_ "na" (.neg64 (v# 23)) <|
  .let_ "nb" (.neg64 (v# 23)) <|
  .let_ "e0" (.add64 (.ite (v# 18) (.f64 (wN 0)) (v# 1)) (.ite (v# 17) (.f64 (wN 0)) (v# 0))) <|
  .let_ "e" (.add64 (.add64 (.mul64 (v# 26) (v# 4)) (.mul64 (v# 25) (v# 3))) (.ite (v# 17) (v# 0) (.f64 (wN 0)))) <|
  .let_ "ir" (.div64 (.f64 (wN 1)) (v# 22)) <|
  .let_ "ga" (call1 n.b.g hBody (.ite (v# 21) (v# 18) (.f64 (wN 0))) .hot) <|
  .let_ "gb" (call1 n.b.g hBody (.ite (v# 21) (v# 18) (.f64 (wN 0))) .hot) <|
  .let_ "gr" (call1 n.b.g hBody (.ite (v# 21) (v# 2) (.f64 (wN 0))) .hot) <|
  .let_ "ta" (.mul64 (call1 n.b.rg rgBody (.ite (v# 24) (.f64 (wN 0)) (v# 31))) (v# 31)) <|
  .let_ "tb" (.mul64 (call1 n.b.rg rgBody (.ite (v# 24) (.f64 (wN 0)) (v# 31))) (v# 31)) <|
  .let_ "tr" (.mul64 (call1 n.b.rg rgBody (.ite (v# 24) (.f64 (wN 0)) (v# 28))) (v# 28)) <|
  .let_ "na1" (.ite (v# 27) (v# 5) (v# 2)) <|
  .let_ "nb1" (.ite (v# 27) (v# 5) (v# 2)) <|
  .let_ "nr1" (.ite (v# 27) (v# 5) (v# 2)) <|
  .let_ "g1" (.div64 (.mul64 (v# 2) (v# 1)) (v# 0)) <|
  .let_ "ua" (.mul64 (v# 38) (.f64 wI2pi)) <|
  .let_ "ub" (.mul64 (v# 38) (.f64 wI2pi)) <|
  .let_ "ur" (.mul64 (v# 12) (.f64 w2pi)) <|
  .let_ "rt" (.sqrt64 (.mul64 (.mul64 (.ite (v# 34) (v# 2) (.f64 (wN 1))) (.ite (v# 33) (v# 1) (.f64 (wN 1)))) (.ite (v# 32) (v# 0) (.f64 (wN
    1))))) <|
  .let_ "fr" (loC n.b f (v# 42) (v# 41) (v# 37) (v# 40) (v# 39) (.neg64 (v# 38))) <|
  .let_ "u" (.mul64 (.sub64 (lg0C n.b (.div64 (v# 37) (.mul64 (.mul64 (v# 1) (v# 5)) (v# 0)))) (v# 16)) (v# 0)) <|
  .tcons (.ite (.lt64 (v# 17) (.f64 w124)) (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 0)) (.tcons (.div64 (.f64 (wN 1)) (v# 1)) .tnil)
def farC (n : Nms) (f : Bool) {Γ : List Ty} (A B X Y D R V : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "x", "y", "d", "r", "v"]) (n.p ++ "far" ++ n.t) .dontCare (farB n
    f) (.tcons A (.tcons B (.tcons X (.tcons Y (.tcons D (.tcons R (.tcons V .tnil)))))))

/-- `uuF` and `ungF`. -/
def unB (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a, b >= 8 near the mean, the uniform form of betainc_regf: with E = -log((x r/a)^a (y r/b)^b), I = e^-E h; the step (log(v/h) + E)/slope and") <|
  .note (.rem "the slope, a quotient of Stirling's series over sqrt(2 pi c) h.") <|
  .let_ "e" (.add64 (call2n n.b.e ["a", "d"] eBody (v# 4) (v# 2)) (call2n n.b.e ["a", "d"] eBody (v# 3) (.neg64 (v# 2)))) <|
  .let_ "c" (.add64 (.div64 (.f64 (wN 1)) (v# 5)) (.div64 (.f64 (wN 1)) (v# 4))) <|
  .let_ "v1" (.mul64 (call3 n.b.s ["c", "m", "w"] (sBody f) (v# 0) (.div64 (.sub64 (v# 5) (v# 6)) (.add64 (v# 6) (v# 5))) (.div64 (v# 4) (v# 3)))
    (.mul64 (.sqrt64 (v# 0)) (.f64 wS2P))) <|
  .let_ "z" (.sqrt64 (v# 2)) <|
  .let_ "ec1" ecBody <|
  .let_ "nv" (.neg64 (v# 2)) <|
  .let_ "h" (.add64 (.mul64 (.f64 wHalf) (v# 1)) (.ite (ge0I (v# 8)) (v# 0) (v# 3))) <|
  .let_ "g" (.div64 (.mul64 (call1 n.b.g hBody (.div64 (.f64 (wN 1)) (v# 11)) .hot) (call1 n.b.g hBody (.div64 (.f64 (wN 1)) (v# 10)) .hot)) (.mul64 (.mul64
    (.mul64 (call1 n.b.g hBody (.div64 (.f64 (wN 1)) (.add64 (v# 11) (v# 10))) .hot) (.sqrt64 (v# 5))) (.f64 wQ2P)) (v# 0))) <|
  .let_ "u" (.div64 (.add64 (lg0C n.b (.div64 (v# 8) (v# 1))) (v# 7)) (v# 0)) <|
  .tcons (.ite (.lt64 (.f64 w110) (v# 8)) (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 0)) (.tcons (v# 1) .tnil)
def unC (n : Nms) (f : Bool) {Γ : List Ty} (A B D S V : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "d", "s", "v"]) (n.p ++ "uniform" ++ n.t) .dontCare (unB n f) (.tcons A
    (.tcons B (.tcons D (.tcons S (.tcons V .tnil)))))

/-- `sideIF`. -/
def sideB : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .bool :=
  .note (.rem "Whether 1 - I_y(b, a) is the one for x: d > 0 for a, b >= 8; else about z (a+b+2) > m+1, m the smaller one of a, b and z its x or y.") <|
  .let_ "m" (.ite (.lt64 (v# 5) (v# 4)) (v# 5) (v# 4)) <|
  .let_ "z" (.ite (.lt64 (v# 6) (v# 5)) (v# 4) (v# 3)) <|
  .let_ "r2" (.add64 (v# 3) (.f64 (wN 2))) <|
  .let_ "t0" (.sub64 (.mul64 (v# 1) (.ite (.lt64 (v# 0) (.f64 (wN 6))) (.f64 (wN 6)) (v# 0))) (.f64 (wN 3))) <|
  .let_ "t1" (.sub64 (.mul64 (v# 2) (v# 1)) (.add64 (v# 3) (.f64 (wN 1)))) <|
  .let_ "t" (.ite (.lt64 (v# 4) (.f64 (wN 2))) (v# 1) (v# 0)) <|
  .let_ "nt" (.neg64 (v# 0)) <|
  .let_ "t2" (.ite (.lt64 (v# 12) (v# 11)) (v# 1) (v# 0)) <|
  .lt64 (.f64 (wN 0)) (.ite (.lt64 (v# 7) (.f64 (wN 8))) (v# 0) (v# 8))
def sideC (n : Nms) {Γ : List Ty} (A B X Y R D : Exp Γ .f64) : Exp Γ .bool :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "x", "y", "r", "d"]) (n.p ++ "side") .dontCare (sideB) (.tcons A (.tcons
    B (.tcons X (.tcons Y (.tcons R (.tcons D .tnil))))))

/-- `resC`. -/
def resI (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "A number of the sign of v - I_x(a, b), x a binary32 or the middle of two, up to 1/2.") <|
  .let_ "y" (.sub64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "d" (call3 n.b.lam ["a", "b", "x"] lamBody (v# 5) (v# 4) (v# 1) .hot) <|
  .let_ "r" (.add64 (v# 6) (v# 5)) <|
  .let_ "s" (.add64 (.mul64 (v# 3) (v# 6)) (.sub64 (v# 7) (.mul64 (v# 3) (v# 7)))) <|
  .ite (.eq (.and (.xor (bwI (.lt64 (.ite (.lt64 (v# 8) (v# 7)) (v# 8) (v# 7)) (.f64 (wN 8)))) (.word 1#32)) (.xor (bwI (.lt64 (v# 0) (.mul64 (.f64
    BetaincReg.F32.w3) (absI (v# 2))))) (.word 1#32))) (.word 1#32))
    (.let_ "up" (ge0I (v# 2)) <|
    .unpack (ts := [.f64, .f64]) (names := ["u", "g"]) (unC n f (v# 9) (v# 8) (v# 3) (v# 1) (.ite (v# 0) (v# 6) (v# 7))) <|
    .let_ "nu" (.neg64 (v# 1)) <|
    .ite (v# 3) (v# 0) (v# 2))
    (.let_ "up" (sideC n (v# 8) (v# 7) (v# 4) (v# 3) (v# 1) (v# 2)) <|
    .let_ "a1" (.ite (v# 0) (v# 8) (v# 9)) <|
    .let_ "b1" (.ite (v# 1) (v# 10) (v# 9)) <|
    .let_ "x1" (.ite (v# 2) (v# 6) (v# 7)) <|
    .let_ "y1" (.ite (v# 3) (v# 8) (v# 7)) <|
    .let_ "nd" (.neg64 (v# 7)) <|
    .let_ "d1" (.ite (v# 5) (v# 0) (v# 8)) <|
    .let_ "v1" (.ite (v# 6) (v# 12) (v# 13)) <|
    .let_ "w1" (.ite (v# 7) (v# 14) (v# 13)) <|
    .unpack (ts := [.f64, .f64]) (names := ["u", "g"]) (.ite (.lt64 (v# 7) (.f64 (wN 2))) (smC n f (v# 7) (v# 6) (v# 5) (v# 4) (kC n (v# 7) (v# 6)
      (v# 1) (v# 0))) (farC n f (v# 7) (v# 6) (v# 5) (v# 4) (v# 2) (v# 10) (v# 1))) <|
    .let_ "nu" (.neg64 (v# 1)) <|
    .ite (v# 11) (v# 0) (v# 2))
def resC' (n : Nms) (f : Bool) {Γ : List Ty} (A B V W X : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "v", "w", "x"]) (n.p ++ "residual" ++ n.t) .cold (resI n f) (.tcons A (.tcons
    B (.tcons V (.tcons W (.tcons X .tnil)))))

end Mathri.Special.BetaincInv.F32
