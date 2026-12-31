/-
The program of the starts. Nothing is proved of them.
-/
module

public import Mathri.Special.BetaincInv.F32.Data
public import Mathri.Special.BetaincInv.F32.IrS

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32


/-- The entry `r + k` of the table. -/
def tbI {Γ : List Ty} (r : Var Γ .u32) (k : ℕ) : Exp Γ .f64 := .ext (.ofBits (.table "betaincinv_start" tab (.iadd (.var r) (.word (BitVec.ofNat 32 k)))))

def slgB : Exp [.f64] .f64 :=
  .note (.rem "log(x) to about 2^-16, for the starts.") <|
  .let_ "w" (.bits64 (v# 0)) <|
  .let_ "k" (.shr (.iadd (v# 0) (.word 0x00095f6200000000#64)) 52) <|
  .let_ "f" (.sub64 (.ofBits64 (.iadd (.isub (v# 1) (.shl (v# 0) 52)) (.word 0x3ff0000000000000#64))) (.f64 (wN 1))) <|
  .let_ "f2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "f4" (.mul64 (v# 0) (v# 0)) <|
  .add64 (.mul64 (.sub64 (.ofBits64 (.iadd (v# 3) (.word 0x4330000000000000#64))) (.f64 0x43300000000003ff)) (.f64 wLn2)) (.add64 (.add64 (.mul64
    (v# 2) (.add64 (.f64 0x3fefffffda0c0df5) (.mul64 (.f64 0xbfe000079ba9445b) (v# 2)))) (.mul64 (.mul64 (v# 1) (v# 2)) (.add64 (.f64
    0x3fd555a4b2ac56b2) (.mul64 (.f64 0xbfcff63a4b530f92) (v# 2))))) (.mul64 (.mul64 (v# 0) (v# 2)) (.add64 (.add64 (.f64 0x3fc977940d4c9fbf)
    (.mul64 (.f64 0xbfc6125adbd930c7) (v# 2))) (.mul64 (v# 1) (.add64 (.f64 0x3fc4cc8381fcce27) (.mul64 (.f64 0xbfba03b0ecc70d4c) (v# 2)))))))
def slgC (n : Nms) {Γ : List Ty} (X : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) (n.p ++ "start_log") .dontCare (slgB) (.tcons X .tnil)

def sm0B (n : Nms) : Exp [.f64, .f64] .f64 :=
  .note (.rem "log(Gamma(a+c)/(Gamma(c) Gamma(1+a)))/a to about 2^-13, a <= 8 <= c.") <|
  .let_ "v" (.div64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "n" (.div64 (.f64 (wN 1)) (.add64 (.add64 (v# 1) (v# 1)) (v# 2))) <|
  .let_ "s" (.mul64 (v# 3) (v# 0)) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "la" (.mul64 (.mul64 (.mul64 (.f64 (wN 2)) (v# 4)) (v# 2)) (.add64 (.f64 (wN 1)) (.mul64 (v# 0) (.add64 (.f64 0x3fd5555555555555) (.mul64
    (v# 0) (.add64 (.f64 0x3fc999999999999a) (.mul64 (v# 0) (.f64 0x3fc2492492492492)))))))) <|
  .let_ "a2" (.mul64 (v# 6) (v# 6)) <|
  .let_ "l" (.div64 (.add64 (.add64 (.f64 0xbfe277f700535a95) (.mul64 (.f64 0x3fd64981411aa164) (v# 7))) (.mul64 (.add64 (.f64 0x3fcceea61f372f14)
    (.mul64 (.f64 0x3f6862986a58548c) (v# 7))) (v# 0))) (.add64 (.add64 (.f64 (wN 1)) (.mul64 (.f64 0x3fea2c7e89b922eb) (v# 7))) (.mul64 (.f64
    0x3fb8bd52ef5135ee) (v# 0)))) <|
  .sub64 (.add64 (slgC n (v# 7)) (.add64 (.sub64 (v# 2) (.f64 (wN 1))) (.mul64 (v# 6) (.sub64 (.mul64 (.sub64 (v# 8) (.f64 wHalf)) (v# 2)) (.div64
    (.f64 0x3fb5555555555555) (.add64 (v# 8) (v# 7))))))) (v# 0)
def sm0C (n : Nms) {Γ : List Ty} (A C : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["a", "c"]) (n.p ++ "start_lgamma") .dontCare (sm0B n) (.tcons A (.tcons C .tnil))

def ratB : Exp [.f64, .f64, .f64, .u32] .f64 :=
  .note (.rem "The rational of the row i of the table, each variable scaled.") <|
  .let_ "x1" (.add64 (.mul64 (v# 2) (tbI (.succ (.succ (.succ .zero))) 33)) (tbI (.succ (.succ (.succ .zero))) 34)) <|
  .let_ "y1" (.add64 (.mul64 (v# 2) (tbI (.succ (.succ (.succ (.succ .zero)))) 35)) (tbI (.succ (.succ (.succ (.succ .zero)))) 36)) <|
  .let_ "z1" (.add64 (.mul64 (v# 2) (tbI (.succ (.succ (.succ (.succ (.succ .zero))))) 37)) (tbI (.succ (.succ (.succ (.succ (.succ .zero))))) 38))
    <|
  .let_ "x2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "y2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "z2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "n" (.add64 (.add64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 0)
    (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 1) (v# 3))) (.mul64 (tbI (.succ (.succ (.succ (.succ
    (.succ (.succ (.succ (.succ (.succ .zero))))))))) 2) (v# 0))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ (.succ .zero))))))))) 3) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 4) (v# 3))) (.mul64
    (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 5) (v# 0))) (v# 4))) (.mul64 (.add64 (.add64 (tbI (.succ
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 6) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ .zero))))))))) 7) (v# 3))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 8) (v# 0)))
    (v# 1))) (.mul64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 9) (.mul64
    (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 10) (v# 3))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ
    (.succ (.succ (.succ (.succ .zero))))))))) 11) (v# 0))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ .zero))))))))) 12) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 13) (v# 3))) (.mul64 (tbI
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 14) (v# 0))) (v# 4))) (.mul64 (.add64 (tbI (.succ (.succ (.succ
    (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 15) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero))))))))) 16) (v# 3))) (v# 1))) (v# 5))) (.mul64 (.add64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ (.succ (.succ .zero))))))))) 17) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 18) (v# 3)))
    (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 19) (v# 0))) (.mul64 (.add64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 20) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero))))))))) 21) (v# 3))) (v# 4))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 22) (v# 1)))
    (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 23) (.mul64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) 24) (v# 3))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ (.succ .zero))))))))) 25) (v# 4))) (v# 5))) (v# 2))) <|
  .div64 (v# 0) (.add64 (.add64 (.add64 (.add64 (.f64 (wN 1)) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))))))) 26) (v# 4))) (.mul64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) 27)
    (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) 28) (v# 4))) (v# 5))) (.mul64 (.add64
    (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) 29) (.mul64 (tbI (.succ (.succ (.succ (.succ
    (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) 30) (v# 4))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ (.succ .zero)))))))))) 31) (v# 5))) (v# 6))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))))))) 32) (v# 3)))
def ratC (n : Nms) {Γ : List Ty} (I : Exp Γ .u32) (X Y Z : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "x", "y", "z"]) (n.p ++ "start_rational") .dontCare (ratB) (.tcons I (.tcons X (.tcons Y
    (.tcons Z .tnil))))

def dsB (n : Nms) : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "a, b >= 2: |d| of the start x = (a + d)/(a+b), from the normal quantile z of the smaller one of p, q: t = log(1 + d (a+b)/(...)), a rational in") <|
  .note (.rem "z sqrt(c), (b-a)/(a+b) and c = 1/a + 1/b.") <|
  .let_ "v" (.ite (.lt64 (v# 2) (v# 1)) (v# 2) (v# 1)) <|
  .let_ "a1" (.ite (.lt64 (v# 3) (v# 2)) (v# 4) (v# 5)) <|
  .let_ "b1" (.ite (.lt64 (v# 4) (v# 3)) (v# 6) (v# 5)) <|
  .let_ "w" (.sqrt64 (.mul64 (.neg64 (.f64 (wN 2))) (slgC n (v# 2)))) <|
  .let_ "w2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "w4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "zq" (.div64 (.add64 (.add64 (.add64 (.f64 0xc00831ed41c4d805) (.mul64 (.f64 0xc012f6214a872c36) (v# 2))) (.mul64 (.add64 (.f64
    0x4008754022c1db07) (.mul64 (.f64 0x4003664256f57d01) (v# 2))) (v# 1))) (.mul64 (.f64 0x3fcb44ed46355e02) (v# 0))) (.add64 (.add64 (.f64
    0x3ff0000000000000) (.mul64 (.f64 0x40100ded36d1c37a) (v# 2))) (.mul64 (.add64 (.f64 0x400372ce401704d4) (.mul64 (.f64 0x3fcb43486156eb84)
    (v# 2))) (v# 1)))) <|
  .let_ "c" (.add64 (.div64 (.f64 (wN 1)) (v# 11)) (.div64 (.f64 (wN 1)) (v# 10))) <|
  .let_ "m" (.div64 (.sub64 (v# 5) (v# 6)) (v# 8)) <|
  .let_ "i" (.ite (.lt64 (v# 13) (.f64 (wN 8))) (.word 83#32) (.word 0#32)) <|
  .let_ "e" (.mul64 (.mul64 (v# 3) (.sqrt64 (v# 2))) (tbI .zero 82)) <|
  .let_ "e2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "e4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "m2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "m4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "c2" (.mul64 (v# 7) (v# 7)) <|
  .let_ "n" (.add64 (.add64 (.add64 (.add64 (.add64 (.add64 (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 0) (v# 8)) (.mul64
    (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 1) (v# 8)) (v# 7))) (.mul64 (.add64 (.mul64 (tbI (.succ (.succ (.succ (.succ
    (.succ (.succ .zero)))))) 2) (v# 8)) (.mul64 (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 3) (v# 8)) (v# 7))) (v# 2)))
    (.mul64 (.add64 (.add64 (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 4) (v# 8)) (.mul64 (.mul64 (tbI (.succ (.succ (.succ
    (.succ (.succ (.succ .zero)))))) 5) (v# 8)) (v# 7))) (.mul64 (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 6) (v# 8))
    (v# 2))) (v# 1))) (.mul64 (.add64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 7) (.mul64 (tbI
    (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 8) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 9)
    (v# 0))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 10) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ
    (.succ .zero)))))) 11) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 12) (v# 0))) (v# 7))) (.mul64 (.add64
    (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 13) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))) 14) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 15) (v# 0))) (.mul64 (.add64 (.add64 (tbI (.succ
    (.succ (.succ (.succ (.succ (.succ .zero)))))) 16) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 17) (v# 8))) (.mul64 (tbI
    (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 18) (v# 0))) (v# 7))) (v# 2))) (.mul64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ .zero)))))) 19) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 20) (v# 8))) (.mul64 (tbI (.succ
    (.succ (.succ (.succ (.succ (.succ .zero)))))) 21) (v# 0))) (.mul64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 22)
    (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 23) (v# 8))) (v# 7))) (.mul64 (.add64 (tbI (.succ (.succ (.succ (.succ
    (.succ (.succ .zero)))))) 24) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 25) (v# 8))) (v# 2))) (v# 1))) (v# 5)))
    (.mul64 (.add64 (.add64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 26) (.mul64 (tbI (.succ
    (.succ (.succ (.succ (.succ (.succ .zero)))))) 27) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 28) (v# 0)))
    (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 29) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))) 30) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 31) (v# 0))) (v# 7))) (.mul64 (.add64 (.add64
    (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 32) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 33)
    (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 34) (v# 0))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ
    (.succ (.succ (.succ .zero)))))) 35) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 36) (v# 8))) (.mul64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ .zero)))))) 37) (v# 0))) (v# 7))) (v# 2))) (.mul64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ
    (.succ .zero)))))) 38) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 39) (v# 8))) (.mul64 (.add64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ .zero)))))) 40) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 41) (v# 8))) (v# 7))) (.mul64
    (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 42) (v# 2))) (v# 1))) (.mul64 (.add64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ
    (.succ (.succ (.succ (.succ (.succ .zero)))))) 43) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 44) (v# 8))) (.mul64 (tbI
    (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 45) (v# 0))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))) 46) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 47) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ
    (.succ .zero)))))) 48) (v# 0))) (v# 7))) (.mul64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 49) (.mul64
    (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 50) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 51)
    (v# 0))) (.mul64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 52) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))) 53) (v# 8))) (v# 7))) (v# 2))) (.mul64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 54)
    (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 55) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))) 56) (v# 7))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 57) (v# 2))) (v# 1))) (v# 5))) (v# 4))) (.mul64
    (.add64 (.add64 (.add64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 58) (.mul64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ .zero)))))) 59) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 60) (v# 0))) (.mul64
    (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 61) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 62)
    (v# 8))) (v# 7))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 63) (.mul64 (tbI (.succ (.succ (.succ
    (.succ (.succ (.succ .zero)))))) 64) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 65) (v# 7))) (v# 2))) (.mul64
    (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 66) (v# 1))) (.mul64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ
    (.succ .zero)))))) 67) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 68) (v# 8))) (.mul64 (.add64 (tbI (.succ (.succ
    (.succ (.succ (.succ (.succ .zero)))))) 69) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 70) (v# 8))) (v# 7))) (.mul64
    (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 71) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) 72)
    (v# 7))) (v# 2))) (v# 5))) (v# 3))) <|
  .let_ "o" (.div64 (v# 0) (.add64 (.add64 (.f64 (wN 1)) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    73) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) 74) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ
    (.succ (.succ .zero))))))) 75) (v# 3))) (v# 6))) (.mul64 (.add64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero))))))) 76) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) 77) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ
    (.succ (.succ (.succ (.succ .zero))))))) 78) (v# 3))) (.mul64 (.add64 (.add64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero))))))) 79) (.mul64 (tbI (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) 80) (v# 8))) (.mul64 (tbI (.succ (.succ (.succ
    (.succ (.succ (.succ (.succ .zero))))))) 81) (v# 3))) (v# 6))) (v# 5)))) <|
  .let_ "g" (.let_ "c" (.lt64 (v# 0) (.f64 0x3f50000000000000)) (.let_ "c" (.sub64 (exC n (v# 1)) (.f64 (wN 1))) (.ite (v# 1) (v# 2) (v# 0)))) <|
  .mul64 (.div64 (.mul64 (v# 17) (v# 16)) (.add64 (v# 19) (.mul64 (v# 17) (v# 0)))) (v# 0)
def dsC (n : Nms) {Γ : List Ty} (A B P Q R : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "p", "q", "r"]) (n.p ++ "start_mean") .dontCare (dsB n) (.tcons A (.tcons B
    (.tcons P (.tcons Q (.tcons R .tnil)))))

def k1B (n : Nms) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "About log(x) + ..., for a >= 2: (log(v (1+r)) - log(Gamma(a+c)/(Gamma(c) Gamma(1+a))))/a.") <|
  .unpack (ts := [.f64, .f64]) (names := ["p7a", "s7"]) (p7C n (v# 2) (v# 1)) <|
  .let_ "sb" (.lt64 (v# 3) (.f64 (wN 8))) <|
  .let_ "tt" (.let_ "c" (.mul64 (.add64 (.f64 (wN 1)) (.div64 (v# 5) (v# 4))) (.add64 (.f64 (wN 1)) (.div64 (.mul64 (v# 5) (v# 1)) (v# 2)))) (.ite
    (v# 1) (v# 0) (.f64 (wN 1)))) <|
  .sub64 (.mul64 (slgC n (.mul64 (v# 4) (v# 0))) (.div64 (.f64 (wN 1)) (v# 6))) (sm0C n (v# 6) (.let_ "c" (.add64 (v# 5) (.f64 (wN 8))) (.ite
    (v# 2) (v# 0) (v# 6))))
def k1C (n : Nms) {Γ : List Ty} (A B V : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "v"]) (n.p ++ "start_log_p") .dontCare (k1B n) (.tcons A (.tcons B (.tcons V .tnil)))

def lowB (n : Nms) : Exp [.bool, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The start from k = log(x) + ...: x = e^k R(e^k (a+b+1)/(a+1), a, 1/(b+1)), of the variable of a1.") <|
  .let_ "a1" (.ite (v# 0) (v# 3) (v# 4)) <|
  .let_ "b1" (.ite (v# 1) (v# 5) (v# 4)) <|
  .let_ "u" (exC n (.ite (.lt64 (v# 3) (.f64 0xc085900000000000)) (.f64 0xc085900000000000) (v# 3))) <|
  .let_ "i" (.let_ "c" (.lt64 (v# 2) (.f64 (wN 2))) (.let_ "c" (.let_ "c" (.lt64 (v# 2) (.f64 (wN 2))) (.let_ "c" (.word 166#32) (.let_ "c" (.word
    206#32) (.ite (v# 2) (v# 1) (v# 0))))) (.let_ "c" (.let_ "c" (.lt64 (v# 4) (.f64 (wN 4))) (.let_ "c" (.word 246#32) (.let_ "c" (.let_ "c"
    (.lt64 (v# 5) (.f64 (wN 8))) (.let_ "c" (.word 446#32) (.let_ "c" (.word 286#32) (.ite (v# 2) (v# 1) (v# 0))))) (.ite (v# 2) (v# 1) (v# 0)))))
    (.ite (v# 2) (v# 1) (v# 0))))) <|
  .let_ "x" (.mul64 (v# 1) (ratC n (v# 0) (.div64 (.mul64 (v# 1) (.add64 (v# 6) (.f64 (wN 1)))) (.add64 (v# 3) (.f64 (wN 1)))) (v# 3) (.div64 (.f64
    (wN 1)) (.add64 (v# 2) (.f64 (wN 1)))))) <|
  .let_ "y" (.sub64 (.f64 (wN 1)) (v# 0)) <|
  .tcons (.ite (v# 6) (v# 0) (v# 1)) (.tcons (.ite (v# 6) (v# 1) (v# 0)) .tnil)
def lowC (n : Nms) {Γ : List Ty} (A B R K : Exp Γ .f64) (up' : Exp Γ .bool) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .bool]) (params := ["a", "b", "r", "k", "up"]) (n.p ++ "start_low") .dontCare (lowB n) (.tcons A (.tcons B
    (.tcons R (.tcons K (.tcons up' .tnil)))))

def xsB (n : Nms) : Exp [.bool, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The start from k = log(x) + ..., or for a < 2 <= b and a small q from the tail 1 - x = e^(-o).") <|
  .ite (.eq (.and (bwI (.lt64 (v# 5) (.f64 (wN 2)))) (.xor (bwI (.lt64 (v# 4) (.f64 (wN 2)))) (.word 1#32))) (.word 1#32))
    (.unpack (ts := [.f64, .f64]) (names := ["p7a", "s7"]) (p7C n (v# 5) (v# 4)) <|
    .let_ "sb" (.lt64 (v# 6) (.f64 (wN 8))) <|
    .let_ "tt" (.let_ "c" (.mul64 (.add64 (.f64 (wN 1)) (.div64 (v# 8) (v# 7))) (.add64 (.f64 (wN 1)) (.div64 (.mul64 (v# 8) (v# 1)) (v# 2))))
      (.ite (v# 1) (v# 0) (.f64 (wN 1)))) <|
    .let_ "bp" (.add64 (v# 8) (.mul64 (.sub64 (v# 9) (.f64 (wN 1))) (.f64 wHalf))) <|
    .let_ "s" (.sub64 (.mul64 (v# 10) (.sub64 (sm0C n (v# 10) (.let_ "c" (.add64 (v# 9) (.f64 (wN 8))) (.ite (v# 3) (v# 0) (v# 10)))) (slgC n
      (v# 0)))) (slgC n (.mul64 (.mul64 (v# 8) (.div64 (.f64 (wN 1)) (v# 10))) (v# 1)))) <|
    .ite (.lt64 (.sub64 (.f64 0x3ffe666666666666) (.mul64 (.f64 0x3fe70a3d70a3d70a) (v# 11))) (v# 0))
      (.let_ "i" (.let_ "c" (.lt64 (v# 0) (.f64 (wN 7))) (.let_ "c" (.word 326#32) (.let_ "c" (.let_ "c" (.lt64 (v# 2) (.f64 (wN 28))) (.let_ "c"
        (.word 366#32) (.let_ "c" (.word 406#32) (.ite (v# 2) (v# 1) (v# 0))))) (.ite (v# 2) (v# 1) (v# 0))))) <|
      .let_ "o" (.div64 (ratC n (v# 0) (v# 1) (v# 12) (.div64 (.f64 (wN 1)) (v# 11))) (v# 2)) <|
      .let_ "y" (exC n (.neg64 (v# 0))) <|
      .let_ "x" (.let_ "c" (.lt64 (v# 1) (.f64 0x3f50000000000000)) (.let_ "c" (.sub64 (.f64 (wN 1)) (v# 1)) (.ite (v# 1) (v# 3) (v# 0)))) <|
      .tcons (v# 0) (.tcons (.let_ "c" (.lt64 (v# 0) (.f64 wHalf)) (.let_ "c" (.sub64 (.f64 (wN 1)) (v# 1)) (.ite (v# 1) (v# 0) (v# 3)))) .tnil))
      (lowC n (v# 11) (v# 10) (v# 8) (v# 7) (v# 6)))
    (lowC n (v# 5) (v# 4) (v# 2) (v# 1) (v# 0))
def xsC (n : Nms) {Γ : List Ty} (A B Q R K : Exp Γ .f64) (up' : Exp Γ .bool) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .bool]) (params := ["a", "b", "q", "r", "k", "up"]) (n.p ++ "start_tail") .dontCare (xsB n) (.tcons A
    (.tcons B (.tcons Q (.tcons R (.tcons K (.tcons up' .tnil))))))

end Mathri.Special.BetaincInv.F32
