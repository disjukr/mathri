/-
The program of the small form (`SFn.lean`): `log Γ`, `log p` in the form of `kF`, the series as a tree, and the step.
-/
module

public import Mathri.Special.BetaincInv.F32.AtF
public import Mathri.Special.BetaincReg.F32.Fn

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32


/-- The names of the C functions: those of `betainc_regf`, the prefix of the others, and what ends the names of those with a variant for FMA. -/
structure Nms where
  b : BetaincReg.F32.Names
  p : String
  t : String

/-- `|x|`. -/
def absI {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (.and (.bits64 x) (.word 0x7fffffffffffffff#64))
/-- A truth value as a word. -/
def bwI {Γ : List Ty} (p : Exp Γ .bool) : Exp Γ .u32 := .ite p (.word 1#32) (.word 0#32)

/-- The polynomials of `log(Γ(1+a))/a` on `[0, 1]` and `[1, 2]`, and zeros. -/
def lgTab : List (BitVec 64) := (GammaIncInv.lgW0 ++ GammaIncInv.lgW1 ++ List.replicate 8 0).map (BitVec.ofNat 64)
def lgtI {Γ : List Ty} (i : Var Γ .u32) (k : ℕ) : Exp Γ .f64 := .ofBits64 (.table "betaincinv_lgamma" lgTab (.iadd (.var i) (.word (BitVec.ofNat 32 k))))

/-- `treeF`. -/
def treeB (f : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "g = a sum_{k>=1} (1-b)(2-b)...(k-b) x^k/(k! (a+k)), 25 terms added by twos: (product, sum, denominator) of each part.") <|
  .let_ "p1" (.mul64 (.sub64 (.f64 (wN 1)) (v# 1)) (.mul64 (v# 0) (.f64 0x3ff0000000000000))) <|
  .let_ "d1" (.add64 (v# 3) (.f64 (wN 1))) <|
  .let_ "n1" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p2" (.mul64 (.sub64 (.f64 (wN 2)) (v# 4)) (.mul64 (v# 3) (.f64 0x3fe0000000000000))) <|
  .let_ "d2" (.add64 (v# 6) (.f64 (wN 2))) <|
  .let_ "n2" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p3" (.mul64 (.sub64 (.f64 (wN 3)) (v# 7)) (.mul64 (v# 6) (.f64 0x3fd5555555555555))) <|
  .let_ "d3" (.add64 (v# 9) (.f64 (wN 3))) <|
  .let_ "n3" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p4" (.mul64 (.sub64 (.f64 (wN 4)) (v# 10)) (.mul64 (v# 9) (.f64 0x3fd0000000000000))) <|
  .let_ "d4" (.add64 (v# 12) (.f64 (wN 4))) <|
  .let_ "n4" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p5" (.mul64 (.sub64 (.f64 (wN 5)) (v# 13)) (.mul64 (v# 12) (.f64 0x3fc999999999999a))) <|
  .let_ "d5" (.add64 (v# 15) (.f64 (wN 5))) <|
  .let_ "n5" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p6" (.mul64 (.sub64 (.f64 (wN 6)) (v# 16)) (.mul64 (v# 15) (.f64 0x3fc5555555555555))) <|
  .let_ "d6" (.add64 (v# 18) (.f64 (wN 6))) <|
  .let_ "n6" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p7" (.mul64 (.sub64 (.f64 (wN 7)) (v# 19)) (.mul64 (v# 18) (.f64 0x3fc2492492492492))) <|
  .let_ "d7" (.add64 (v# 21) (.f64 (wN 7))) <|
  .let_ "n7" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p8" (.mul64 (.sub64 (.f64 (wN 8)) (v# 22)) (.mul64 (v# 21) (.f64 0x3fc0000000000000))) <|
  .let_ "d8" (.add64 (v# 24) (.f64 (wN 8))) <|
  .let_ "n8" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p9" (.mul64 (.sub64 (.f64 (wN 9)) (v# 25)) (.mul64 (v# 24) (.f64 0x3fbc71c71c71c71c))) <|
  .let_ "d9" (.add64 (v# 27) (.f64 (wN 9))) <|
  .let_ "n9" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p10" (.mul64 (.sub64 (.f64 (wN 10)) (v# 28)) (.mul64 (v# 27) (.f64 0x3fb999999999999a))) <|
  .let_ "d10" (.add64 (v# 30) (.f64 (wN 10))) <|
  .let_ "n10" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p11" (.mul64 (.sub64 (.f64 (wN 11)) (v# 31)) (.mul64 (v# 30) (.f64 0x3fb745d1745d1746))) <|
  .let_ "d11" (.add64 (v# 33) (.f64 (wN 11))) <|
  .let_ "n11" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p12" (.mul64 (.sub64 (.f64 (wN 12)) (v# 34)) (.mul64 (v# 33) (.f64 0x3fb5555555555555))) <|
  .let_ "d12" (.add64 (v# 36) (.f64 (wN 12))) <|
  .let_ "n12" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p13" (.mul64 (.sub64 (.f64 (wN 13)) (v# 37)) (.mul64 (v# 36) (.f64 0x3fb3b13b13b13b14))) <|
  .let_ "d13" (.add64 (v# 39) (.f64 (wN 13))) <|
  .let_ "n13" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p14" (.mul64 (.sub64 (.f64 (wN 14)) (v# 40)) (.mul64 (v# 39) (.f64 0x3fb2492492492492))) <|
  .let_ "d14" (.add64 (v# 42) (.f64 (wN 14))) <|
  .let_ "n14" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p15" (.mul64 (.sub64 (.f64 (wN 15)) (v# 43)) (.mul64 (v# 42) (.f64 0x3fb1111111111111))) <|
  .let_ "d15" (.add64 (v# 45) (.f64 (wN 15))) <|
  .let_ "n15" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p16" (.mul64 (.sub64 (.f64 (wN 16)) (v# 46)) (.mul64 (v# 45) (.f64 0x3fb0000000000000))) <|
  .let_ "d16" (.add64 (v# 48) (.f64 (wN 16))) <|
  .let_ "n16" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p17" (.mul64 (.sub64 (.f64 (wN 17)) (v# 49)) (.mul64 (v# 48) (.f64 0x3fae1e1e1e1e1e1e))) <|
  .let_ "d17" (.add64 (v# 51) (.f64 (wN 17))) <|
  .let_ "n17" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p18" (.mul64 (.sub64 (.f64 (wN 18)) (v# 52)) (.mul64 (v# 51) (.f64 0x3fac71c71c71c71c))) <|
  .let_ "d18" (.add64 (v# 54) (.f64 (wN 18))) <|
  .let_ "n18" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p19" (.mul64 (.sub64 (.f64 (wN 19)) (v# 55)) (.mul64 (v# 54) (.f64 0x3faaf286bca1af28))) <|
  .let_ "d19" (.add64 (v# 57) (.f64 (wN 19))) <|
  .let_ "n19" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p20" (.mul64 (.sub64 (.f64 (wN 20)) (v# 58)) (.mul64 (v# 57) (.f64 0x3fa999999999999a))) <|
  .let_ "d20" (.add64 (v# 60) (.f64 (wN 20))) <|
  .let_ "n20" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p21" (.mul64 (.sub64 (.f64 (wN 21)) (v# 61)) (.mul64 (v# 60) (.f64 0x3fa8618618618618))) <|
  .let_ "d21" (.add64 (v# 63) (.f64 (wN 21))) <|
  .let_ "n21" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p22" (.mul64 (.sub64 (.f64 (wN 22)) (v# 64)) (.mul64 (v# 63) (.f64 0x3fa745d1745d1746))) <|
  .let_ "d22" (.add64 (v# 66) (.f64 (wN 22))) <|
  .let_ "n22" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p23" (.mul64 (.sub64 (.f64 (wN 23)) (v# 67)) (.mul64 (v# 66) (.f64 0x3fa642c8590b2164))) <|
  .let_ "d23" (.add64 (v# 69) (.f64 (wN 23))) <|
  .let_ "n23" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p24" (.mul64 (.sub64 (.f64 (wN 24)) (v# 70)) (.mul64 (v# 69) (.f64 0x3fa5555555555555))) <|
  .let_ "d24" (.add64 (v# 72) (.f64 (wN 24))) <|
  .let_ "n24" (.mul64 (v# 1) (v# 0)) <|
  .let_ "p25" (.mul64 (.sub64 (.f64 (wN 25)) (v# 73)) (.mul64 (v# 72) (.f64 0x3fa47ae147ae147b))) <|
  .let_ "d25" (.add64 (v# 75) (.f64 (wN 25))) <|
  .let_ "n25" (.mul64 (v# 1) (v# 0)) <|
  .let_ "A1" (.mul64 (v# 72) (v# 69)) <|
  .let_ "B1" (maIR f (v# 73) (v# 72) (.mul64 (v# 75) (v# 71))) <|
  .let_ "D1" (.mul64 (v# 75) (v# 72)) <|
  .let_ "A2" (.mul64 (v# 69) (v# 66)) <|
  .let_ "B2" (maIR f (v# 70) (v# 69) (.mul64 (v# 72) (v# 68))) <|
  .let_ "D2" (.mul64 (v# 72) (v# 69)) <|
  .let_ "A3" (.mul64 (v# 66) (v# 63)) <|
  .let_ "B3" (maIR f (v# 67) (v# 66) (.mul64 (v# 69) (v# 65))) <|
  .let_ "D3" (.mul64 (v# 69) (v# 66)) <|
  .let_ "A4" (.mul64 (v# 63) (v# 60)) <|
  .let_ "B4" (maIR f (v# 64) (v# 63) (.mul64 (v# 66) (v# 62))) <|
  .let_ "D4" (.mul64 (v# 66) (v# 63)) <|
  .let_ "A5" (.mul64 (v# 11) (v# 8)) <|
  .let_ "B5" (maIR f (v# 12) (v# 8) (.mul64 (v# 11) (v# 7))) <|
  .let_ "D5" (.mul64 (v# 11) (v# 8)) <|
  .let_ "A6" (.mul64 (v# 8) (v# 5)) <|
  .let_ "B6" (maIR f (v# 9) (v# 5) (.mul64 (v# 8) (v# 4))) <|
  .let_ "D6" (.mul64 (v# 8) (v# 5)) <|
  .let_ "A7" (.mul64 (v# 5) (v# 2)) <|
  .let_ "B7" (maIR f (v# 6) (v# 2) (.mul64 (v# 5) (v# 1))) <|
  .let_ "D7" (.mul64 (v# 5) (v# 2)) <|
  .let_ "A8" (.mul64 (v# 69) (v# 66)) <|
  .let_ "B8" (maIR f (v# 70) (v# 69) (.mul64 (v# 72) (v# 68))) <|
  .let_ "D8" (.mul64 (v# 72) (v# 69)) <|
  .let_ "A9" (.mul64 (v# 66) (v# 63)) <|
  .let_ "B9" (maIR f (v# 67) (v# 66) (.mul64 (v# 69) (v# 65))) <|
  .let_ "D9" (.mul64 (v# 69) (v# 66)) <|
  .let_ "A10" (.mul64 (v# 63) (v# 60)) <|
  .let_ "B10" (maIR f (v# 64) (v# 63) (.mul64 (v# 66) (v# 62))) <|
  .let_ "D10" (.mul64 (v# 66) (v# 63)) <|
  .let_ "A11" (.mul64 (v# 60) (v# 57)) <|
  .let_ "B11" (maIR f (v# 61) (v# 60) (.mul64 (v# 63) (v# 59))) <|
  .let_ "D11" (.mul64 (v# 63) (v# 60)) <|
  .let_ "A12" (.mul64 (v# 11) (v# 8)) <|
  .let_ "B12" (maIR f (v# 12) (v# 8) (.mul64 (v# 11) (v# 7))) <|
  .let_ "D12" (.mul64 (v# 11) (v# 8)) <|
  .let_ "A13" (.mul64 (v# 8) (v# 5)) <|
  .let_ "B13" (maIR f (v# 9) (v# 5) (.mul64 (v# 8) (v# 4))) <|
  .let_ "D13" (.mul64 (v# 8) (v# 5)) <|
  .let_ "A14" (.mul64 (v# 5) (v# 2)) <|
  .let_ "B14" (maIR f (v# 6) (v# 2) (.mul64 (v# 5) (v# 1))) <|
  .let_ "D14" (.mul64 (v# 5) (v# 2)) <|
  .let_ "A15" (.mul64 (v# 23) (v# 2)) <|
  .let_ "B15" (maIR f (v# 24) (v# 2) (.mul64 (v# 23) (v# 1))) <|
  .let_ "D15" (.mul64 (v# 23) (v# 2)) <|
  .let_ "A16" (.mul64 (v# 69) (v# 66)) <|
  .let_ "B16" (maIR f (v# 70) (v# 69) (.mul64 (v# 72) (v# 68))) <|
  .let_ "D16" (.mul64 (v# 72) (v# 69)) <|
  .let_ "A17" (.mul64 (v# 66) (v# 63)) <|
  .let_ "B17" (maIR f (v# 67) (v# 66) (.mul64 (v# 69) (v# 65))) <|
  .let_ "D17" (.mul64 (v# 69) (v# 66)) <|
  .let_ "A18" (.mul64 (v# 63) (v# 60)) <|
  .let_ "B18" (maIR f (v# 64) (v# 63) (.mul64 (v# 66) (v# 62))) <|
  .let_ "D18" (.mul64 (v# 66) (v# 63)) <|
  .let_ "A19" (.mul64 (v# 60) (v# 57)) <|
  .let_ "B19" (maIR f (v# 61) (v# 60) (.mul64 (v# 63) (v# 59))) <|
  .let_ "D19" (.mul64 (v# 63) (v# 60)) <|
  .let_ "A20" (.mul64 (v# 11) (v# 8)) <|
  .let_ "B20" (maIR f (v# 12) (v# 8) (.mul64 (v# 11) (v# 7))) <|
  .let_ "D20" (.mul64 (v# 11) (v# 8)) <|
  .let_ "A21" (.mul64 (v# 8) (v# 5)) <|
  .let_ "B21" (maIR f (v# 9) (v# 5) (.mul64 (v# 8) (v# 4))) <|
  .let_ "D21" (.mul64 (v# 8) (v# 5)) <|
  .let_ "A22" (.mul64 (v# 5) (v# 2)) <|
  .let_ "B22" (maIR f (v# 6) (v# 2) (.mul64 (v# 5) (v# 1))) <|
  .let_ "D22" (.mul64 (v# 5) (v# 2)) <|
  .let_ "A23" (.mul64 (v# 2) (v# 66)) <|
  .let_ "B23" (maIR f (v# 3) (v# 69) (.mul64 (v# 2) (v# 68))) <|
  .let_ "D23" (.mul64 (v# 2) (v# 69)) <|
  .let_ "A24" (.mul64 (v# 26) (v# 2)) <|
  .let_ "B24" (maIR f (v# 27) (v# 2) (.mul64 (v# 26) (v# 1))) <|
  .let_ "D24" (.mul64 (v# 26) (v# 2)) <|
  .mul64 (v# 149) (.div64 (v# 1) (v# 0))
def treeC (n : Nms) (f : Bool) {Γ : List Ty} (A B X : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "x"]) (n.p ++ "tree" ++ n.t) .dontCare (treeB f) (.tcons A (.tcons B (.tcons X .tnil)))

/-- `p7F`. -/
def p7B : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(1 + a/(b+1)) (1 + a/(b+2)) ... (1 + a/(b+7)) = (p + a s)/p.") <|
  .let_ "b1" (.add64 (v# 0) (.f64 (wN 1))) <|
  .let_ "b2" (.add64 (v# 1) (.f64 (wN 2))) <|
  .let_ "b3" (.add64 (v# 2) (.f64 (wN 3))) <|
  .let_ "b4" (.add64 (v# 3) (.f64 (wN 4))) <|
  .let_ "b5" (.add64 (v# 4) (.f64 (wN 5))) <|
  .let_ "b6" (.add64 (v# 5) (.f64 (wN 6))) <|
  .let_ "b7" (.add64 (v# 6) (.f64 (wN 7))) <|
  .let_ "p23" (.mul64 (v# 5) (v# 4)) <|
  .let_ "s23" (.add64 (v# 9) (.add64 (v# 6) (v# 5))) <|
  .let_ "p45" (.mul64 (v# 5) (v# 4)) <|
  .let_ "s45" (.add64 (v# 11) (.add64 (v# 6) (v# 5))) <|
  .let_ "p67" (.mul64 (v# 5) (v# 4)) <|
  .let_ "s67" (.add64 (v# 13) (.add64 (v# 6) (v# 5))) <|
  .let_ "pa" (.mul64 (v# 12) (v# 5)) <|
  .let_ "sa" (.add64 (v# 6) (.mul64 (v# 5) (.add64 (v# 15) (v# 13)))) <|
  .let_ "pb" (.mul64 (v# 5) (v# 3)) <|
  .let_ "sb" (.add64 (.mul64 (v# 5) (.add64 (v# 4) (.mul64 (v# 17) (v# 3)))) (.mul64 (v# 6) (v# 3))) <|
  .tcons (.mul64 (v# 3) (v# 1)) (.tcons (.add64 (.mul64 (v# 2) (.add64 (v# 1) (.mul64 (v# 18) (v# 0)))) (.mul64 (v# 3) (v# 0))) .tnil)
def p7C (n : Nms) {Γ : List Ty} (A B : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) (n.p ++ "product") .dontCare (p7B) (.tcons A (.tcons B .tnil))

/-- `mrF`. -/
def mrB (n : Nms) : Exp [.f64, .f64] .f64 :=
  .note (.rem "log(Gamma(a+c)/(Gamma(c) Gamma(1+a)))/a, a < 2 and c >= 8: Stirling's formulas and a polynomial.") <|
  .let_ "v" (.div64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "u" (.div64 (.f64 (wN 1)) (.add64 (v# 2) (v# 1))) <|
  .note (.rem "la = log(1+h)/h, h = a/c.") <|
  .let_ "h" (.mul64 (v# 3) (v# 1)) <|
  .let_ "n" (.div64 (.f64 (wN 1)) (.add64 (.f64 (wN 2)) (v# 0))) <|
  .let_ "s" (.mul64 (v# 1) (v# 0)) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "la" (.mul64 (.add64 (v# 5) (v# 5)) (.add64 (.f64 (wN 1)) (.mul64 (v# 3) (estIR [(.succ (.succ (.succ .zero))), (.succ (.succ .zero)),
    (.succ .zero), .zero] (f64s wB))))) <|
  .note (.rem "cs: the difference of the series, over a.") <|
  .let_ "u2" (.mul64 (v# 8) (v# 8)) <|
  .let_ "d2" (.add64 (v# 0) (.mul64 (v# 10) (.add64 (v# 9) (v# 10)))) <|
  .let_ "d4" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 11) (.add64 (.mul64 (v# 1) (v# 10)) (.mul64 (v# 11) (v# 0))))) <|
  .let_ "d6" (.add64 (.mul64 (.mul64 (v# 2) (v# 2)) (v# 2)) (.mul64 (v# 12) (.add64 (.mul64 (.mul64 (v# 2) (v# 2)) (v# 11)) (.mul64 (v# 12)
    (v# 0))))) <|
  .let_ "cs" (.mul64 (.mul64 (v# 12) (v# 13)) (.sub64 (.add64 (.sub64 (.mul64 (v# 0) (.f64 w1680)) (.mul64 (v# 1) (.f64 w1260))) (.mul64 (v# 2)
    (.f64 w360))) (.f64 w12))) <|
  .note (.rem "lg = log(Gamma(1+a))/a.") <|
  .let_ "i" (.ite (.lt64 (v# 16) (.f64 (wN 1))) (.word 0#32) (.word 12#32)) <|
  .let_ "e" (.sub64 (.mul64 (.f64 (wN 2)) (v# 17)) (.ite (.lt64 (v# 17) (.f64 (wN 1))) (.f64 (wN 1)) (.f64 (wN 3)))) <|
  .let_ "e2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "e4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "e8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "lga" (estIR [(.succ (.succ (.succ .zero))), (.succ (.succ .zero)), (.succ .zero), .zero] ((List.range 12).map (lgtI (.succ (.succ (.succ
    (.succ .zero))))))) <|
  .add64 (lg0C n.b (v# 21)) (.sub64 (.add64 (.sub64 (v# 11) (.f64 (wN 1))) (.add64 (.mul64 (.mul64 (.sub64 (v# 22) (.f64 wHalf)) (v# 11)) (v# 20))
    (v# 6))) (v# 0))
def mrC (n : Nms) {Γ : List Ty} (A C : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["a", "c"]) (n.p ++ "lgamma") .dontCare (mrB n) (.tcons A (.tcons C .tnil))

/-- `kF`. -/
def kB (n : Nms) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "log(v (1 + r))/a - m, 1 + r = (1 + a/b) ... (1 + a/(b+7)) for b < 8 and 1 from there on; v + w = 1, the smaller of them exact.") <|
  .let_ "sb" (.lt64 (v# 2) (.f64 (wN 8))) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "s"]) (p7C n (v# 4) (v# 3)) <|
  .let_ "ib" (.div64 (.f64 (wN 1)) (v# 5)) <|
  .let_ "r" (.let_ "c" (.div64 (.mul64 (v# 7) (v# 1)) (v# 2)) (.ite (v# 4) (v# 0) (.f64 (wN 0)))) <|
  .let_ "va" (.mul64 (v# 6) (v# 8)) <|
  .let_ "vb" (.mul64 (v# 7) (v# 8)) <|
  .let_ "wa" (.mul64 (v# 7) (v# 10)) <|
  .let_ "wb" (.mul64 (v# 8) (v# 10)) <|
  .let_ "mi" (.ite (.lt64 (v# 10) (v# 9)) (v# 10) (v# 9)) <|
  .let_ "n2" (.let_ "c" (.lt64 (v# 11) (v# 10)) (.let_ "c" (.add64 (.sub64 (v# 5) (v# 13)) (v# 4)) (.let_ "c" (.sub64 (.sub64 (v# 15) (v# 3))
    (v# 4)) (.ite (v# 2) (v# 1) (v# 0))))) <|
  .let_ "nn" (.let_ "c" (.lt64 (v# 1) (.f64 w32nd)) (.let_ "c" (.sub64 (v# 6) (v# 3)) (.ite (v# 1) (v# 2) (v# 0)))) <|
  .let_ "nw" (.neg64 (v# 12)) <|
  .let_ "e" (.let_ "c" (.mul64 (v# 1) (v# 9)) (.ite (v# 13) (v# 0) (v# 1))) <|
  .let_ "h" (.add64 (v# 0) (.add64 (v# 9) (.mul64 (v# 0) (v# 9)))) <|
  .let_ "g" (.lt64 (absI (v# 0)) (.f64 wHalf)) <|
  .let_ "f1" (.add64 (.f64 (wN 1)) (v# 1)) <|
  .let_ "t1" (.let_ "c" (.add64 (.f64 (wN 1)) (.mul64 (v# 20) (v# 13))) (.ite (v# 17) (v# 0) (.f64 (wN 1)))) <|
  .let_ "c" (.let_ "c" (.add64 (v# 20) (.f64 (wN 8))) (.ite (v# 18) (v# 0) (v# 21))) <|
  .let_ "l1" (.let_ "c" (.mul64 (.mul64 (v# 20) (v# 1)) (.add64 (.f64 (wN 1)) (v# 14))) (.ite (v# 4) (v# 3) (v# 0))) <|
  .let_ "l2" (.let_ "c" (.sub64 (v# 5) (.sub64 (v# 3) (.f64 (wN 1)))) (.ite (v# 5) (v# 0) (.f64 (wN 0)))) <|
  .sub64 (.div64 (call2n n.b.lg ["h", "l"] (lgBody n.b) (v# 1) (v# 0)) (v# 24)) (mrC n (v# 24) (v# 2))
def kC (n : Nms) {Γ : List Ty} (A B V W : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["a", "b", "v", "w"]) (n.p ++ "log_p") .dontCare (kB n) (.tcons A (.tcons B (.tcons V (.tcons W
    .tnil))))

/-- `expsF`. -/
def exB : Exp [.f64] .f64 :=
  .note (.rem "e^t to about 2^-26, |t| < 700.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 0x3ff71547652b82fe)) (.f64 0x4338000000000000)) <|
  .let_ "r" (.sub64 (v# 1) (.mul64 (.sub64 (v# 0) (.f64 0x4338000000000000)) (.f64 wLn2))) <|
  .let_ "r2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "p" (.add64 (.add64 (.f64 (wEx.getD 0 0)) (.mul64 (.f64 (wEx.getD 1 0)) (v# 1))) (.mul64 (v# 0) (.add64 (.add64 (.f64 (wEx.getD 2 0))
    (.mul64 (.f64 (wEx.getD 3 0)) (v# 1))) (.mul64 (v# 0) (.add64 (.add64 (.f64 (wEx.getD 4 0)) (.mul64 (.f64 (wEx.getD 5 0)) (v# 1))) (.mul64
    (v# 0) (.f64 (wEx.getD 6 0)))))))) <|
  .mul64 (v# 0) (.ofBits64 (.shl (.iadd (.bits64 (.var (.succ (.succ (.succ .zero))))) (.word 1023#64)) 52))
def exC (n : Nms) {Γ : List Ty} (T : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["t"]) (n.p ++ "exp") .dontCare (exB) (.tcons T .tnil)

/-- `smU` and `smG`. -/
def smB (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a < 2: the step u = (log(p) - log(I))/slope and the slope, both in log(x/(1-x)); I = x^a (1 + g) e^(-a k').") <|
  .let_ "gg" (treeC n f (v# 4) (v# 3) (v# 2)) <|
  .let_ "k1" (.add64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "c" (.let_ "c" (.lt64 (.f64 wHalf) (v# 4)) (.let_ "c" (.sub64 (.sub64 (.f64 (wN 1)) (v# 4)) (v# 5)) (.ite (v# 1) (.f64 (wN 0)) (v# 0)))) <|
  .let_ "q" (.mul64 (v# 1) (exC n (.mul64 (.neg64 (v# 6)) (call2n n.b.lg ["h", "l"] (lgBody n.b) (v# 4) (v# 0))))) <|
  .let_ "u" (.sub64 (.sub64 (v# 4) (lg0C n.b (v# 6))) (.div64 (call2n n.b.lg ["h", "l"] (lgBody n.b) (v# 2) (.sub64 (v# 3) (.sub64 (v# 2) (.f64 (wN
    1))))) (v# 8))) <|
  .tcons (.mul64 (v# 0) (v# 1)) (.tcons (.div64 (v# 9) (v# 1)) .tnil)
def smC (n : Nms) (f : Bool) {Γ : List Ty} (A B X Y K : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["a", "b", "x", "y", "k"]) (n.p ++ "small" ++ n.t) .dontCare (smB n f) (.tcons A (.tcons
    B (.tcons X (.tcons Y (.tcons K .tnil)))))

end Mathri.Special.BetaincInv.F32
