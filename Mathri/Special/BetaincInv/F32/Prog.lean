/-
The program of `betainc_reg_invf` and `betaincc_reg_invf` for arguments in the domain (docs/betainc_reg_inv.md), in blocks that share the scope of `coreB`.
-/
module

public import Mathri.Special.BetaincInv.F32.IrC
public import Mathri.Special.BetaincInv.F32.IrT
public import Mathri.Special.BetaincInv.F32.HotF

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32


def stU (n : Nms) : Exp [.f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64] (.tup [.bool, .f64, .f64, .f64, .f64, .f64, .bool]) :=
  .note (.rem "a >= 2 and b >= 8, the upper tail or for a >= 8 the smaller one: x = (a + d)/(a+b).") <|
  .let_ "d0" (dsC n (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .let_ "d1" (.ite (.lt64 (absI (v# 0)) (.f64 0x3c30000000000000)) (.f64 (wN 0)) (v# 0)) <|
  .let_ "nd" (.neg64 (v# 0)) <|
  .let_ "d" (.ite (.lt64 (v# 5) (v# 4)) (v# 0) (v# 1)) <|
  .let_ "x" (.div64 (.add64 (v# 8) (v# 0)) (v# 4)) <|
  .let_ "y" (.div64 (.add64 (v# 8) (.neg64 (v# 1))) (v# 5)) <|
  .let_ "s" (.div64 (.add64 (.mul64 (.f64 (wN 2)) (.mul64 (v# 10) (v# 9))) (.mul64 (v# 2) (.sub64 (v# 9) (v# 10)))) (v# 6)) <|
  .let_ "ad" (absI (v# 3)) <|
  .tcons (.eq (.and (.xor (bwI (.lt64 (v# 12) (.f64 (wN 8)))) (.word 1#32)) (.and (bwI (.lt64 (.mul64 (.f64 BetaincReg.F32.w3) (v# 0)) (v# 1)))
    (bwI (.lt64 (v# 0) (v# 11))))) (.word 1#32)) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 4) (.tcons (v# 1) (.tcons (.f64 (wN 0)) (.tcons (.bconst
    false) .tnil))))))

def stL (n : Nms) : Exp [.f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64] (.tup [.bool, .f64, .f64, .f64, .f64, .f64, .bool]) :=
  .note (.rem "Else from the logarithm of p or q, of the variable of a or with uk of b.") <|
  .let_ "uk" (.eq (.or (.and (bwI (.lt64 (v# 4) (.f64 (wN 2)))) (.and (bwI (.lt64 (v# 3) (.f64 (wN 2)))) (bwI (.lt64 (.mul64 (.mul64 (v# 1) (v# 3))
    (.add64 (.f64 (wN 1)) (.mul64 (v# 3) (.add64 (.f64 0x3fc3333333333333) (.mul64 (.f64 0x3fd3333333333333) (v# 3)))))) (.mul64 (.mul64 (v# 2)
    (v# 4)) (.add64 (.f64 (wN 1)) (.mul64 (v# 4) (.add64 (.f64 0x3fc3333333333333) (.mul64 (.f64 0x3fd3333333333333) (v# 4)))))))))) (.and (.xor
    (bwI (.lt64 (v# 4) (.f64 (wN 2)))) (.word 1#32)) (bwI (.lt64 (v# 1) (.f64 0x3fdae147ae147ae1))))) (.word 1#32)) <|
  .let_ "a1" (.ite (v# 0) (v# 4) (v# 5)) <|
  .let_ "b1" (.ite (v# 1) (v# 6) (v# 5)) <|
  .let_ "v" (.ite (v# 2) (v# 4) (v# 5)) <|
  .let_ "w" (.ite (v# 3) (v# 6) (v# 5)) <|
  .let_ "k0" (.ite (.lt64 (v# 3) (.f64 (wN 2))) (kC n (v# 3) (v# 2) (v# 1) (v# 0)) (k1C n (v# 3) (v# 2) (v# 1))) <|
  .unpack (ts := [.f64, .f64]) (names := ["x", "y"]) (xsC n (v# 10) (v# 9) (v# 7) (v# 6) (v# 0) (v# 5)) <|
  .tcons (.bconst false) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.f64 (wN 0)) (.tcons (.f64 (wN 0)) (.tcons (v# 2) (.tcons (v# 7) .tnil))))))

def ubT (n : Nms) (f : Bool) : Exp [.bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64] (.tup
  [.bool, .bool, .bool, .bool, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "The uniform form at the start itself.") <|
  .let_ "rt" (ge0I (v# 3)) <|
  .let_ "nd" (.neg64 (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["u", "g"]) (unC n f (v# 13) (v# 12) (v# 5) (v# 4) (.ite (v# 1) (v# 10) (v# 11))) <|
  .tcons (.eq (.xor (bwI (v# 3)) (bwI (v# 16))) (.word 1#32)) (.tcons (.bconst false) (.tcons (.bconst false) (.tcons (.bconst true) (.tcons (.ite
    (v# 3) (v# 8) (v# 9)) (.tcons (.ite (v# 3) (v# 9) (v# 8)) (.tcons (.ite (v# 3) (v# 2) (v# 7)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))

def zbT (n : Nms) (f : Bool) : Exp [.bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64] (.tup
  [.bool, .bool, .bool, .bool, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "The smaller one z of x and y as a binary32, and the small form or the fraction there; tiny: the root is below 2^-149, z there.") <|
  .let_ "big" (.lt64 (.f64 wHalf) (v# 5)) <|
  .let_ "z0" (.ext (.rnd (.ite (v# 0) (v# 5) (v# 6)))) <|
  .let_ "z" (.ite (.lt64 (.f64 w149) (v# 0)) (v# 0) (.f64 w149)) <|
  .let_ "y1" (.sub64 (.f64 (wN 1)) (v# 0)) <|
  .let_ "a1" (.ite (v# 3) (v# 14) (v# 15)) <|
  .let_ "b1" (.ite (v# 4) (v# 16) (v# 15)) <|
  .let_ "d1" (call3 n.b.lam ["a", "b", "x"] lamBody (v# 1) (v# 0) (v# 3) .hot) <|
  .let_ "up" (sideC n (v# 2) (v# 1) (v# 4) (v# 3) (v# 14) (v# 0)) <|
  .let_ "s1" (.add64 (.mul64 (v# 5) (v# 2)) (.sub64 (v# 3) (.mul64 (v# 5) (v# 3)))) <|
  .let_ "ok" (.eq (.and (.xor (bwI (.lt64 (.f64 wHalf) (v# 6))) (.word 1#32)) (.or (bwI (.lt64 (v# 20) (.f64 (wN 8)))) (bwI (.lt64 (v# 0) (.mul64
    (.f64 BetaincReg.F32.w3) (absI (v# 2))))))) (.word 1#32)) <|
  .let_ "rt" (.eq (.xor (bwI (v# 9)) (bwI (v# 2))) (.word 1#32)) <|
  .let_ "a2" (.ite (v# 0) (v# 21) (v# 22)) <|
  .let_ "b2" (.ite (v# 1) (v# 23) (v# 22)) <|
  .let_ "v" (.ite (v# 2) (v# 21) (v# 22)) <|
  .let_ "w" (.ite (v# 3) (v# 23) (v# 22)) <|
  .let_ "zx" (.ite (v# 7) (v# 11) (v# 12)) <|
  .let_ "wx" (.ite (v# 8) (v# 13) (v# 12)) <|
  .let_ "nd" (.neg64 (v# 10)) <|
  .let_ "d2" (.ite (v# 10) (v# 0) (v# 11)) <|
  .unpack (ts := [.f64, .f64]) (names := ["u", "g"]) (.ite (.lt64 (v# 7) (.f64 (wN 2))) (smC n f (v# 7) (v# 6) (v# 3) (v# 2) (.ite (.eq (.xor (bwI
    (v# 8)) (bwI (v# 19))) (.word 1#32)) (kC n (v# 7) (v# 6) (v# 5) (v# 4)) (v# 20))) (farC n f (v# 7) (v# 6) (v# 3) (v# 2) (v# 0) (v# 26) (v# 5)))
    <|
  .let_ "nu" (.neg64 (v# 1)) <|
  .let_ "tiny" (.eq (.and (bwI (v# 12)) (.and (.xor (bwI (.lt64 (.f64 w149) (v# 19))) (.word 1#32)) (bwI (.lt64 (.ite (v# 14) (v# 0) (v# 2)) (.f64
    wm20))))) (.word 1#32)) <|
  .tcons (.eq (.xor (bwI (v# 12)) (bwI (v# 35))) (.word 1#32)) (.tcons (v# 15) (.tcons (v# 0) (.tcons (v# 13) (.tcons (v# 7) (.tcons (v# 6) (.tcons
    (v# 4) (.tcons (v# 3) (.tcons (v# 2) .tnil))))))))

/-- `finF`. -/
def fin (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .bool, .bool, .bool, .bool, .bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64,
  .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64] .f32 :=
  .note (.rem "The step d1 in log(x/(1-x)) from u, by the derivatives of log(I): g, h and with m = (a+b) z w polynomials in them; two terms of its") <|
  .note (.rem "series, then a Newton step on the Taylor polynomial of order 5. f is its residual.") <|
  .let_ "h" (.sub64 (.neg64 (v# 2)) (v# 0)) <|
  .let_ "m" (.mul64 (.mul64 (v# 17) (v# 5)) (v# 4)) <|
  .let_ "sg" (.sub64 (v# 5) (v# 6)) <|
  .let_ "gh" (.mul64 (v# 3) (v# 2)) <|
  .let_ "h2" (.mul64 (v# 3) (v# 3)) <|
  .let_ "g2" (.mul64 (v# 5) (v# 5)) <|
  .let_ "r3" (.sub64 (.sub64 (v# 1) (v# 4)) (v# 2)) <|
  .let_ "h1" (.sub64 (.neg64 (v# 5)) (v# 3)) <|
  .let_ "r4" (.add64 (.sub64 (.sub64 (.mul64 (.mul64 (.f64 St.k2) (v# 7)) (v# 0)) (.mul64 (v# 6) (v# 5))) (.mul64 (v# 8) (.add64 (v# 3) (v# 0))))
    (.mul64 (v# 7) (v# 1))) <|
  .let_ "r5" (.add64 (.add64 (.add64 (.sub64 (.add64 (.mul64 (.mul64 (.neg64 (v# 3)) (v# 9)) (v# 8)) (.mul64 (.mul64 (.f64 St.k11) (v# 3)) (v# 4)))
    (.mul64 (v# 3) (v# 7))) (.sub64 (.mul64 (.mul64 (v# 9) (v# 7)) (.add64 (.mul64 (.f64 St.k13) (v# 8)) (v# 6))) (.mul64 (.mul64 (.mul64 (.f64
    St.k11) (v# 9)) (v# 4)) (v# 8)))) (.sub64 (.mul64 (v# 4) (v# 4)) (.mul64 (.mul64 (.f64 St.k6) (v# 4)) (v# 7)))) (.sub64 (.mul64 (v# 7) (.add64
    (.mul64 (.f64 St.k3) (v# 7)) (.f64 St.kH))) (.mul64 (.mul64 (v# 7) (v# 6)) (.add64 (.mul64 (.f64 St.k4) (v# 8)) (.mul64 (.f64 St.k15)
    (v# 6)))))) <|
  .let_ "a2" (.mul64 (v# 9) (.f64 St.kH)) <|
  .let_ "a3" (.mul64 (v# 4) (.f64 St.i6)) <|
  .let_ "d1" (.add64 (v# 13) (.mul64 (.mul64 (v# 13) (v# 13)) (.add64 (.neg64 (v# 1)) (.mul64 (.sub64 (.mul64 (.f64 St.k2) (.mul64 (v# 1) (v# 1)))
    (v# 0)) (v# 13))))) <|
  .let_ "e2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "f" (.add64 (.sub64 (v# 1) (v# 15)) (.mul64 (v# 0) (.add64 (.add64 (v# 3) (.mul64 (v# 2) (v# 1))) (.mul64 (v# 0) (.add64 (.mul64 (v# 5)
    (.f64 St.i24)) (.mul64 (.mul64 (v# 4) (.f64 St.i120)) (v# 1))))))) <|
  .let_ "xw" (.mul64 (v# 2) (.add64 (v# 14) (.mul64 (.mul64 (v# 3) (.f64 St.k3)) (v# 2)))) <|
  .let_ "dl" (.sub64 (v# 3) (.mul64 (v# 1) (.add64 (.sub64 (.f64 St.k1) (v# 0)) (.mul64 (v# 0) (v# 0))))) <|
  .note (.rem "The check: with these the root is within 2^-26 or so of the step (docs/betainc_reg_inv.md).") <|
  .let_ "eg" (.div64 (.f64 St.e16) (v# 17)) <|
  .let_ "dt" (.add64 (.mul64 (absI (v# 1)) (.f64 St.kDD)) (.ite (.lt64 (v# 0) (.f64 St.e20)) (v# 0) (.f64 St.e20))) <|
  .let_ "au" (absI (v# 20)) <|
  .let_ "ah" (absI (v# 19)) <|
  .let_ "gd" (.mul64 (v# 21) (v# 2)) <|
  .let_ "hd" (.mul64 (v# 1) (v# 3)) <|
  .let_ "md" (.mul64 (v# 21) (.mul64 (v# 4) (v# 4))) <|
  .let_ "c0" (.eq (.and (.and (bwI (.lt64 (v# 4) (.f64 St.z4))) (bwI (.lt64 (.mul64 (v# 4) (v# 24)) (.f64 St.z2)))) (.and (bwI (.lt64 (.mul64
    (v# 4) (v# 3)) (.f64 St.z3))) (bwI (.lt64 (.mul64 (.mul64 (v# 4) (v# 4)) (v# 22)) (.f64 St.z8))))) (.word 1#32)) <|
  .let_ "c1" (.eq (.and (.and (bwI (.lt64 (v# 6) (.f64 St.a1))) (bwI (.lt64 (v# 3) (.f64 St.a1)))) (.and (bwI (.lt64 (v# 2) (.f64 St.a3))) (bwI
    (.lt64 (v# 1) (.f64 St.a4))))) (.word 1#32)) <|
  .let_ "c2" (.eq (.and (.and (bwI (.lt64 (v# 7) (.f64 St.b1))) (bwI (.lt64 (v# 4) (.f64 St.b2)))) (.and (bwI (.lt64 (v# 3) (.f64 St.b3))) (bwI
    (.lt64 (v# 2) (.f64 St.b4))))) (.word 1#32)) <|
  .ite (.expect (.eq (.or (bwI (v# 33)) (.and (bwI (v# 32)) (.and (bwI (v# 2)) (.and (.or (bwI (v# 1)) (bwI (v# 0))) (bwI (.lt64 (absI (v# 12))
    (.mul64 (.f64 St.e12) (v# 8)))))))) (.word 1#32)) true)
    (.let_ "tn" (.ite (.eq (.xor (bwI (v# 35)) (bwI (v# 34))) (.word 1#32)) (.f64 (wN 1)) (.f64 (wN 0))) <|
    .let_ "e1" (.mul64 (v# 11) (v# 11)) <|
    .let_ "em" (.add64 (v# 12) (.mul64 (v# 0) (.add64 (.add64 (.f64 Em.eH) (.mul64 (v# 12) (.f64 Em.e6))) (.mul64 (v# 0) (.add64 (.f64 Em.e24)
      (.mul64 (v# 12) (.f64 Em.e120))))))) <|
    .let_ "n" (.let_ "c" (.mul64 (v# 34) (.add64 (.f64 (wN 1)) (v# 0))) (.ite (v# 39) (v# 34) (v# 0))) <|
    .let_ "o" (.div64 (v# 0) (.add64 (.f64 (wN 1)) (.mul64 (v# 35) (v# 1)))) <|
    .rnd (.ite (v# 38) (v# 4) (v# 0)))
    (coldC n f (v# 52) (v# 51) (v# 50) (v# 49))

/-- From the start on. -/
def restB (n : Nms) (f : Bool) : Exp [.bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64,
  .f64] .f32 :=
  .unpack (ts := [.bool, .bool, .bool, .bool, .f64, .f64, .f64, .f64, .f64]) (names := ["rt", "up", "tiny", "ok", "z", "w", "d", "u", "g"]) (.ite
    (v# 6) (ubT n f) (zbT n f)) <|
  fin n f

/-- The program for finite `a, b > 0` and `p + q = 1`, one of them exact. -/
def coreB (n : Nms) (f : Bool) : Exp [.f64, .f64, .f64, .f64] .f32 :=
  .note (.rem "x with I_x(a, b) = p = 1 - q. By symmetry a <= b.") <|
  .let_ "sw" (.lt64 (v# 2) (v# 3)) <|
  .let_ "a" (.ite (v# 0) (v# 3) (v# 4)) <|
  .let_ "b" (.ite (v# 1) (v# 5) (v# 4)) <|
  .let_ "p" (.ite (v# 2) (v# 3) (v# 4)) <|
  .let_ "q" (.ite (v# 3) (v# 5) (v# 4)) <|
  .let_ "r" (.add64 (v# 3) (v# 2)) <|
  .unpack (ts := [.bool, .f64, .f64, .f64, .f64, .f64, .bool]) (names := ["un1", "x", "y", "dd", "s", "k0", "uk"]) (.ite (.eq (.and (.xor (bwI
    (.lt64 (v# 4) (.f64 (wN 2)))) (.word 1#32)) (.and (.xor (bwI (.lt64 (v# 3) (.f64 (wN 8)))) (.word 1#32)) (.or (.xor (bwI (.lt64 (v# 4) (.f64
    (wN 8)))) (.word 1#32)) (bwI (.lt64 (v# 1) (v# 2)))))) (.word 1#32)) (stU n) (stL n)) <|
  restB n f
def coreC (n : Nms) (f : Bool) {Γ : List Ty} (a0' b0' p0' q0' : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["a0", "b0", "p0", "q0"]) (n.p ++ "kernel" ++ n.t) .dontCare (coreB n f) (.tcons a0' (.tcons
    b0' (.tcons p0' (.tcons q0' .tnil))))

end Mathri.Special.BetaincInv.F32
