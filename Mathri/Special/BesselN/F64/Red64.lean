/-
The Payne–Hanek reduction of `sin` without FMA (`Mathri.NoFma.nfPHRIR`) with the product in 64-bit words.
-/
module

public import Mathri.Sin.F64.NoFma.FnIR

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.NoFma FloatLib.Floats

/-- `nfPHRIR` with 64-bit words. -/
def phRIR {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.u32, .f64, .f64]) :=
  .call (ps := [.u64]) (params := ["ax"]) "bessel_ph" .hot (
  .note (.rem "\nPayne-Hanek reduction. |x| = m*2^(e - 1075), and only a 192-bit window W of B = 2^1162/pi matters for x*128/pi mod 256: B shifted right by sft = 2046 - e.") <|
  .let_ "sft" (.isub (.word (0x7fe#64)) (.shr (v# 0) 52))
  (.let_ "q" (.trunc (.shr (v# 0) 5))
  (.let_ "r" (.and (v# 1) (.word (0x1f#64)))
  (.note (.rem "Seven 32-bit limbs of B from limb q = sft >> 5.") <|
  .let_ "b0" (.table "" d1PB (v# 1))
  (.let_ "b1" (.table "" d1PB (.iadd (v# 2) (.word (1#32))))
  (.let_ "b2" (.table "" d1PB (.iadd (v# 3) (.word (2#32))))
  (.let_ "b3" (.table "" d1PB (.iadd (v# 4) (.word (3#32))))
  (.let_ "b4" (.table "" d1PB (.iadd (v# 5) (.word (4#32))))
  (.let_ "b5" (.table "" d1PB (.iadd (v# 6) (.word (5#32))))
  (.let_ "b6" (.table "" d1PB (.iadd (v# 7) (.word (6#32))))
  (.note (.rem "The 64-bit words of W, three limbs of B shifted right by r = sft & 31.") <|
  .let_ "W0" (.or (.shrv (.or (.shl (v# 5) 32) (v# 6)) (v# 7)) (.shlv (.shl (v# 4) 32) (.isub (.word 32#64) (v# 7))))
  (.let_ "W1" (.or (.shrv (.or (.shl (v# 4) 32) (v# 5)) (v# 8)) (.shlv (.shl (v# 3) 32) (.isub (.word 32#64) (v# 8))))
  (.let_ "W2" (.or (.shrv (.or (.shl (v# 3) 32) (v# 4)) (v# 9)) (.shlv (.shl (v# 2) 32) (.isub (.word 32#64) (v# 9))))
  (.note (.rem "F = m*W mod 2^192, m the 53-bit significand.") <|
  .let_ "m" (.iadd (.and (v# 13) (.word (0xfffffffffffff#64))) (.word (0x10000000000000#64)))
  (.let_ "l1" (.imul (v# 0) (v# 2))
  (.let_ "P0" (.imul (v# 1) (v# 4))
  (.let_ "P1" (.iadd (v# 1) (.umulhi (v# 2) (v# 5)))
  (.let_ "P2" (.iadd (.iadd (.imul (v# 3) (v# 4)) (.umulhi (v# 3) (v# 5))) (.ite (.ult (v# 0) (v# 2)) (.word 1#64) (.word 0#64)))
  (.note (.rem "\nG = F + 2^183 rounds to the nearest multiple of pi/128: the index is G >> 184, and G mod 2^184, cut into n2, n1, n0 of 53, 52 and 52 bits, is the fraction.") <|
  .let_ "G2" (.iadd (v# 0) (.word (0x80000000000000#64)))
  (.let_ "n2" (.shr (.shl (v# 0) 8) 11)
  (.let_ "n1" (.iadd (.shl (.and (v# 1) (.word (0x7#64))) 49) (.shr (v# 3) 15))
  (.let_ "n0" (.iadd (.shl (.and (v# 4) (.word (0x7fff#64))) 37) (.shr (v# 5) 27))
  (.note (.rem "\nIn floating point: f = n2/2^53 - 1/2 + n1/2^105 + n0/2^157, in [-1/2, 1/2), as sv + lo.") <|
  .let_ "v2" (.add64 (.mul64 (.cvt64 (v# 2)) (.f64 wT53)) (.f64 wNH))
  (.let_ "v1" (.mul64 (.cvt64 (v# 2)) (.f64 wT105))
  (.let_ "v0" (.mul64 (.cvt64 (v# 2)) (.f64 wT157))
  (.let_ "sv" (.add64 (v# 2) (v# 1))
  (.let_ "lo" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  (.note (.rem "rh + rl = (sv + lo)*pi/128 without FMA: pi/128 = Q1 + Q2, Q1 short so that svh*Q1 is exact.") <|
  .let_ "svh" (.ofBits64 (.shl (.shr (.bits64 (v# 1)) 26) 26))
  (.let_ "a" (.mul64 (v# 0) (.f64 wQ1))
  (.let_ "b" (.add64 (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wQ1)) (.mul64 (v# 3) (.f64 wQ2)))
  (.let_ "i" (.trunc (.shr (v# 11) 56))
  (.let_ "rh" (.add64 (v# 2) (v# 1))
  (.let_ "rl" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.mul64 (v# 5) (.f64 wQ1)))
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))))))))))))))))))))))))))))))
    (.tcons (v# 0) .tnil)

end Mathri.Special.BesselN.F64
