/-
The faithful binary64 `erfc` without FMA in the caller's mode on every finite input (docs/erfc.md), the
program of `mathri_erfc_pN` outside round-to-nearest. On `ax` the word of `|x|`:

    |x| < 2^-54:        1 - t,   t = 0 at 0, else 2^-1022 with the sign of x
    2^-54 ≤ |x| < 26:   `Mathri.Erfc.c64IR` of the directed modes
    26 ≤ x < 27.25:     the big path on x; where r·2^-K is subnormal, its nearest multiple of 2^-1074, in
                        integers
    27.25 ≤ x:          2^-1022·2^-1022
    x ≤ -26:            2 - 2^-1022
-/
module

public import Mathri.Erfc.F64.Fn
public import Mathri.Erfc.F64.Data
public import Mathri.Erf.F64.P0.Spec
public import Mathri.Erfc.F64.P0.Spec
public import Mathri.F64.TinyStep
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (e64FinIR e64Fin e64FinIR_evalM)
open Mathri.Exp10m1 (hornerIR hornerIR_evalM)

/-- The word of `2^-54`, and that of `2^-422 = 2^600·2^-1022`. -/
def ntLo : ℕ := 0x3c90000000000000
def ntSub : ℕ := 0x2590000000000000

/-! ## The models -/

/-- The integer nearest to `q·2^474`, from the word of `q` in `[2^-512, 2^-422)`. -/
def ntW (qb : BitVec 64) : BitVec 64 :=
  let sig := (qb &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
  let s := 601#64 - (qb >>> 52)
  (sig >>> (s.toNat % 64)) + ((sig >>> ((s - 1#64).toNat % 64)) &&& 1#64)

/-- `q·2^-600` for `q = r·2^(600-K)`: exact where normal, else rounded to the nearest, in integers, with the
underflow of a tiny product. -/
noncomputable def ntFin (m : Mode) (q : Binary64) : Binary64 :=
  if (bits64 q).toNat < ntSub then
    add64M m (ExecFloat.Binary.ofNatBits (ntW (bits64 q)).toNat)
      (mul64M m (f64w 0) (mul64M m (f64w 0x0010000000000000) (f64w 0x0010000000000000)))
  else mul64M m q (f64w wM600)

/-- The big path on `x` in `[26, 27.25)`. -/
noncomputable def ntSubM (m : Mode) (x : Binary64) : Binary64 :=
  let B := c64BigM m Mathri.Erfc.F64.Data.words x (absW x)
  ntFin m (mul64M m (e64Fin true m B.2.1 B.2.2) (f64w ((1623#64 - (B.1 >>> 8)) <<< 52).toNat))

/-- `0` at `0`, else `2^-1022` with the sign of `x`. -/
def ntT (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if absW x = 0#64 then 0#64
    else (bits64 x &&& 0x8000000000000000#64) ||| 0x0010000000000000#64).toNat

/-- The program. -/
noncomputable def ntM (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < ntLo then sub64M m (f64w wOne64) (ntT x)
  else if (absW x).toNat < wAlt then c64F true m Erf.F64.Data.words Mathri.Erfc.F64.Data.words x
  else if (bits64 x).toNat < 0x8000000000000000 then
    if (absW x).toNat < wZero then ntSubM m x
    else mul64M m (f64w 0x0010000000000000) (f64w 0x0010000000000000)
  else sub64M m (f64w wTwo) (f64w 0x0010000000000000)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `ntFin`, on `[q, …]`. -/
def ntFinIR : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "q*2^-600 is the result: exact if normal. Else it is rounded to the nearest multiple of\n2^-1074 in integers (rounding the product in a directed mode may not be faithful).") <|
  .let_ "qb" (.bits64 (v# 0)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 ntSub)))
    (.let_ "sig" (.or (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64)) <|
     .let_ "s" (.isub (.word 601#64) (.shr (v# 1) 52)) <|
     .let_ "n" (.iadd (.shrv (v# 1) (v# 0)) (.and (.shrv (v# 1) (.isub (v# 0) (.word 1#64))) (.word 1#64))) <|
     .note (.rem "t*t raises underflow and inexact.") <|
     .let_ "t" (.opq64 (.f64 0x0010000000000000)) <|
     .add64 (.ofBits64 (v# 1)) (.mul64 (.f64 0) (.mul64 (v# 0) (v# 0))))
    (.mul64 (v# 1) (.f64 wM600))

/-- The big path up to its last step, on `[ax, ux, x]`. -/
def ntSubIR (W : C64Words) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "erfc(x) for 26 <= x < 27.25: the big path of erfc_p0; see erfc_p0_any.") <|
  .let_ "xh" (NoFma.hiIR (v# 2) 27) <|
  .let_ "xl" (.sub64 (v# 3) (v# 0)) <|
  .let_ "Xh" (.mul64 (v# 1) (v# 1)) <|
  .let_ "Xl" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  .let_ "sh" (.add64 (.mul64 (v# 1) (.f64 wInv)) (.f64 wSH)) <|
  .let_ "kf" (.sub64 (v# 0) (.f64 wSH)) <|
  .let_ "n" (.and (.bits64 (v# 1)) (.word 0x7ffffffffffff#64)) <|
  .let_ "z" (.sub64 (.add64 (.sub64 (.mul64 (v# 1) (.f64 wL1)) (v# 4)) (.mul64 (v# 1) (.f64 wL2)))
    (v# 3)) <|
  .let_ "w" (.add64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0)) (hornerIR (v# 0) expCs))) <|
  .let_ "j" (.trunc (.and (v# 2) (.word 255#64))) <|
  .let_ "th" (.ofBits64 (.table "" W.H (v# 0))) <|
  .let_ "tl" (.ofBits64 (.table "" W.L (v# 1))) <|
  .let_ "u" (.add64 (.mul64 (v# 1) (v# 3)) (.mul64 (v# 0) (.add64 (.f64 wOne64) (v# 3)))) <|
  .unpack (names := ["Ph", "Pl"]) (.let_ "ax" (v# 13) (c64CellIR W)) <|
  .let_ "P1" (NoFma.hiIR (v# 1) 26) <|
  .let_ "A" (.mul64 (v# 5) (v# 0)) <|
  .let_ "B" (.mul64 (v# 6) (.sub64 (v# 3) (v# 1))) <|
  .let_ "S" (.add64 (v# 1) (v# 0)) <|
  .let_ "L" (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.add64 (.mul64 (v# 8) (v# 4)) (.mul64 (v# 6) (.add64 (v# 5) (v# 4))))) <|
  .let_ "K" (.shr (v# 13) 8) <|
  .let_ "scale" (.ofBits64 (.shl (.isub (.word 1623#64) (v# 0)) 52)) <|
  .let_ "q" (.mul64 (.let_ "s" (v# 3) (.let_ "l" (v# 3) (e64FinIR true))) (v# 0)) <|
  ntFinIR

end

/-- The program from `|x| = 26` up. -/
def ntIR (W : C64Words) : Exp [.f64] .f64 :=
  .note (.rem "erfc(x) faithfully in the caller's mode, x finite, |x| >= 26. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 1) (.word 0x8000000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZero)))
      (.call (ps := [.f64]) (params := ["x"]) "erfc_nf_sub" .dontCare
        (.let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
          ntSubIR W)
        (.tcons (v# 2) .tnil))
      (.note (.rem "x >= 27.25: 0, or the least number, with underflow.") <|
        .let_ "t" (.opq64 (.f64 0x0010000000000000)) (.mul64 (v# 0) (v# 0))))
    (.note (.rem "x <= -26: 2, or the number below it.") <|
      .let_ "t" (.opq64 (.f64 0x0010000000000000)) (.sub64 (.f64 wTwo) (v# 0)))

/-- The program of `mathri_erfc_p0` and `mathri_erfc_p5` outside round-to-nearest, from `|x| = 26` up. -/
def ntFn (name : String) : Fn1D := ⟨name, ntIR Mathri.Erfc.F64.Data.words⟩

end Mathri.Erfc
