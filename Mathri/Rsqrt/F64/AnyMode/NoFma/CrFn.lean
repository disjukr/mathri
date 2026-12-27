/-
The fast path of the binary64 `rsqrt_cr` in the directed modes, without FMA (`mathri_rsqrt_cr_any`): in the
caller's mode, on `y = x·4^-i` in `[1/2, 2)`, `p = √y·(1/y)` and its correction `tl` from two residuals of
26-bit halves (`Mathri.F64.hi26`), exact in every mode:

    sg = (sh² - y) + sl·(s + sh),  dl = (sh·ph - 1) + (sh·pl + sl·p),  tl = p·(sg·(t/2) - dl)

then the rounding test of `Mathri.F64.zivDD` with the width `p·2^-63`, and the exponent added to the word.
NaN where the test fails, or where `x` is not positive and normal.
-/
module

public import Mathri.F64.Hi26
public import Mathri.F64.ModeEnds
public import Mathri.Rsqrt.F64.Scale
public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Rsqrt.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Rsqrt.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of the width `2^-63` of the rounding test. -/
def wE63 : Nat := 0x3c00000000000000

/-- `p = s·t` in the mode `m`. -/
noncomputable def pM (m : Mode) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.sqrt y m)
    (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits wOne64 : Binary64) y m) m

/-- The correction of `pM` in the mode `m`. -/
noncomputable def tlM (m : Mode) (y : Binary64) : Binary64 :=
  let t := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits wOne64 : Binary64) y m
  let s := ExecFloat.Binary.sqrt y m
  let p := ExecFloat.Binary.mul s t m
  let sh := hi26 s
  let sl := ExecFloat.Binary.sub s sh m
  let ph := hi26 p
  let pl := ExecFloat.Binary.sub p ph m
  let sg := ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul sh sh m) y m)
    (ExecFloat.Binary.mul sl (ExecFloat.Binary.add s sh m) m) m
  let dl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul sh ph m)
      (ExecFloat.Binary.ofNatBits wOne64 : Binary64) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul sh pl m) (ExecFloat.Binary.mul sl p m) m) m
  ExecFloat.Binary.mul p
    (ExecFloat.Binary.sub
      (ExecFloat.Binary.mul sg
        (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wHalf : Binary64) t m) m) dl m) m

/-- `1/√x` rounded in the mode `m`, or NaN. -/
noncomputable def crF (m : Mode) (x : Binary64) : Binary64 :=
  let w := bits64 x
  let z := zivDDN m (ExecFloat.Binary.ofNatBits wE63) (pM m (yW w)) (tlM m (yW w))
  if nRange w ∧ bits64 z ≠ 0x7ff8000000000000#64 then addExp z (kW w)
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The NaN of an undecided run. -/
def nanIR {Γ : List Ty} : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)

/-- The program. -/
def crFn : Fn1D := ⟨"mathri_rsqrt_cr_any",
  -- w: [w, x]
  .let_ "w" (.bits64 (v# 0))
  -- y: [y, w, x]
  (.note (.rem "y = x*4^-i in [1/2, 2); k = -i in the exponent field, added to the result") <|
   .let_ "y" (.ofBits64 (.or (.and (v# 0) (.word 0x001fffffffffffff#64)) (.word 0x3fe0000000000000#64)))
  -- k: [k, y, w, x]
  (.let_ "k" (.isub (.word 0x1ff0000000000000#64) (.shr (.and (v# 1) (.word 0x7fe0000000000000#64)) 1))
  -- t: [t, k, y, w, x]
  (.note (.rem "1/sqrt(y) = sqrt(y)*(1/y): t = 1/y, s = sqrt(y), p = s*t, in the caller's mode") <|
   .let_ "t" (.div64 (.f64 wOne64) (v# 1))
  -- s: [s, t, k, y, w, x]
  (.let_ "s" (.sqrt64 (v# 2))
  -- p: [p, s, t, k, y, w, x]
  (.let_ "p" (.mul64 (v# 0) (v# 1))
  -- sh: [sh, p, s, t, k, y, w, x]
  (.note (.rem "s = sh + sl, p = ph + pl: the products with sh and ph are exact") <|
   .let_ "sh" (hi26IR (v# 1))
  -- sl: [sl, sh, p, s, t, k, y, w, x]
  (.let_ "sl" (.sub64 (v# 2) (v# 0))
  -- ph: [ph, sl, sh, p, s, t, k, y, w, x]
  (.let_ "ph" (hi26IR (v# 2))
  -- pl: [pl, ph, sl, sh, p, s, t, k, y, w, x]
  (.let_ "pl" (.sub64 (v# 3) (v# 0))
  -- sg: [sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  (.note (.rem "Correction tl = p*(sg*t/2 - dl), with sg = s^2 - y, dl = s*p - 1") <|
   .let_ "sg" (.add64 (.sub64 (.mul64 (v# 3) (v# 3)) (v# 8))
      (.mul64 (v# 2) (.add64 (v# 5) (v# 3))))
  -- dl: [dl, sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  (.let_ "dl" (.add64 (.sub64 (.mul64 (v# 4) (v# 2)) (.f64 wOne64))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 5))))
  -- tl: [tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  (.let_ "tl" (.mul64 (v# 6) (.sub64 (.mul64 (v# 1) (.mul64 (.f64 wHalf) (v# 8))) (v# 0)))
  -- h, l: [l, h, tl, …]
  (.let_ "h" (v# 7)
  (.let_ "l" (v# 1)
  -- z: [z, l, h, tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  (.let_ "z" (zivDDNIR wE63)
    (.ite (.ult (.isub (v# 15) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.ite (.eq (.bits64 (v# 0)) (.word 0x7ff8000000000000#64)) nanIR
        (.ofBits64 (.iadd (.bits64 (v# 0)) (v# 13))))
      nanIR))))))))))))))))⟩

end Mathri.Rsqrt.F64.AnyMode.NoFma
