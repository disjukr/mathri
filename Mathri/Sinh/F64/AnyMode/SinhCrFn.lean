/-
The binary64 `sinh` program of `Mathri.AltDir64` (`Mathri.Sinh.shaCR`), with FMA: a double-double
`h + l`, then the rounding test `Mathri.Expm1.zwF`. With `a = |x|`:

    a < 1/8     h + l = x + x·(s·q(s)), s = x², q ≈ (sinh x - x)/x³,
                width a·(s·1.25·2^-52 + 2^-101)
    a ≤ 22      (h, l) = `Mathri.Sinh.shaMidHL`,                      width (th + th2·D)·1.5·2^-61
    otherwise   (h, l) = (th, fl) of the kernel on a,                 width th·1.5·2^-61

The last two take the sign of `x` before the test and are scaled by `2^(ie - 1)`.
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhFn
public import Mathri.Sinh.F64.AnyMode.CoshCrFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (E64eWords acKer acKerIR acKerIR_evalM)
open Mathri.Expm1 (zwF zwIR)

/-- `1/3!`, `1/5!`, …, `1/11!`. -/
def wK3 : Nat := 0x3fc5555555555555
def wK5 : Nat := 0x3f81111111111111
def wK7 : Nat := 0x3f2a01a01a01a01a
def wK9 : Nat := 0x3ec71de3a556c734
def wK11 : Nat := 0x3e5ae64567f544e4
/-- `1.25·2^-52` and `2^-101`: the width of the small path is `a·(s·1.25·2^-52 + 2^-101)`. -/
def wShS : Nat := 0x3cb4000000000000
def wShF : Nat := 0x39a0000000000000

/-! ## The Lean model -/

/-- The small path: `(x, l, w)`. -/
noncomputable def shaCRSmall (m : Mode) (x a : Binary64) : Binary64 × Binary64 × Binary64 :=
  let s := ExecFloat.Binary.mul x x m
  let q := ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (ExecFloat.Binary.fma s
    (ExecFloat.Binary.fma s (d64 wK11) (d64 wK9) m) (d64 wK7) m) (d64 wK5) m) (d64 wK3) m
  (x, ExecFloat.Binary.mul x (ExecFloat.Binary.mul s q m) m,
    ExecFloat.Binary.mul a (ExecFloat.Binary.fma s (d64 wShS) (d64 wShF) m) m)

/-- `y` with the sign bit of `sg` xored in. -/
def shaSign (sg : BitVec 64) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ sg).toNat

/-- The test on `±(h, l)` with the width `c·1.5·2^-61`, scaled. -/
noncomputable def shaCREnd (m : Mode) (sg sb : BitVec 64) (c h l : Binary64) : Binary64 :=
  zwF m (shaSign sg h) (shaSign sg l) (ExecFloat.Binary.mul c (d64 wChW) m)
    (fun y => ExecFloat.Binary.mul y (chaTwo sb) m)

/-- The program in the mode `m`. -/
noncomputable def shaCR (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wAbsMask
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  if ax.toNat < wT3.toNat then
    let p := shaCRSmall m x a
    zwF m p.1 p.2.1 p.2.2 id
  else
    let sg := ux &&& 0x8000000000000000#64
    let k := acKer E m a
    if (d64 wT22 : Binary64) < a then shaCREnd m sg k.2.2 k.1 k.1 k.2.1
    else
      let k2 := acKer E m (-a)
      let hl := shaMidHL m k k2
      let N := ExecFloat.Binary.mul k2.1 (chaD k.2.2 k2.2.2) m
      shaCREnd m sg k.2.2 (ExecFloat.Binary.add k.1 N m) hl.1 hl.2

/-! ## The program -/

/-- `shaSign`. -/
def shaSignIR {Γ : List Ty} (y : Exp Γ .f64) (sg : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 y) sg)

/-- The scaling `y·2^(ie - 1)`. -/
def shaTwoIR {Γ : List Ty} (y : Exp Γ .f64) (sb : Exp Γ .u64) : Exp Γ .f64 :=
  .mul64 y (.ofBits64 (.iadd (.word wChH) (.shl (.shr sb 12) 52)))

/-- The program on `x` (variable 0). -/
def shaCRIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ux: [ux, x]
  .note (.rem "sinh x, every operation in the caller's rounding mode, or NaN. a = |x|.") <|
    .let_ "ux" (.bits64 (v# 0))
  -- ax: [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word wAbsMask))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word wT3))
    (.note (.rem "a < 1/8: sinh x = x + x*(s*q(s)) with s = x^2.") <|
      .let_ "s" (.mul64 (v# 3) (v# 3))
      (.let_ "h" (v# 4)
      (.let_ "l" (.mul64 (v# 5) (.mul64 (v# 1)
        (.fma64 (v# 1) (.fma64 (v# 1) (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wK11) (.f64 wK9))
          (.f64 wK7)) (.f64 wK5)) (.f64 wK3))))
      (.let_ "w" (.mul64 (v# 3) (.fma64 (v# 2) (.f64 wShS) (.f64 wShF)))
        (zwIR (v# 1))))))
  -- sg: [sg, a, ax, ux, x]
  (.let_ "sg" (.and (v# 2) (.word 0x8000000000000000#64))
  -- [sb, fl, th, sg, a, …]
  (.note (.rem "\nElse th + fl, scaled by 2^ie (in sb), approximates e^a: the kernel of exp.") <|
    .unpack (names := ["th", "fl", "sb"])
      (.let_ "a" (v# 1) (acKerIR E))
  (.ite (.lt64 (.f64 wT22) (v# 4))
    (.note (.rem "a > 22: e^-a is negligible, sinh a = e^a/2; with the sign of x.") <|
      .let_ "sh" (shaSignIR (v# 2) (v# 3))
      (.let_ "sl" (shaSignIR (v# 2) (v# 4))
      (.let_ "w" (.mul64 (v# 4) (.f64 wChW))
        (zwIR (shaTwoIR (v# 1) (v# 5))))))
  -- na: [na, sb, fl, th, sg, a, …]
  (.note (.rem "\nElse the kernel again, on -a, for e^-a.") <|
      .let_ "na" (.neg64 (v# 4))
  -- [sb2, fl2, th2, na, sb, fl, th, sg, …]
  (.unpack (names := ["th", "fl", "sb"]) (acKerIR E)
  -- D: [D, sb2, fl2, th2, na, sb, fl, th, sg, …]
  (.note (.rem "\nN = e^-a on the scale 2^ie of e^a, exact; then subtract it from e^a.") <|
    .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  -- N: [N, D, sb2, fl2, th2, na, sb, fl, th, sg, …]
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  -- h: [h, N, …]
  (.let_ "h" (.sub64 (v# 8) (v# 0))
  -- e: [e, h, N, …]
  (.let_ "e" (.sub64 (.sub64 (v# 9) (v# 0)) (v# 1))
  -- l: [l, e, h, N, …]
  (.let_ "l" (.add64 (.fma64 (.neg64 (v# 5)) (v# 3) (v# 9)) (v# 0))
  -- c: [c, l, e, h, N, D, sb2, fl2, th2, na, sb, fl, th, sg, …]
  (.let_ "c" (.add64 (v# 11) (v# 3))
  (.let_ "sh" (shaSignIR (v# 3) (v# 13))
  (.let_ "sl" (shaSignIR (v# 2) (v# 14))
  (.let_ "w" (.mul64 (v# 2) (.f64 wChW))
    (zwIR (shaTwoIR (v# 1) (v# 15))))))))))))))))))))

/-- The program, named `name`. -/
def shaCRFn (E : E64eWords) (name : String) : Fn1D := ⟨name, shaCRIR E⟩

theorem shaCRFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (shaCRFn E name).runM m x = shaCR E m x := by
  unfold shaCRFn shaCR shaCRSmall shaCREnd shaSign chaTwo shaMidHL chaD Fn1D.runM shaCRIR
    shaSignIR shaTwoIR zwIR zwF
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux,
    acKerIR_evalM, decide_eq_true_eq, altNaN64, id]

end Mathri.Sinh
