/-
The binary64 `cosh` program of `Mathri.AltDir64` (`Mathri.Sinh.chaCR`), with FMA: the double-doubles
of `Mathri.Sinh.chaF` with the rounding test `Mathri.Expm1.zwF` instead of the faithful ending.
With `a = |x|`:

    a < 2^-11   h + l = 1 + a²·fma(a², C24, 1/2),        width a²·2^-49 + 2^-100
    a ≤ 22      (h, l) = `Mathri.Sinh.chaMidHL`,         width h·1.5·2^-61
    otherwise   (h, l) = (th, fl) of the kernel on a,     width h·1.5·2^-61

The results of the last two are scaled by `2^ie` (the word) and by `1/2`.
-/
module

public import Mathri.Sinh.F64.AnyMode.Fn
public import Mathri.Expm1.F64.AnyMode.Ends

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (E64eWords acKer acKerIR acKerIR_evalM)
open Mathri.Expm1 (zwF zwIR)

/-- `1.5·2^-61`: the width of the kernel paths, relative to `h`. -/
def wChW : Nat := 0x3c28000000000000
/-- `2^-49` and `2^-100`: the width of the small path is `a²·2^-49 + 2^-100`. -/
def wChS : Nat := 0x3ce0000000000000
def wChF : Nat := 0x39b0000000000000

/-! ## The Lean model -/

/-- The small path: `(1, l, w)`. -/
noncomputable def chaCRSmall (m : Mode) (a : Binary64) : Binary64 × Binary64 × Binary64 :=
  let a2 := ExecFloat.Binary.mul a a m
  (d64 wOneC,
    ExecFloat.Binary.mul a2 (ExecFloat.Binary.fma a2 (d64 wC24) (d64 wHalfC) m) m,
    ExecFloat.Binary.fma a2 (d64 wChS) (d64 wChF) m)

/-- `1/2`'s word, to which `ie·2^52` is added for `2^(ie - 1)`. -/
def wChH : BitVec 64 := 0x3fe0000000000000#64

/-- `2^(ie - 1)` from the word of the kernel on `a`. -/
noncomputable def chaTwo (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (wChH + ((sb >>> 12) <<< 52)).toNat

/-- The test on `(h, l)` of a kernel path, with its width, scaled. -/
noncomputable def chaCREnd (m : Mode) (sb : BitVec 64) (h l : Binary64) : Binary64 :=
  zwF m h l (ExecFloat.Binary.mul h (d64 wChW) m) (fun y => ExecFloat.Binary.mul y (chaTwo sb) m)

/-- The program in the mode `m`. -/
noncomputable def chaCR (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  if ax.toNat < wT11.toNat then
    let p := chaCRSmall m a
    zwF m p.1 p.2.1 p.2.2 id
  else
    let k := acKer E m a
    if (d64 wT22 : Binary64) < a then chaCREnd m k.2.2 k.1 k.2.1
    else
      let k2 := acKer E m (-a)
      let hl := chaMidHL m k k2
      chaCREnd m k.2.2 hl.1 hl.2

/-! ## The program -/

/-- `chaCREnd` on `h` and `l` (`l` over `h`), `sb` the word of the kernel on `a`. -/
def chaCREndIR {Γ : List Ty} (h : Exp Γ .f64) (l : Exp (.f64 :: Γ) .f64)
    (sb : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .u64) : Exp Γ .f64 :=
  .let_ "h" h <| .let_ "l" l <|
  .let_ "w" (.mul64 (v# 1) (.f64 wChW)) <|
    zwIR (.mul64 (v# 1) (.ofBits64 (.iadd (.word wChH) (.shl (.shr sb 12) 52))))

/-- The program on `x` (variable 0). -/
def chaCRIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ax: [ax, x]
  .note (.rem "cosh x on a = |x|, every operation in the caller's rounding mode, or NaN.") <|
    .let_ "ax" (.and (.bits64 (v# 0)) (.word wAbsMask))
  -- a: [a, ax, x]
  (.let_ "a" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word wT11))
    (.note (.rem "a < 2^-11: cosh a = 1 + a^2*(1/2 + a^2/24).") <|
      .let_ "a2" (.mul64 (v# 0) (v# 0))
      (.let_ "h" (.f64 wOneC)
      (.let_ "l" (.mul64 (v# 1) (.fma64 (v# 1) (.f64 wC24) (.f64 wHalfC)))
      (.let_ "w" (.fma64 (v# 2) (.f64 wChS) (.f64 wChF))
        (zwIR (v# 1))))))
  -- [sb, fl, th, a, ax, x]
  (.note (.rem "\nElse th + fl, scaled by 2^ie (in sb), approximates e^a: the kernel of exp.") <|
      withKer E
  (.ite (.lt64 (.f64 wT22) (v# 3))
    (.note (.rem "a > 22: e^-a is negligible, cosh a = e^a/2.") <|
      chaCREndIR (v# 2) (v# 2) (v# 5))
  -- na: [na, sb, fl, th, a, …]
  (.note (.rem "\nElse the kernel again, on -a, for e^-a.") <|
      .let_ "na" (.neg64 (v# 3))
  -- [sb2, fl2, th2, na, sb, fl, th, a, …]
  (withKer E
  -- D: [D, sb2, fl2, th2, na, sb, fl, th, …]
  (.note (.rem "\nN = e^-a on the scale 2^ie of e^a, exact; then add it to e^a.") <|
    .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  -- N: [N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  -- h: [h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "h" (.add64 (v# 8) (v# 0))
  -- e: [e, h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "e" (.add64 (.sub64 (v# 9) (v# 0)) (v# 1))
  -- [e, h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
    (chaCREndIR (v# 1) (.add64 (.fma64 (v# 6) (v# 4) (v# 10)) (v# 1)) (v# 13))))))))))))

/-- The program, named `name`. -/
def chaCRFn (E : E64eWords) (name : String) : Fn1D := ⟨name, chaCRIR E⟩

theorem chaCRFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (chaCRFn E name).runM m x = chaCR E m x := by
  unfold chaCRFn chaCR chaCRSmall chaCREnd chaTwo chaMidHL chaD Fn1D.runM chaCRIR chaCREndIR
    withKer zwIR zwF
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux,
    acKerIR_evalM, decide_eq_true_eq, altNaN64, id]

end Mathri.Sinh
