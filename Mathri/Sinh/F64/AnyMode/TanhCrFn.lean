/-
The binary64 `tanh` program of `Mathri.AltDir64` (`Mathri.Sinh.thCR`), with FMA:
`tanh a = E/(E + 2)` with `E = e^(2a) - 1`, for `a = |x|`:

    a < 1/32   (s, l, W) = `Mathri.Expm1.polyArm` on 2a;  ch + cl = 2 + s + l
    a < 20     (s, l, W, 2^ie) = `Mathri.Expm1.expArm` on 2a;  ch + cl = (th + fl) + 2^-ie
    otherwise  c - c·2^-100 for c = ±1 with the sign of x, which rounds as tanh x does

then `(q, t) = Mathri.Tan.qtDD (s, l, ch, cl)` and the rounding test `Mathri.Expm1.zwF` on
`±(q, t)` with the width `1.125·W(1 + q)/ch + q·2^-80`.
-/
module

public import Mathri.Expm1.F64.AnyMode.Fn
public import Mathri.Tan.F64.AnyMode.Quot

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp (E64eWords acKer acKerIR acKerIR_evalM)
open Mathri.Expm1 (zwF zwIR polyArm polyIR polyIR_evalM polyEnv expArm armK powW wOneM ArmCtx
  kerArmIR kerArmIR_evalM armEnv)
open Mathri.Tan (qtDD qtCall qtCall_evalM)

/-- The mask of `|x|`'s word and of its sign bit. -/
def wThAbs : BitVec 64 := 0x7fffffffffffffff#64
def wThSign : BitVec 64 := 0x8000000000000000#64
/-- The words of `1/32` and `20`: the thresholds on `|x|`'s word. -/
def wTh32 : BitVec 64 := 0x3fa0000000000000#64
def wTh20 : BitVec 64 := 0x4034000000000000#64
/-- `2^-100`, `2`, `2^-80` and `1.125`. -/
def wThTiny : BitVec 64 := 0x39b0000000000000#64
def wTh2 : Nat := 0x4000000000000000
def wThF : Nat := 0x3af0000000000000
def wThW : Nat := 0x3ff2000000000000

/-! ## The Lean model -/

/-- `y` with the sign bit of `sg` xored in. -/
def thSign (sg : BitVec 64) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^ sg).toNat

/-- The width of the test. -/
noncomputable def thWid (m : Mode) (W ch q : Binary64) : Binary64 :=
  ExecFloat.Binary.fma
    (ExecFloat.Binary.div (ExecFloat.Binary.fma q W W m) ch m) (d64 wThW)
    (ExecFloat.Binary.mul q (d64 wThF) m) m

/-- The quotient and the test. -/
noncomputable def thEnd (m : Mode) (sg : BitVec 64) (s l ch cl W : Binary64) : Binary64 :=
  let p := qtDD m s l ch cl
  zwF m (thSign sg p.1) (thSign sg p.2) (thWid m W ch p.1) id

/-- The path of small `a`, on `y = 2a`. -/
noncomputable def thSmall (m : Mode) (sg : BitVec 64) (y : Binary64) : Binary64 :=
  let p := polyArm m y
  let ch := ExecFloat.Binary.add (d64 wTh2) p.1 m
  let cl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub p.1 (ExecFloat.Binary.sub ch (d64 wTh2) m) m) p.2.1 m
  thEnd m sg p.1 p.2.1 ch cl p.2.2

/-- The path of the kernel, on `y = 2a`. -/
noncomputable def thMid (E : E64eWords) (m : Mode) (sg : BitVec 64) (y : Binary64) : Binary64 :=
  let r := acKer E m y
  let p := expArm m y r.1 r.2.1 r.2.2
  let mm := powW (-(armK r.2.2))
  let ch := ExecFloat.Binary.add r.1 mm m
  let cl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub mm (ExecFloat.Binary.sub ch r.1 m) m) r.2.1 m
  thEnd m sg p.1 p.2.1 ch cl p.2.2.1

/-- The program in the mode `m`. -/
noncomputable def thCR (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wThAbs
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  let sg := ux &&& wThSign
  if ax.toNat < wTh20.toNat then
    let y := ExecFloat.Binary.add a a m
    if ax.toNat < wTh32.toNat then thSmall m sg y else thMid E m sg y
  else
    ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (sg ||| wOneM).toNat)
      (ExecFloat.Binary.ofNatBits (sg ||| wThTiny).toNat) m

/-! ## The program -/

/-- `thEnd` on the variables `s`, `l`, `ch`, `cl`, `W` and `sg`. -/
def thEndIR {Γ : List Ty} (s l ch cl : Exp Γ .f64) (W2 ch2 : Exp (.f64 :: .f64 :: Γ) .f64)
    (sg3 : Exp (.f64 :: .f64 :: .f64 :: Γ) .u64)
    (sg4 : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .u64) : Exp Γ .f64 :=
  -- [t, q, …]
  qtCall s l ch cl <|
    .note (.rem "tanh a ~ q + t; the width of the test is above its error.") <|
  -- [wq, t, q, …]
    .let_ "wq" (.fma64 (.div64 (.fma64 (v# 1) W2 W2) ch2) (.f64 wThW)
      (.mul64 (v# 1) (.f64 wThF)))
  -- [sq, wq, t, q, …]
  (.note (.rem "Give q and t the sign of x.") <|
    .let_ "sq" (.ofBits64 (.xor (.bits64 (v# 2)) sg3))
  -- [st, sq, wq, t, q, …]
  (.let_ "st" (.ofBits64 (.xor (.bits64 (v# 2)) sg4))
  -- [w, st, sq, …]
  (.let_ "w" (v# 2)
  (zwIR (v# 1)))))

/-- The program on `x` (variable 0). -/
def thCRIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ux: [ux, x]
  .note (.rem "tanh x = E/(E + 2), E = e^(2a) - 1 and a = |x|, every operation in the caller's \
      rounding mode, or NaN.") <|
    .let_ "ux" (.bits64 (v# 0))
  -- ax: [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word wThAbs))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- sg: [sg, a, ax, ux, x]
  (.let_ "sg" (.and (v# 2) (.word wThSign))
  (.ite (.ult (v# 2) (.word wTh20))
  -- y: [y, sg, a, ax, ux, x]
  (.let_ "y" (.add64 (v# 1) (v# 1))
  (.ite (.ult (v# 3) (.word wTh32))
    (.note (.rem "a < 1/32: E by the polynomial of expm1.") <| polyIR (
      -- [ch, w, l, …]
      .let_ "ch" (.add64 (.f64 wTh2) (v# 8))
      (.let_ "cl" (.add64 (.sub64 (v# 9) (.sub64 (v# 0) (.f64 wTh2))) (v# 2))
        (thEndIR (v# 10) (v# 3) (v# 1) (v# 0) (v# 4) (v# 3) (v# 18) (v# 19)))))
    (.note (.rem "Else E = 2^ie*(th + fl) - 1 by the kernel of exp, and E + 2 likewise.") <|
      kerArmIR E (
      -- [ch, w, l, e, s, aa, b, a, neg, nm, mm, two, K, sb, fl, th, …]
      .let_ "ch" (.add64 (v# 14) (v# 9))
      (.let_ "cl" (.add64 (.sub64 (v# 10) (.sub64 (v# 0) (v# 15))) (v# 14))
        (thEndIR (v# 5) (v# 3) (v# 1) (v# 0) (v# 4) (v# 3) (v# 21) (v# 22)))))))
    (.note (.rem "a >= 20: 1 - tanh a < 2^-55, so tanh a rounds as 1 - 2^-100 does.") <|
      .sub64 (.ofBits64 (.or (v# 0) (.word wOneM)))
        (.ofBits64 (.or (v# 0) (.word wThTiny))))))))

/-- The program, named `name`. -/
def thCRFn (E : E64eWords) (name : String) : Fn1D := ⟨name, thCRIR E⟩

theorem thCRFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (thCRFn E name).runM m x = thCR E m x := by
  simp only [thCRFn, Fn1D.runM, thCRIR, thCR, thSmall, thMid, thEnd, thSign, thWid, thEndIR,
    Exp.evalM, Env.get, polyIR_evalM, kerArmIR_evalM, qtCall_evalM, zwIR, zwF, polyEnv, armEnv,
    decide_eq_true_eq]
  rfl

end Mathri.Sinh
