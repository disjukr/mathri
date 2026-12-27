/-
The binary64 `sinh` of the directed modes without FMA on every finite `x`, as a MathriIR program and its
Lean model (`Mathri.Sinh.shaNfF`). With `a = |x|`:

    a ≤ 2^-26     x (raising underflow)
    a < 1/8       fixDD(a, a·(a²·q)), q odd Taylor terms up to a^9
    a ≤ 22        (e^a - e^-a)/2 from `exp`'s kernel of every mode without FMA on a and -a
    a < 690       e^a/2 from the kernel
    above         `Mathri.Sinh.shNfHuge`

with the sign of `x` put back by negation. `mathri_sinh_pN` runs it outside round-to-nearest
(`Mathri.AltMode64`).
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhFn
public import Mathri.Sinh.F64.AnyMode.NoFma.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 fixDD)
open Mathri.Exp (wExpAny acKerNf acKerNfIR acKerNfIR_evalM)

/-- The word above `2^-26`: below it `sinh x` is `x`. -/
def wNfT26 : BitVec 64 := 0x3e50000000000001#64

/-! ## The Lean model -/

/-- The small path: `fixDD(a, a·(a²·q))`. -/
noncomputable def shaNfSmall (m : Mode) (a : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.mul a a m
  let q3 := ExecFloat.Binary.add (ExecFloat.Binary.mul s (d64 wS9d) m) (d64 wS7d) m
  let q2 := ExecFloat.Binary.add (ExecFloat.Binary.mul s q3 m) (d64 wS5d) m
  let q := ExecFloat.Binary.add (ExecFloat.Binary.mul s q2 m) (d64 wS3d) m
  fixDD m a (ExecFloat.Binary.mul a (ExecFloat.Binary.mul s q m) m)

/-- The double-double of the middle path, before `fixDD`. -/
noncomputable def shaNfMidHL (m : Mode) (k k2 : Binary64 × Binary64 × BitVec 64) :
    Binary64 × Binary64 :=
  let D := chaD k.2.2 k2.2.2
  let N := ExecFloat.Binary.mul k2.1 D m
  let h := ExecFloat.Binary.sub k.1 N m
  let e := ExecFloat.Binary.sub (ExecFloat.Binary.sub k.1 h m) N m
  (h, ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (-k2.2.1) D m) k.2.1 m) e m)

/-- The result on `a = |x|`, `ax` its word, from `2^-26` up. -/
noncomputable def shaNfR (m : Mode) (a : Binary64) (ax : BitVec 64) : Binary64 :=
  if ax.toNat < wT3.toNat then shaNfSmall m a
  else
    let k := acKerNf m a
    if (d64 wT22 : Binary64) < a then
      ExecFloat.Binary.mul (scaleF (fixDD m k.1 k.2.1) k.2.2) (d64 wHalfC) m
    else
      let k2 := acKerNf m (-a)
      let hl := shaNfMidHL m k k2
      ExecFloat.Binary.mul (scaleF (fixDD m hl.1 hl.2) k.2.2) (d64 wHalfC) m

/-- The program in the mode `m`. -/
noncomputable def shaNfF (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wAbsMask
  if ax.toNat < wNfT26.toNat then x
  else
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    let r := if ax.toNat < wExpAny.toNat then shaNfR m a ax else shNfHuge m a
    if ux.toNat < wSignB.toNat then r else -r

/-! ## The program -/

/-- The paths below `690` on `[a, ax, …]`. -/
def shaNfRIR {Γ : List Ty} : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word wT3))
    (.note (.rem "a < 1/8: sinh a ~ a + a s q(s), s = a^2, q odd Taylor terms up to a^9") <|
    .let_ "s" (.mul64 (v# 0) (v# 0))
    (.let_ "q" (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wS9d))
        (.f64 wS7d))) (.f64 wS5d))) (.f64 wS3d))
    (.note (.rem "faithful end of the double-double (a, a s q)") <|
    .let_ "h" (v# 2) (.let_ "l" (.mul64 (v# 3) (.mul64 (v# 2) (v# 1))) fixIR))))
    (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
    (.note (.rem "a > 22: e^-a is below 2^-63 e^a, so sinh a ~ e^a / 2") <|
    .ite (.lt64 (.f64 wT22) (v# 3))
      (.mul64 (scaleIR (.let_ "h" (v# 2) (.let_ "l" (v# 2) fixIR)) (v# 0)) (.f64 wHalfC))
    (.note (.rem "1/8 <= a <= 22: (e^a - e^-a) / 2; second kernel on -a") <|
    .let_ "na" (.neg64 (v# 3))
    (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
    (.note (.rem "D = 2^(ie2 - ie), by the exponent field; N = th2 D is exact") <|
    .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
        (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
    (.let_ "N" (.mul64 (v# 3) (v# 0))
    (.note (.rem "h + e = th - N (Fast2Sum), then l adds the low parts fl and fl2 D") <|
    .let_ "h" (.sub64 (v# 8) (v# 0))
    (.let_ "e" (.sub64 (.sub64 (v# 9) (v# 0)) (v# 1))
    (.let_ "l" (.add64 (.add64 (.mul64 (.neg64 (v# 5)) (v# 3)) (v# 9)) (v# 0))
      (.mul64 (scaleIR (.let_ "hh" (v# 2) (.let_ "ll" (v# 1) fixIR)) (v# 9))
        (.f64 wHalfC)))))))))))

theorem shaNfRIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ax : BitVec 64) (ρ : Env Γ) :
    shaNfRIR.evalM m pool (.cons a (.cons ax ρ)) = shaNfR m a ax := by
  unfold shaNfRIR shaNfR shaNfSmall shaNfMidHL chaD fixIR scaleIR scaleF fixDD
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acKerNfIR_evalM, decide_eq_true_eq]

/-- The program on `x` (variable 0). -/
def shaNfIR : Exp [.f64] .f64 :=
  .note (.rem "sinh x, every operation in the caller's rounding mode. a = |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word wAbsMask))
  (.note (.rem "a <= 2^-26: x is within 2^-54 |x| of sinh x.") <|
  .ite (.ult (v# 0) (.word wNfT26)) (.flag .underflow (v# 2) (v# 2))
  (.let_ "a" (.ofBits64 (v# 0))
  (.note (.rem "r = sinh a") <|
  .let_ "r" (.ite (.expect (.ult (v# 1) (.word wExpAny)) true) shaNfRIR shNfHugeIR)
    (.note (.rem "restore the sign of x") <|
    .ite (.ult (v# 3) (.word wSignB)) (v# 0) (.neg64 (v# 0)))))))

/-- The program, named `name`. -/
def shaNfFn (name : String) : Fn1D := ⟨name, shaNfIR⟩

theorem shaNfFn_runM (name : String) (m : Mode) (x : Binary64) :
    (shaNfFn name).runM m x = shaNfF m x := by
  unfold shaNfFn shaNfF Fn1D.runM shaNfIR
  simp only [Exp.evalM, Env.get, shaNfRIR_evalM, shNfHugeIR_evalM, decide_eq_true_eq]

end Mathri.Sinh
