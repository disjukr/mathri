/-
The binary64 `expm1` in the caller's rounding mode, on `|x| < 708`, with `exp_cr`'s kernel of the
caller's mode (`Mathri.Exp.acKer`):

    |x| < 2^-54       x                              (only the faithful program)
    |x| < 1/16        the polynomial path (`Mathri.Expm1.polyArm`)
    x ≤ -40           fma(x, -2^-100, -1)            -1 + e^x rounds as -1 + 2^-100·|x| does
    otherwise         the exp path (`Mathri.Expm1.expArm`)

and one of two endings: the faithful `fixDD` (`emAnyF`), or the rounding test, NaN when undecided
(`emAnyCRF`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Exp
public import Mathri.Expm1.F64.AnyMode.Poly
public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp Mathri.F64 FloatLib.Floats

/-- `-2^-100`. -/
def wNegFar : Nat := 0xb9b0000000000000
/-- `-1`. -/
def wMOne : Nat := 0xbff0000000000000
/-- Negative words above it are `x ≤ -40`. -/
def wFarE : BitVec 64 := 0xc043ffffffffffff#64
/-- The word of `2^-54`. -/
def wTinyA : BitVec 64 := 0x3c90000000000000#64
/-- The word of `1/16`. -/
def wPolyA : BitVec 64 := 0x3fb0000000000000#64

/-- The word of `x`. -/
def ux64 (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The faithful program. -/
noncomputable def emAnyF (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wPolyA.toNat then
    if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wTinyA.toNat then x
    else fixDD m (polyArm m x).1 (polyArm m x).2.1
  else if wFarE.toNat < (ux64 x).toNat then
    ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m
  else
    let r := acKer E m x
    let p := expArm m x r.1 r.2.1 r.2.2
    ExecFloat.Binary.mul (fixDD m p.1 p.2.1) p.2.2.2 m

/-- The correctly rounding program. -/
noncomputable def emAnyCRF (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wPolyA.toNat then
    zwF m (polyArm m x).1 (polyArm m x).2.1 (polyArm m x).2.2 id
  else if wFarE.toNat < (ux64 x).toNat then
    ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m
  else
    let r := acKer E m x
    let p := expArm m x r.1 r.2.1 r.2.2
    zwF m p.1 p.2.1 p.2.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)

/-- The kernel on `x` (variable 0), the exp path, then `k`. -/
def kerArmIR (E : E64eWords) {Γ : List Ty} (k : Exp (ArmCtx Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["th", "fl", "sb"]) (acKerIR E) (armIR k)

theorem kerArmIR_evalM (E : E64eWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) (k : Exp (ArmCtx Γ) .f64) :
    (kerArmIR E k).evalM m pool (.cons x ρ) =
      k.evalM m pool (armEnv m x (acKer E m x).1 (acKer E m x).2.1 (acKer E m x).2.2 ρ) := by
  simp only [kerArmIR, Exp.evalM, acKerIR_evalM]
  exact armIR_evalM m pool x _ _ _ ρ k

/-- The arms on `[x]` above `Γ`: far, or the kernel and the exp path ending in `k`. -/
def emBigIR (E : E64eWords) {Γ : List Ty} (k : Exp (ArmCtx (.f64 :: Γ)) .f64) :
    Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.word wFarE) (.bits64 (v# 0)))
    (.note (.rem "x <= -40: e^x < 2^-57, so e^x - 1 rounds as -1 + 2^-100*|x| does.") <|
      .fma64 (v# 0) (.f64 wNegFar) (.f64 wMOne))
    (.let_ "x" (v# 0) (kerArmIR E k))

/-- The faithful program on `x` (variable 0). -/
def emAnyIR (E : E64eWords) : Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wPolyA))
    (.ite (.ult (v# 0) (.word wTinyA)) (v# 1) (.let_ "x" (v# 1) (polyIR polyFixIR)))
    (.let_ "x" (v# 1) (emBigIR E armFixIR)))

/-- The correctly rounding program on `x` (variable 0). -/
def emAnyCRIR (E : E64eWords) : Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wPolyA))
    (.let_ "x" (v# 1) (polyIR polyZwIR))
    (.let_ "x" (v# 1) (emBigIR E armZwIR)))

/-- The faithful program, named `name`. -/
def emAnyFn (E : E64eWords) (name : String) : Fn1D := ⟨name, emAnyIR E⟩

/-- The correctly rounding program, named `name`. -/
def emAnyCRFn (E : E64eWords) (name : String) : Fn1D := ⟨name, emAnyCRIR E⟩

theorem emAnyFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (emAnyFn E name).runM m x = emAnyF E m x := by
  simp only [emAnyFn, Fn1D.runM, emAnyIR, emBigIR, emAnyF, ux64, Exp.evalM, Env.get,
    polyIR_evalM, polyFixIR_evalM, kerArmIR_evalM, armFixIR_evalM, decide_eq_true_eq]
  rfl

theorem emAnyCRFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (emAnyCRFn E name).runM m x = emAnyCRF E m x := by
  simp only [emAnyCRFn, Fn1D.runM, emAnyCRIR, emBigIR, emAnyCRF, ux64, Exp.evalM, Env.get,
    polyIR_evalM, polyZwIR_evalM, kerArmIR_evalM, armZwIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Expm1
