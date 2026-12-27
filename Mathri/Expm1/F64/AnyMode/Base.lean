/-
`b^x - 1 = e^(x·λ) - 1` in binary64 in the caller's rounding mode, for any `λ = log b`
(`exp2m1`, `exp10m1`), with the base's `_cr` kernel of the caller's mode. With `(yh, yl)` the
double-double of `x·λ`:

    |x| < 2^-56, subnormal results    x·λ rounded to nearest in integers   (only faithful)
    |x| < 2^-56                       fixDD(yh, yl), scaled by 2^600       (only faithful)
    |x| < a                           the polynomial path of expm1 at yh, plus yl·(1 + s)
    x ≤ -F                            fma(x, -2^-100, -1)
    otherwise                         the kernel and the exp path (`Mathri.Expm1.expArm`)

and the two endings of `Mathri.Expm1.F64.AnyMode.Fn`: faithful (`bxF`) or the rounding test
(`bxCRF`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of a base `b`: the double-double of `λ = log b`, its integer `L ≈ λ·2^(65 - sh)`,
and the thresholds. -/
structure BaseW where
  /-- `λ` rounded. -/
  wH : Nat
  /-- `λ` minus that. -/
  wL : Nat
  /-- The integer of `λ`. -/
  L : BitVec 64
  /-- The shift of `|x|`'s word before the product with `L`. -/
  sh : Nat
  /-- Below this word of `|x|` the result can be subnormal. -/
  aSub : BitVec 64
  /-- The end of the polynomial path. -/
  aPoly : BitVec 64
  /-- Negative words above it are `x ≤ -F`. -/
  farU : BitVec 64

/-- The word of `2^-56`. -/
def wTinyB : BitVec 64 := 0x3c70000000000000#64
/-- `2^600`. -/
def wUp600 : Nat := 0x6570000000000000
/-- `2^-600`. -/
def wDn600 : Nat := 0x1a70000000000000
/-- `2^-96`. -/
def wP96 : Nat := 0x39f0000000000000

/-- `yh = x·λh`. -/
noncomputable def bxH (B : BaseW) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul x (d64 B.wH) m

/-- `yl = x·λl + (x·λh - yh)`. -/
noncomputable def bxL (B : BaseW) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (d64 B.wL) (ExecFloat.Binary.fma x (d64 B.wH) (-bxH B m x) m) m

/-- The integer path: `±round(|x|·λ)` in units of `2^-1074`. -/
def bxSub (B : BaseW) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((((BitVec.ofNat 64 ((((ux64 x &&& 0x7fffffffffffffff#64) <<< B.sh).toNat * B.L.toNat) / 2 ^ 64)
      + 1#64) >>> 1) ||| (ux64 x &&& 0x8000000000000000#64)).toNat)

/-- The polynomial path at `x·λ`: `(s, l, w)`. -/
noncomputable def bxArm (B : BaseW) (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let yh := bxH B m x
  let yl := bxL B m x
  let p := polyArm m yh
  let c := ExecFloat.Binary.fma yl p.1 yl m
  (p.1, ExecFloat.Binary.add p.2.1 c m,
    ExecFloat.Binary.add (ExecFloat.Binary.add p.2.2 p.2.2 m)
      (ExecFloat.Binary.mul (emAbs yh) (d64 wP96) m) m)

/-- The kernel of a base: `(th, fl, sb)`. -/
abbrev BaseKer := Mode → Binary64 → Binary64 × Binary64 × BitVec 64

/-- The faithful program. -/
noncomputable def bxF (B : BaseW) (ker : BaseKer) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aPoly.toNat then
    if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wTinyB.toNat then
      if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aSub.toNat then bxSub B x
      else
        let X := ExecFloat.Binary.mul x (d64 wUp600) m
        ExecFloat.Binary.mul (fixDD m (bxH B m X) (bxL B m X)) (d64 wDn600) m
    else fixDD m (bxArm B m x).1 (bxArm B m x).2.1
  else if B.farU.toNat < (ux64 x).toNat then
    ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m
  else
    let r := ker m x
    let p := expArm m x r.1 r.2.1 r.2.2
    ExecFloat.Binary.mul (fixDD m p.1 p.2.1) p.2.2.2 m

/-- The correctly rounding program. -/
noncomputable def bxCRF (B : BaseW) (ker : BaseKer) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aPoly.toNat then
    zwF m (bxArm B m x).1 (bxArm B m x).2.1 (bxArm B m x).2.2 id
  else if B.farU.toNat < (ux64 x).toNat then
    ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m
  else
    let r := ker m x
    let p := expArm m x r.1 r.2.1 r.2.2
    zwF m p.1 p.2.1 p.2.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)

/-! ## The program -/

/-- The variables of `bxArm`'s path above `Γ`. -/
abbrev BxCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: PolyCtx (.f64 :: .f64 :: .f64 :: Γ)

/-- The environment of `bxArm`'s path. -/
noncomputable def bxEnv (B : BaseW) (m : Mode) (x : Binary64) {Γ : List Ty} (ρ : Env Γ) :
    Env (BxCtx Γ) :=
  .cons (bxArm B m x).2.2 (.cons (bxArm B m x).2.1
    (.cons (ExecFloat.Binary.fma (bxL B m x) (bxArm B m x).1 (bxL B m x) m)
      (polyEnv m (bxH B m x) (.cons (bxL B m x) (.cons (bxH B m x) (.cons x ρ))))))

/-- The path on `x` (variable 0), then `k`. -/
def bxArmIR (B : BaseW) {Γ : List Ty} (k : Exp (BxCtx Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "yh + yl = x*log(b) as a double-double.") <|
  .let_ "yh" (.mul64 (v# 0) (.f64 B.wH))
  (.let_ "yl" (.fma64 (v# 1) (.f64 B.wL) (.fma64 (v# 1) (.f64 B.wH) (.neg64 (v# 0))))
  (.let_ "y" (v# 1) (polyIR
    (.note (.rem "e^(yh+yl) - 1 = (e^yh - 1) + yl*(1 + s), about.") <|
    .let_ "c" (.fma64 (v# 13) (v# 8) (v# 13))
    (.let_ "lc" (.add64 (v# 2) (v# 0))
    (.let_ "wc" (.add64 (.add64 (v# 2) (v# 2))
      (.mul64 (.ofBits64 (.and (.bits64 (v# 14)) (.word 0x7fffffffffffffff#64))) (.f64 wP96)))
      k))))))

/-- The faithful ending of the path. -/
def bxFixIR {Γ : List Ty} : Exp (BxCtx Γ) .f64 :=
  .let_ "sh" (v# 11) (.let_ "tl" (v# 2) fixDDIR)

/-- The correctly rounding ending of the path. -/
def bxZwIR {Γ : List Ty} : Exp (BxCtx Γ) .f64 :=
  .let_ "sh" (v# 11) (.let_ "tl" (v# 2) (.let_ "wd" (v# 2) (zwIR (v# 1))))

/-- The paths below `2^-56` on `x` (variable 0). -/
def bxTinyIR (B : BaseW) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word B.aSub))
    (.note (.rem "Subnormal results: |x|*log(b) rounded to nearest, in integers.") <|
      .ofBits64 (.or (.shr (.iadd (.umulhi
          (.shl (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) B.sh) (.word B.L))
          (.word 1#64)) 1)
        (.and (.bits64 (v# 0)) (.word 0x8000000000000000#64))))
    (.note (.rem "x*log(b) in double-double, scaled by 2^600 and back.") <|
      .let_ "X" (.mul64 (v# 0) (.f64 wUp600))
      (.let_ "yh" (.mul64 (v# 0) (.f64 B.wH))
      (.let_ "yl" (.fma64 (v# 1) (.f64 B.wL) (.fma64 (v# 1) (.f64 B.wH) (.neg64 (v# 0))))
      (.mul64 (.let_ "sh" (v# 1) (.let_ "tl" (v# 1) fixDDIR)) (.f64 wDn600)))))

/-- The kernel on `x` (variable 0), the exp path, then `k`. -/
def bxKerIR (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) {Γ : List Ty}
    (k : Exp (ArmCtx Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["th", "fl", "sb"]) kerIR (armIR k)

/-- The arms on `[x]` above `Γ`: far, or the kernel and the exp path ending in `k`. -/
def bxBigIR (B : BaseW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    {Γ : List Ty} (k : Exp (ArmCtx (.f64 :: Γ)) .f64) : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.word B.farU) (.bits64 (v# 0)))
    (.note (.rem "x <= -F: b^x < 2^-57, so b^x - 1 rounds as -1 + 2^-100*|x| does.") <|
      .fma64 (v# 0) (.f64 wNegFar) (.f64 wMOne))
    (.let_ "x" (v# 0) (bxKerIR kerIR k))

/-- The faithful program on `x` (variable 0). -/
def bxIR (B : BaseW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word B.aPoly))
    (.ite (.ult (v# 0) (.word wTinyB))
      (.let_ "x" (v# 1) (bxTinyIR B))
      (.let_ "x" (v# 1) (bxArmIR B bxFixIR)))
    (.let_ "x" (v# 1) (bxBigIR B kerIR armFixIR)))

/-- The correctly rounding program on `x` (variable 0). -/
def bxCRIR (B : BaseW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word B.aPoly))
    (.let_ "x" (v# 1) (bxArmIR B bxZwIR))
    (.let_ "x" (v# 1) (bxBigIR B kerIR armZwIR)))

theorem bxArmIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) (k : Exp (BxCtx Γ) .f64) :
    (bxArmIR B k).evalM m pool (.cons x ρ) = k.evalM m pool (bxEnv B m x ρ) := by
  unfold bxEnv bxArm
  simp only [bxArmIR, Exp.evalM, Env.get, polyIR_evalM]
  rfl

theorem bxFixIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    bxFixIR.evalM m pool (bxEnv B m x ρ) = fixDD m (bxArm B m x).1 (bxArm B m x).2.1 := rfl

theorem bxZwIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    bxZwIR.evalM m pool (bxEnv B m x ρ) =
      zwF m (bxArm B m x).1 (bxArm B m x).2.1 (bxArm B m x).2.2 id := by
  simp only [bxZwIR, zwIR, Exp.evalM, Env.get, zwF, bxEnv, polyEnv, decide_eq_true_eq]
  rfl

theorem bxTinyIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (bxTinyIR B).evalM m pool (.cons x ρ) =
      if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aSub.toNat then bxSub B x
      else ExecFloat.Binary.mul (fixDD m (bxH B m (ExecFloat.Binary.mul x (d64 wUp600) m))
        (bxL B m (ExecFloat.Binary.mul x (d64 wUp600) m))) (d64 wDn600) m := by
  simp only [bxTinyIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The faithful program, named `name`. -/
def bxFn (B : BaseW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (name : String) : Fn1D := ⟨name, bxIR B kerIR⟩

/-- The correctly rounding program, named `name`. -/
def bxCRFn (B : BaseW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (name : String) : Fn1D := ⟨name, bxCRIR B kerIR⟩

/-- `kerIR` computes `ker`. -/
def KerEval (ker : BaseKer)
    (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) : Prop :=
  ∀ (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    (kerIR (Γ := Γ)).evalM m pool (.cons x ρ) = ((ker m x).1, (ker m x).2.1, (ker m x).2.2, ())

theorem bxKerIR_evalM {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) (k : Exp (ArmCtx Γ) .f64) :
    (bxKerIR kerIR k).evalM m pool (.cons x ρ) =
      k.evalM m pool (armEnv m x (ker m x).1 (ker m x).2.1 (ker m x).2.2 ρ) := by
  simp only [bxKerIR, Exp.evalM, hk m pool]
  exact armIR_evalM m pool x _ _ _ ρ k

theorem bxBigIR_evalM {B : BaseW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) (k : Exp (ArmCtx (.f64 :: Γ)) .f64) :
    (bxBigIR B kerIR k).evalM m pool (.cons x ρ) =
      if B.farU.toNat < (ux64 x).toNat then
        ExecFloat.Binary.fma x (d64 wNegFar) (d64 wMOne) m
      else k.evalM m pool (armEnv m x (ker m x).1 (ker m x).2.1 (ker m x).2.2 (.cons x ρ)) := by
  simp only [bxBigIR, Exp.evalM, Env.get, bxKerIR_evalM hk, decide_eq_true_eq]
  rfl

theorem bxFn_runM {B : BaseW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (name : String) (m : Mode) (x : Binary64) :
    (bxFn B kerIR name).runM m x = bxF B ker m x := by
  simp only [bxFn, Fn1D.runM, bxIR, bxF, ux64, Exp.evalM, Env.get, bxTinyIR_evalM, bxArmIR_evalM,
    bxFixIR_evalM, bxBigIR_evalM hk, armFixIR_evalM, decide_eq_true_eq]
  rfl

theorem bxCRFn_runM {B : BaseW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (name : String) (m : Mode) (x : Binary64) :
    (bxCRFn B kerIR name).runM m x = bxCRF B ker m x := by
  simp only [bxCRFn, Fn1D.runM, bxCRIR, bxCRF, ux64, Exp.evalM, Env.get, bxArmIR_evalM,
    bxZwIR_evalM, bxBigIR_evalM hk, armZwIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Expm1
