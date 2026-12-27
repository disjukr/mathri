/-
`b^x - 1 = e^(x·λ) - 1` in binary64 without FMA in the caller's rounding mode, on every finite `x`, for
any `λ = log b` (`exp2m1`, `exp10m1`), with the base's kernel of every mode without FMA. The paths are
those of `Mathri.Expm1.bxF`, with Dekker's product for `x·λ`, and two more for large `x`:

    |x| < 2^-56, subnormal results    x·λ rounded to nearest in integers
    |x| < 2^-56                       x·λ in double-double, scaled by 2^540 and back
    |x| < a                           the polynomial path of expm1 at yh, plus yl·(1 + s)
    x ≤ -F                            -1 + 40·2^-100
    x below `sq`                      the kernel and the exp path (`Mathri.Expm1.expArmNf`)
    x ≤ `top`                         b^x = (b^(x/2))², the square of the kernel's double-double
    otherwise                         +∞, raising overflow

The faithful program is `bxNfF`, the one for correct rounding `bxNfCRF` (NaN when undecided).
-/
module

public import Mathri.Expm1.F64.AnyMode.Base
public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
public import Mathri.F64.ProdM

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `2^540`, `2^-540`, `8` and `2^-97`. -/
def wUp540 : Nat := 0x61b0000000000000
def wDn540 : Nat := 0x1e30000000000000
def wEight : Nat := 0x4020000000000000
def wP97 : Nat := 0x39e0000000000000

/-- The words of a base's ends for large `x`: the start of the squared path and the largest finite
result. -/
structure BaseNfW extends BaseW where
  wSq : BitVec 64
  wTop : BitVec 64

/-- `yl = x·λl + (x·λh - yh)`, the error of the product by Dekker's. -/
noncomputable def bxLNf (B : BaseW) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul x (d64 B.wL) m)
    (peM m false x (d64 B.wH) (bxH B m x)) m

/-- The polynomial path at `x·λ`: `(s, l, w)`. -/
noncomputable def bxArmNf (B : BaseW) (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let yh := bxH B m x
  let yl := bxLNf B m x
  let p := polyArmNf m yh
  let c := ExecFloat.Binary.add (ExecFloat.Binary.mul yl p.1 m) yl m
  (p.1, ExecFloat.Binary.add p.2.1 c m,
    ExecFloat.Binary.add (ExecFloat.Binary.add p.2.2 p.2.2 m)
      (ExecFloat.Binary.mul (emAbs yh) (d64 wP96) m) m)

/-- The width of the test below `2^-56`: `|yh|·(8|x| + 2^-97)`. -/
noncomputable def bxTinyW (B : BaseW) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (emAbs (bxH B m (ExecFloat.Binary.mul x (d64 wUp540) m)))
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (emAbs x) (d64 wEight) m) (d64 wP97) m) m

/-- The faithful path below `2^-56`. -/
noncomputable def bxTinyNf (B : BaseW) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aSub.toNat then bxSub B x
  else
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    ExecFloat.Binary.mul (fixDD m (bxH B m X) (bxLNf B m X)) (d64 wDn540) m

/-- The faithful program. -/
noncomputable def bxNfF (B : BaseNfW) (ker : BaseKer) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aPoly.toNat then
    if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wTinyB.toNat then bxTinyNf B.toBaseW m x
    else fixDD m (bxArmNf B.toBaseW m x).1 (bxArmNf B.toBaseW m x).2.1
  else if B.farU.toNat < (ux64 x).toNat then emNfFar m
  else if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.wSq.toNat then
    let r := ker m x
    let p := expArmNf m x r.1 r.2.1 r.2.2
    ExecFloat.Binary.mul (fixDD m p.1 p.2.1) p.2.2.2 m
  else if B.wTop.toNat < (ux64 x).toNat then emNfOvf m
  else
    let r := ker m (ExecFloat.Binary.mul x (d64 wHalfE) m)
    emNfSq m r.1 r.2.1 r.2.2

/-- The correctly rounding program: NaN, or `b^x - 1` rounded in the mode. -/
noncomputable def bxNfCRF (B : BaseNfW) (ker : BaseKer) (m : Mode) (x : Binary64) : Binary64 :=
  if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.aPoly.toNat then
    if (ux64 x &&& 0x7fffffffffffffff#64).toNat < wTinyB.toNat then
      let X := ExecFloat.Binary.mul x (d64 wUp540) m
      zwF m (bxH B.toBaseW m X) (bxLNf B.toBaseW m X) (bxTinyW B.toBaseW m x)
        (fun y => ExecFloat.Binary.mul y (d64 wDn540) m)
    else zwF m (bxArmNf B.toBaseW m x).1 (bxArmNf B.toBaseW m x).2.1 (bxArmNf B.toBaseW m x).2.2 id
  else if B.farU.toNat < (ux64 x).toNat then emNfFar m
  else if (ux64 x &&& 0x7fffffffffffffff#64).toNat < B.wSq.toNat then
    let r := ker m x
    let p := expArmNf m x r.1 r.2.1 r.2.2
    zwF m p.1 p.2.1 p.2.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The programs -/

/-- The environment of `bxArmNf`'s path. -/
noncomputable def bxNfEnv (B : BaseW) (m : Mode) (x : Binary64) {Γ : List Ty} (ρ : Env Γ) :
    Env (BxCtx Γ) :=
  .cons (bxArmNf B m x).2.2 (.cons (bxArmNf B m x).2.1
    (.cons (ExecFloat.Binary.add
        (ExecFloat.Binary.mul (bxLNf B m x) (bxArmNf B m x).1 m) (bxLNf B m x) m)
      (polyNfEnv m (bxH B m x) (.cons (bxLNf B m x) (.cons (bxH B m x) (.cons x ρ))))))

/-- `x·λ` in double-double: `yh`, `yl` above `x` (variable 0). -/
def bxDDIR (B : BaseW) {Γ : List Ty} {t : Ty} (k : Exp (.f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  .note (.rem "yh + yl = x*log(b) as a double-double.") <|
  .let_ "yh" (.mul64 (v# 0) (.f64 B.wH))
  (.let_ "yl" (.add64 (.mul64 (v# 1) (.f64 B.wL)) (peIR false (v# 1) (.f64 B.wH) (v# 0))) k)

theorem bxDDIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (x : Binary64) (ρ : Env Γ) (k : Exp (.f64 :: .f64 :: .f64 :: Γ) t) :
    (bxDDIR B k).evalM m pool (.cons x ρ) =
      k.evalM m pool (.cons (bxLNf B m x) (.cons (bxH B m x) (.cons x ρ))) := by
  simp only [bxDDIR, Exp.evalM, Env.get, peIR_evalM]
  rfl

/-- The path on `x` (variable 0), then `k`. -/
def bxArmNfIR (B : BaseW) {Γ : List Ty} {t : Ty} (k : Exp (BxCtx Γ) t) : Exp (.f64 :: Γ) t :=
  bxDDIR B (.let_ "y" (v# 1) (polyNfIR
    (.note (.rem "e^(yh+yl) - 1 = (e^yh - 1) + yl*(1 + s), about.") <|
    .let_ "c" (.add64 (.mul64 (v# 13) (v# 8)) (v# 13))
    (.let_ "lc" (.add64 (v# 2) (v# 0))
    (.let_ "wc" (.add64 (.add64 (v# 2) (v# 2))
      (.mul64 (.ofBits64 (.and (.bits64 (v# 14)) (.word 0x7fffffffffffffff#64))) (.f64 wP96)))
      k)))))

theorem bxArmNfIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) {t : Ty} (k : Exp (BxCtx Γ) t) :
    (bxArmNfIR B k).evalM m pool (.cons x ρ) = k.evalM m pool (bxNfEnv B m x ρ) := by
  unfold bxArmNfIR
  rw [bxDDIR_evalM]
  unfold bxNfEnv bxArmNf
  simp only [Exp.evalM, Env.get, polyNfIR_evalM]
  rfl

theorem bxNfFixIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    bxFixIR.evalM m pool (bxNfEnv B m x ρ) = fixDD m (bxArmNf B m x).1 (bxArmNf B m x).2.1 := rfl

theorem bxNfZwIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    bxZwIR.evalM m pool (bxNfEnv B m x ρ) =
      zwF m (bxArmNf B m x).1 (bxArmNf B m x).2.1 (bxArmNf B m x).2.2 id := by
  simp only [bxZwIR, zwIR, Exp.evalM, Env.get, zwF, bxNfEnv, polyNfEnv, decide_eq_true_eq]
  rfl

/-- The faithful path below `2^-56` on `x` (variable 0). -/
def bxTinyNfIR (B : BaseW) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word B.aSub))
    (.note (.rem "Subnormal results: |x|*log(b) rounded to nearest, in integers.") <|
      .ofBits64 (.or (.shr (.iadd (.umulhi
          (.shl (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) B.sh) (.word B.L))
          (.word 1#64)) 1)
        (.and (.bits64 (v# 0)) (.word 0x8000000000000000#64))))
    (.note (.rem "x*log(b) in double-double, scaled by 2^540 and back.") <|
      .let_ "X" (.mul64 (v# 0) (.f64 wUp540))
      (bxDDIR B
        (.mul64 (.let_ "sh" (v# 1) (.let_ "tl" (v# 1) fixDDIR)) (.f64 wDn540))))

theorem bxTinyNfIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (bxTinyNfIR B).evalM m pool (.cons x ρ) = bxTinyNf B m x := by
  simp only [bxTinyNfIR, bxTinyNf, Exp.evalM, Env.get, decide_eq_true_eq, bxDDIR_evalM,
    fixDDIR_evalM]
  rfl

/-- The test below `2^-56` on `x` (variable 0). -/
def bxTinyCRIR (B : BaseW) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x*log(b) in double-double, scaled by 2^540; the error is below |x| times the result.") <|
    .let_ "X" (.mul64 (v# 0) (.f64 wUp540))
    (bxDDIR B
      (.let_ "k" (.add64 (.mul64 (.ofBits64 (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)))
          (.f64 wEight)) (.f64 wP97))
      (.let_ "s" (v# 2)
      (.let_ "l" (v# 2)
      (.let_ "wd" (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))) (v# 2))
        (zwIR (.mul64 (v# 1) (.f64 wDn540))))))))

theorem bxTinyCRIR_evalM (B : BaseW) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (bxTinyCRIR B).evalM m pool (.cons x ρ) =
      zwF m (bxH B m (ExecFloat.Binary.mul x (d64 wUp540) m))
        (bxLNf B m (ExecFloat.Binary.mul x (d64 wUp540) m)) (bxTinyW B m x)
        (fun y => ExecFloat.Binary.mul y (d64 wDn540) m) := by
  simp only [bxTinyCRIR, zwIR, zwF, bxTinyW, Exp.evalM, Env.get, bxDDIR_evalM, decide_eq_true_eq]
  rfl

/-- The kernel on `x` (variable 0), the exp path, then `k`. -/
def bxKerNfIR (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) {Γ : List Ty}
    {t : Ty} (k : Exp (ArmCtx Γ) t) : Exp (.f64 :: Γ) t :=
  .unpack (names := ["th", "fl", "sb"]) kerIR (armNfIR k)

theorem bxKerNfIR_evalM {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) {t : Ty} (k : Exp (ArmCtx Γ) t) :
    (bxKerNfIR kerIR k).evalM m pool (.cons x ρ) =
      k.evalM m pool (armNfEnv m x (ker m x).1 (ker m x).2.1 (ker m x).2.2 ρ) := by
  simp only [bxKerNfIR, Exp.evalM, hk m pool]
  exact armNfIR_evalM m pool x _ _ _ ρ k

/-- The constant of `x ≤ -F`. -/
def bxFarNfIR {Γ : List Ty} : Exp Γ .f64 :=
  .note (.rem "x <= -F: b^x < 2^-57, so b^x - 1 rounds as -1 + 40*2^-100 does.") <|
    .add64 (.mul64 (.f64 wM40) (.f64 wNegFar)) (.f64 wMOne)

theorem bxFarNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    bxFarNfIR.evalM m pool ρ = emNfFar m := by
  unfold bxFarNfIR emNfFar d64
  simp only [Exp.evalM]

/-- The faithful program on `x` (variable 0). -/
def bxNfIR (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word B.aPoly))
    (.ite (.ult (v# 0) (.word wTinyB))
      (.let_ "x" (v# 1) (bxTinyNfIR B.toBaseW))
      (.let_ "x" (v# 1) (bxArmNfIR B.toBaseW bxFixIR)))
    (.let_ "x" (v# 1)
      (.ite (.ult (.word B.farU) (.bits64 (v# 0))) bxFarNfIR
        (.ite (.expect (.ult (v# 1) (.word B.wSq)) true) (bxKerNfIR kerIR armFixIR)
          (.ite (.ult (.word B.wTop) (.bits64 (v# 0))) emNfOvfIR
            (.note (.rem "Next to overflow: b^x = (b^(x/2))^2.") <|
              .let_ "h" (.mul64 (v# 0) (.f64 wHalfE))
                (.unpack (names := ["th", "fl", "sb"]) kerIR emNfSqIR)))))))

/-- The correctly rounding program on `x` (variable 0). -/
def bxNfCRIR (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word B.aPoly))
    (.ite (.ult (v# 0) (.word wTinyB))
      (.let_ "x" (v# 1) (bxTinyCRIR B.toBaseW))
      (.let_ "x" (v# 1) (bxArmNfIR B.toBaseW bxZwIR)))
    (.let_ "x" (v# 1)
      (.ite (.ult (.word B.farU) (.bits64 (v# 0))) bxFarNfIR
        (.ite (.expect (.ult (v# 1) (.word B.wSq)) true) (bxKerNfIR kerIR armZwIR)
          (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The faithful program, named `name`. -/
def bxNfFn (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (name : String) : Fn1D := ⟨name, bxNfIR B kerIR⟩

/-- The correctly rounding program, named `name`. -/
def bxNfCRFn (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (name : String) : Fn1D := ⟨name, bxNfCRIR B kerIR⟩

theorem bxNfFn_runM {B : BaseNfW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (name : String) (m : Mode) (x : Binary64) :
    (bxNfFn B kerIR name).runM m x = bxNfF B ker m x := by
  simp only [bxNfFn, Fn1D.runM, bxNfIR, bxNfF, ux64, d64, Exp.evalM, Env.get, bxTinyNfIR_evalM,
    bxArmNfIR_evalM, bxNfFixIR_evalM, bxFarNfIR_evalM, bxKerNfIR_evalM hk, armNfFixIR_evalM,
    emNfOvfIR_evalM, hk m, Env.pushT, List.reverseAux, emNfSqIR_evalM, decide_eq_true_eq]
  rfl

theorem bxNfCRFn_runM {B : BaseNfW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (name : String) (m : Mode) (x : Binary64) :
    (bxNfCRFn B kerIR name).runM m x = bxNfCRF B ker m x := by
  simp only [bxNfCRFn, Fn1D.runM, bxNfCRIR, bxNfCRF, ux64, d64, Exp.evalM, Env.get,
    bxTinyCRIR_evalM, bxArmNfIR_evalM, bxNfZwIR_evalM, bxFarNfIR_evalM, bxKerNfIR_evalM hk,
    armNfZwIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Expm1
