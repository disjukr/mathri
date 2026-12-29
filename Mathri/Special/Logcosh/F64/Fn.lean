/-
The binary64 `logcosh` as MathriIR and its Lean model, around a kernel `ker` of the binary64 `exp` and a
kernel `K x c ≈ log x + c` (docs/logcosh64.md). On `a = |x|`:

    a < 2^-26          (a/2)·a
    a < 1/2            h + (e + a⁴·P(a²)),   h + e ≈ a²/2 with h exact
    a < 22             K(s, l/s),            s + l ≈ cosh a  (`Mathri.Special.Sech.chPairK`)
    a finite           a - log 2
    otherwise          a                     +∞, NaN
-/
module

public import Mathri.Special.Logcosh.F64.Data
public import Mathri.Special.Sech.F64.Fn
public import Mathri.Log.F64.Fn
public import Mathri.F64.Split
import Mathri.Special.Sech.F64.Run

@[expose] public section

namespace Mathri.Special.Logcosh.F64

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech FloatLib.Floats
open Mathri.Log (wLnH)
open Mathri.NoFma (hi hiIR)

/-- `1/2`, `2^-26` and `22`. -/
def wHalfL : Nat := 0x3fe0000000000000
def wTinyL : Nat := 0x3e50000000000000
def wBigL : Nat := 0x4036000000000000

/-- `P(w)`, `w2 = w·w`, by Estrin's scheme, the constant added last. -/
def estP (w w2 : Binary64) : Binary64 :=
  d64 Data.w0 + w * (((d64 Data.w1 + w * d64 Data.w2) + w2 * (d64 Data.w3 + w * d64 Data.w4)) +
    w2 * w2 * (((d64 Data.w5 + w * d64 Data.w6) + w2 * (d64 Data.w7 + w * d64 Data.w8)) +
      w2 * w2 * (d64 Data.w9 + w * d64 Data.w10)))

/-- The polynomial path, on the word split `a = h + l`. -/
def smallF (a : Binary64) : Binary64 :=
  let w := a * a
  let w2 := w * w
  let h := hi a 27
  h * h * d64 wHalf64 + ((a - h) * (a + h) * d64 wHalf64 + w2 * estP w w2)

/-- `a²/2`. -/
def tinyF (a : Binary64) : Binary64 := a * d64 wHalf64 * a

/-- `log(cosh a)` through the pair of `cosh a`. -/
def midF (ker : Ker64) (K : Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  K (f2sF (chPairK ker a)).1 ((f2sF (chPairK ker a)).2 / (f2sF (chPairK ker a)).1)

/-- `a - log 2`. -/
def bigF (a : Binary64) : Binary64 := a - d64 wLnH

/-- The model. -/
def lcF (ker : Ker64) (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wHalfL then
    if (absW x).toNat < wTinyL then tinyF (d64 (absW x).toNat) else smallF (d64 (absW x).toNat)
  else if (absW x).toNat < wBigL then midF ker K (d64 (absW x).toNat)
  else if (absW x).toNat < 0x7ff0000000000000 then bigF (d64 (absW x).toNat)
  else d64 (absW x).toNat

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `estP` on `[w2, w, …]`. -/
def estIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [w4, w2, w, …]
  .let_ "w4" (.mul64 (v# 0) (v# 0))
  (.add64 (.f64 Data.w0) (.mul64 (v# 2) (.add64
    (.add64 (.add64 (.f64 Data.w1) (.mul64 (v# 2) (.f64 Data.w2)))
      (.mul64 (v# 1) (.add64 (.f64 Data.w3) (.mul64 (v# 2) (.f64 Data.w4)))))
    (.mul64 (v# 0) (.add64
      (.add64 (.add64 (.f64 Data.w5) (.mul64 (v# 2) (.f64 Data.w6)))
        (.mul64 (v# 1) (.add64 (.f64 Data.w7) (.mul64 (v# 2) (.f64 Data.w8)))))
      (.mul64 (v# 0) (.add64 (.f64 Data.w9) (.mul64 (v# 2) (.f64 Data.w10)))))))))

/-- `smallF` on `a` on top of the context. -/
def smallIR : Exp (.f64 :: Γ) .f64 :=
  -- [ah, a, …]
  .let_ "ah" (.note (.rem "a^2/2 = h + e with h exact, from the upper half ah of a; plus a^4 P(a^2).")
    (hiIR (v# 0) 27))
  -- [w, ah, a, …]
  (.let_ "w" (.mul64 (v# 1) (v# 1))
  -- [w2, w, ah, a, …]
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  (.add64 (.mul64 (.mul64 (v# 2) (v# 2)) (.f64 wHalf64))
    (.add64 (.mul64 (.mul64 (.sub64 (v# 3) (v# 2)) (.add64 (v# 3) (v# 2))) (.f64 wHalf64))
      (.mul64 (v# 0) estIR)))))

/-- `tinyF` on `a`. -/
def tinyIR : Exp (.f64 :: Γ) .f64 :=
  .mul64 (.mul64 (v# 0) (.f64 wHalf64)) (v# 0)

/-- `midF` on `a`, around the kernel program `k` and the logarithm `KIR`. -/
def midIR (k : Ker64IR) (KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .unpack (hypIR k)
  -- [l, s, …]
  (.unpack (names := ["s", "l"]) chNormIR
  -- [c, l, s, …]
  (.let_ "c" (.note (.rem "cosh(a) = s + l: log(s) + l/s.") (.div64 (v# 0) (v# 1)))
  (.let_ "s" (v# 2) KIR)))

end

/-- The program around the kernel programs. -/
def lcFn (k : Ker64IR) (KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64) (name : String) : Fn1D :=
  ⟨name,
  -- [ax, x]
  .let_ "ax" (.note (.rem "log(cosh a), a = |x|.") (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  -- [a, ax, x]
  (.let_ "a" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 wHalfL)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 wTinyL)))
      (.note (.rem "\nTiny: a^2/2.") tinyIR)
      (.note (.rem "\nBelow 1/2: a polynomial.") smallIR))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 wBigL)))
      (.note (.rem "\nBelow 22: the logarithm of cosh(a) as a pair.") (midIR k KIR))
      (.ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
        (.note (.rem "\nFrom 22 on: a - log(2).") (.sub64 (v# 0) (.f64 wLnH)))
        (.note (.rem "\nInfinity and NaN.") (v# 0))))))⟩

/-! ## The program computes the model -/

theorem lcFn_run {k : Ker64IR} {ker : Ker64} (hk : k.Eval ker)
    {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64} {K : Binary64 → Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c)
    (name : String) (x : Binary64) : (lcFn k KIR name).run x = lcF ker K x := by
  unfold Ker64IR.Eval at hk
  unfold lcFn lcF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, smallIR, estIR, tinyIR, midIR, hypIR, chNormIR, f2sIR,
    scaleIR, hk, hK, Env.pushT, List.reverseAux, hiIR]
  rfl

end Mathri.Special.Logcosh.F64
