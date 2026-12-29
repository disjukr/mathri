/-
The binary64 `gd` as MathriIR and its Lean model, around a kernel `ker` of the binary64 `exp`, with the
core `Mathri.Atan.a64Ker` of the binary64 arctangent (docs/gd64.md). On `a = |x|`:

    a < 2^-26      x
    a < 1/2        x + (x·x²)·P(x²)
    a < 38         sgn x · (π/2 - 2·K(q)),   q = e^-a as a pair,  K the core of `atan`
    otherwise      sgn x · π/2
    NaN            x
-/
module

public import Mathri.Special.Gd.F64.Data
public import Mathri.Special.Sech.F64.Fn
public import Mathri.Sinh.F64.TanhFn
public import Mathri.Atan.F64.Fn
public import Mathri.F64.Word
import Mathri.Special.Sech.F64.Run
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Special.Gd.F64

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech Mathri.Atan FloatLib.Floats

/-- `1/2`, `2^-26` and `38`. -/
def wHalfG : Nat := 0x3fe0000000000000
def wTinyG : Nat := 0x3e50000000000000
def wBigG : Nat := 0x4043000000000000

/-- `P(w)`, `w2 = w·w`, by Estrin's scheme, the constant added last. -/
def estP (w w2 : Binary64) : Binary64 :=
  d64 Data.w0 + w * (((d64 Data.w1 + w * d64 Data.w2) + w2 * (d64 Data.w3 + w * d64 Data.w4)) +
    w2 * w2 * (((d64 Data.w5 + w * d64 Data.w6) + w2 * (d64 Data.w7 + w * d64 Data.w8)) +
      w2 * w2 * ((d64 Data.w9 + w * d64 Data.w10) + w2 * d64 Data.w11)))

/-- The polynomial path. -/
def smallF (x : Binary64) : Binary64 :=
  x + x * (x * x) * estP (x * x) (x * x * (x * x))

/-- `e^-a` as a pair, from the kernel at `-a`. -/
def expPair (ker : Ker64) (a : Binary64) : Binary64 × Binary64 :=
  let r := ker (-a)
  let q := scaleF (d64 wOne64) r.2.2
  f2sF (r.1 * q, r.2.1 * q)

/-- `π/2 - 2·(H + L)`, rounded once at the end. -/
def combF (k : Binary64 × Binary64) : Binary64 :=
  let c := f2sF (d64 wPI2h, -(k.1 + k.1))
  c.1 + (c.2 + (d64 wPI2l - (k.2 + k.2)))

/-- `gd a` for `1/2 ≤ a < 38`. -/
def midF (W : A64Words) (ker : Ker64) (a : Binary64) : Binary64 :=
  combF (a64Ker W (expPair ker a).1 (expPair ker a).2)

/-- The model. -/
def gdF (W : A64Words) (ker : Ker64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wHalfG then
    if (absW x).toNat < wTinyG then x else smallF x
  else if (absW x).toNat < wBigG then a64Sgn (midF W ker (d64 (absW x).toNat)) x
  else if (absW x).toNat < 0x7ff0000000000001 then a64Sgn (d64 wPI2h) x
  else x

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
      (.mul64 (v# 0) (.add64 (.add64 (.f64 Data.w9) (.mul64 (v# 2) (.f64 Data.w10)))
        (.mul64 (v# 1) (.f64 Data.w11)))))))))

/-- `smallF` on `x` on top of the context. -/
def smallIR : Exp (.f64 :: Γ) .f64 :=
  -- [w, x, …]
  .let_ "w" (.note (.rem "x + x^3 P(x^2).") (.mul64 (v# 0) (v# 0)))
  -- [w2, w, x, …]
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  (.add64 (v# 2) (.mul64 (.mul64 (v# 2) (v# 1)) estIR)))

/-- `expPair` on `a` on top of the context. -/
def expPairIR (k : Ker64IR) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [na, a, …]
  .let_ "na" (.neg64 (v# 0))
  -- [sb, fl, th, na, a, …]
  (.unpack (names := ["th", "fl", "sb"]) k
  -- [q, sb, fl, th, …]
  (.let_ "q" (scaleIR (.f64 wOne64) (v# 0))
  (.unpack (.tcons (.mul64 (v# 3) (v# 0)) (.tcons (.mul64 (v# 2) (v# 0)) .tnil)) f2sIR)))

/-- `combF` on `[L, H, …]`. -/
def combIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (.tcons (.f64 wPI2h) (.tcons (.neg64 (.add64 (v# 1) (v# 1))) .tnil))
  -- [b, a, L, H, …]
  (.unpack f2sIR
  -- [e, s, b, a, L, H, …]
  (.add64 (v# 1) (.add64 (v# 0) (.sub64 (.f64 wPI2l) (.add64 (v# 4) (v# 4))))))

/-- `midF` on `a` on top of the context. -/
def midIR (W : A64Words) (k : Ker64IR) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "pi/2 - 2 arctan(e^-a).") <|
  -- [l, h, a, …]
  .unpack (names := ["h", "l"]) (expPairIR k)
  -- [L, H, l, h, a, …]
  (.unpack (names := ["H", "L"]) (a64KerIR W (v# 1) (v# 0)) combIR)

end

/-- The program around the kernel program `k`. -/
def gdFn (W : A64Words) (k : Ker64IR) (name : String) : Fn1D :=
  ⟨name,
  -- [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wHalfG)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTinyG)))
      (.note (.rem "\nTiny x.") (v# 2))
      (.note (.rem "\nBelow 1/2: a polynomial.") (.let_ "" (v# 2) smallIR)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wBigG)))
      (.note (.rem "\nBelow 38.") (thSgnIR (.let_ "a" (.ofBits64 (v# 0)) (midIR W k)) (v# 1)))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
        (.note (.rem "\nHuge x and infinities: pi/2.") (thSgnIR (.f64 wPI2h) (v# 1)))
        (.note (.rem "\nNaN.") (v# 2))))))⟩

/-! ## The program computes the model -/

private theorem smallIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    smallIR.evalP pool (.cons x ρ) = smallF x := by
  simp only [smallIR, estIR, Exp.evalP, Env.get, smallF, estP]

set_option maxRecDepth 20000 in
private theorem midIR_eval (pool : Nat → Binary32) {Γ : List Ty} {W : A64Words} {k : Ker64IR}
    {ker : Ker64} (hk : k.Eval ker) (a : Binary64) (ρ : Env Γ) :
    (midIR W k).evalP pool (.cons a ρ) = midF W ker a := by
  unfold Ker64IR.Eval at hk
  simp only [midIR, expPairIR, combIR, f2sIR, scaleIR, Exp.evalP, Env.get, hk, a64KerIR_eval, Env.pushT,
    List.reverseAux]
  rfl

set_option maxRecDepth 20000 in
theorem gdFn_run {W : A64Words} {k : Ker64IR} {ker : Ker64} (hk : k.Eval ker) (name : String)
    (x : Binary64) : (gdFn W k name).run x = gdF W ker x := by
  unfold gdFn gdF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, thSgnIR, decide_eq_true_eq, smallIR_eval, midIR_eval _ hk]
  simp only [BitVec.toNat_ofNat, show wHalfG % 2 ^ 64 = wHalfG by decide,
    show wTinyG % 2 ^ 64 = wTinyG by decide, show wBigG % 2 ^ 64 = wBigG by decide]
  rfl

end Mathri.Special.Gd.F64
