/-
The binary64 `invgd`, `asinh(tan x)` on `|x| < π/2`, as MathriIR and its Lean model (docs/invgd64.md). No
reduction and no `sin`: one quadrant, `a = |x|`,

    a < 0.79    a + (a·z)·P(z),                                z = a·a
    a < π/2     -K(m, c),  where m·(1 + c) = tan((π/2 - a)/2)

with `K m c ≈ log m + c` the kernel of the binary64 logarithm. Both arms are computed and one is selected.
`π/2 - a` is exact in double-double: `π/2 = pi2h + pi2l`, and `pi2h - a` is exact (Sterbenz). With
`vh + vl = π/2 - a` and `h = v²·H(v²)`, `tan(vh/2) = (vh/2)·(1 + h) = m + ml`.
-/
module

public import Mathri.Special.Invgd.F64.Data
public import Mathri.Atan.F64.SpecWord
public import Mathri.Atan.F64.Kernel
public import Mathri.Sinh.F64.TanhFn
public import Mathri.F64.Word
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Sinh FloatLib.Floats

/-- `0.79`, the split, and the word after `pi2h`: the finite `|x| < π/2` are those below it. -/
def wSplit : Nat := 0x3fe947ae147ae148
def wPiUp : Nat := 0x3ff921fb54442d19
def wHalfI : Nat := 0x3fe0000000000000
def wNanI : Nat := 0x7ff8000000000000

/-- `(P(z) - P(0))/z`, by Estrin's scheme. -/
def estP (z z2 z4 z8 : Binary64) : Binary64 :=
  (((((d64 Data.pw1) + z * (d64 Data.pw2)) + z2 * ((d64 Data.pw3) + z * (d64 Data.pw4))) + z4 * (((d64 Data.pw5) + z * (d64 Data.pw6)) + z2 * ((d64 Data.pw7) + z * (d64 Data.pw8)))) + z8 * ((((d64 Data.pw9) + z * (d64 Data.pw10)) + z2 * ((d64 Data.pw11) + z * (d64 Data.pw12))) + z4 * (((d64 Data.pw13) + z * (d64 Data.pw14)) + z2 * (d64 Data.pw15))))

/-- `(H(w) - H(0))/w`, by Estrin's scheme. -/
def estH (w w2 w4 w8 : Binary64) : Binary64 :=
  (((((d64 Data.hw1) + w * (d64 Data.hw2)) + w2 * ((d64 Data.hw3) + w * (d64 Data.hw4))) + w4 * (((d64 Data.hw5) + w * (d64 Data.hw6)) + w2 * ((d64 Data.hw7) + w * (d64 Data.hw8)))) + w8 * (d64 Data.hw9))

/-- `a + a³·P(a²)`, the constant of `P` added last. -/
def smallF (a : Binary64) : Binary64 :=
  let z := a * a
  let z2 := z * z
  let z4 := z2 * z2
  a + (a * z) * (d64 Data.pw0 + z * estP z z2 z4 (z4 * z4))

/-- The high part of `π/2 - a`. -/
def vhF (a : Binary64) : Binary64 := (d64 wPI2h - a) + d64 wPI2l

/-- The low part of `π/2 - a`. -/
def vlF (a : Binary64) : Binary64 := d64 wPI2l - (vhF a - (d64 wPI2h - a))

/-- `v²·H(v²)`. -/
def hF (v : Binary64) : Binary64 :=
  let w := v * v
  let w2 := w * w
  let w4 := w2 * w2
  w * (d64 Data.hw0 + w * estH w w2 w4 (w4 * w4))

/-- `tan(v/2)`. -/
def mF (v : Binary64) : Binary64 :=
  d64 wHalfI * v + d64 wHalfI * v * hF v

/-- What `mF` lost. -/
def mlF (v : Binary64) : Binary64 :=
  d64 wHalfI * v * hF v - (mF v - d64 wHalfI * v)

/-- The relative correction of `mF v` for `tan((v + l)/2)`. -/
def cF (v l : Binary64) : Binary64 :=
  (mlF v + d64 wHalfI * l * (d64 wOne64 + mF v * mF v)) / mF v

/-- `-log(tan((π/2 - a)/2))`. -/
def bigF (K : Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  -(K (mF (vhF a)) (cF (vhF a) (vlF a)))

/-- The model. -/
def igF (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wPiUp then
    a64Sgn (if (absW x).toNat < wSplit then smallF (d64 (absW x).toNat) else bigF K (d64 (absW x).toNat)) x
  else d64 wNanI

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `estP` on `[z8, z4, z2, z, …]`. -/
def estPIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  (.add64 (.add64 (.add64 (.add64 (.f64 Data.pw1) (.mul64 (v# 3) (.f64 Data.pw2))) (.mul64 (v# 2) (.add64 (.f64 Data.pw3) (.mul64 (v# 3) (.f64 Data.pw4))))) (.mul64 (v# 1) (.add64 (.add64 (.f64 Data.pw5) (.mul64 (v# 3) (.f64 Data.pw6))) (.mul64 (v# 2) (.add64 (.f64 Data.pw7) (.mul64 (v# 3) (.f64 Data.pw8))))))) (.mul64 (v# 0) (.add64 (.add64 (.add64 (.f64 Data.pw9) (.mul64 (v# 3) (.f64 Data.pw10))) (.mul64 (v# 2) (.add64 (.f64 Data.pw11) (.mul64 (v# 3) (.f64 Data.pw12))))) (.mul64 (v# 1) (.add64 (.add64 (.f64 Data.pw13) (.mul64 (v# 3) (.f64 Data.pw14))) (.mul64 (v# 2) (.f64 Data.pw15)))))))

/-- `estH` on `[w8, w4, w2, w, …]`. -/
def estHIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  (.add64 (.add64 (.add64 (.add64 (.f64 Data.hw1) (.mul64 (v# 3) (.f64 Data.hw2))) (.mul64 (v# 2) (.add64 (.f64 Data.hw3) (.mul64 (v# 3) (.f64 Data.hw4))))) (.mul64 (v# 1) (.add64 (.add64 (.f64 Data.hw5) (.mul64 (v# 3) (.f64 Data.hw6))) (.mul64 (v# 2) (.add64 (.f64 Data.hw7) (.mul64 (v# 3) (.f64 Data.hw8))))))) (.mul64 (v# 0) (.f64 Data.hw9)))

/-- `smallF` on `a` on top of the context. -/
def smallIR : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Below 0.79: a + a^3 P(a^2).") <|
  -- [z, a, …]
  .let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
  (.let_ "z4" (.mul64 (v# 0) (v# 0))
  (.let_ "z8" (.mul64 (v# 0) (v# 0))
  -- [z8, z4, z2, z, a, …]
  (.add64 (v# 4) (.mul64 (.mul64 (v# 4) (v# 3))
    (.add64 (.f64 Data.pw0) (.mul64 (v# 3) estPIR)))))))

/-- `hF` on `v` on top of the context. -/
def hIR : Exp (.f64 :: Γ) .f64 :=
  -- [w, v, …]
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  (.let_ "w8" (.mul64 (v# 0) (v# 0))
  (.mul64 (v# 3) (.add64 (.f64 Data.hw0) (.mul64 (v# 3) estHIR))))))

/-- `bigF` on `[s, a, …]`, `s` the other arm. -/
def bigIR (KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "From 0.79: -log(tan(v/2)), v = pi/2 - a as vh + vl.") <|
  -- [uh, s, a, …]
  .let_ "uh" (.sub64 (.f64 wPI2h) (v# 1))
  -- [vh, uh, s, a, …]
  (.let_ "vh" (.add64 (v# 0) (.f64 wPI2l))
  -- [vl, vh, uh, …]
  (.let_ "vl" (.sub64 (.f64 wPI2l) (.sub64 (v# 0) (v# 1)))
  -- [h, vl, vh, …]
  (.let_ "h" (.let_ "v" (v# 1) hIR)
  -- [q, h, vl, vh, …]
  (.let_ "q" (.mul64 (.f64 wHalfI) (v# 2))
  -- [t, q, h, vl, vh, …]
  (.let_ "t" (.mul64 (v# 0) (v# 1))
  -- [m, t, q, h, vl, vh, …]
  (.let_ "m" (.add64 (v# 1) (v# 0))
  -- [ml, m, t, q, h, vl, vh, …]
  (.let_ "ml" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [c, ml, m, t, q, h, vl, vh, …]
  (.let_ "c" (.div64 (.add64 (v# 0) (.mul64 (.mul64 (.f64 wHalfI) (v# 5))
      (.add64 (.f64 wOne64) (.mul64 (v# 1) (v# 1))))) (v# 1))
  (.neg64 (.let_ "x" (v# 2) KIR))))))))))

end

/-- The program around the logarithm kernel `KIR`. -/
def igFn (KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64) (name : String) : Fn1D :=
  ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits64 (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- [s, a, ax, ux, x]
  (.let_ "s" smallIR
  -- [b, s, a, ax, ux, x]
  (.let_ "b" (bigIR KIR)
  -- [r, b, s, a, ax, ux, x]
  (.let_ "r" (.ite (.ult (v# 3) (.word (BitVec.ofNat 64 wSplit))) (v# 1) (v# 0))
  (.ite (.ult (v# 4) (.word (BitVec.ofNat 64 wPiUp))) (thSgnIR (v# 0) (v# 5))
    (.note (.rem "\nOutside (-pi/2, pi/2), and NaN.")
      (.flag .invalid (v# 6) (.ofBits64 (.word (BitVec.ofNat 64 wNanI)))))))))))⟩

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

private theorem smallIR_eval (a : Binary64) (ρ : Env Γ) :
    smallIR.evalP pool (.cons a ρ) = smallF a := by
  simp only [smallIR, estPIR, Exp.evalP, Env.get, smallF, estP]

private theorem hIR_eval (v : Binary64) (ρ : Env Γ) : hIR.evalP pool (.cons v ρ) = hF v := by
  simp only [hIR, estHIR, Exp.evalP, Env.get, hF, estH]

set_option maxRecDepth 20000 in
private theorem bigIR_eval {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64}
    {K : Binary64 → Binary64 → Binary64}
    (hK : ∀ {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c) (s a : Binary64) (ρ : Env Γ) :
    (bigIR KIR).evalP pool (.cons s (.cons a ρ)) = bigF K a := by
  simp only [bigIR, Exp.evalP, Env.get, hIR_eval, hK]
  rfl

end

set_option maxRecDepth 20000 in
theorem igFn_run {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64}
    {K : Binary64 → Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c) (name : String) (x : Binary64) :
    (igFn KIR name).run x = igF K x := by
  unfold igFn igF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, thSgnIR, decide_eq_true_eq, smallIR_eval, bigIR_eval _ (hK _)]
  simp only [BitVec.toNat_ofNat, show wSplit % 2 ^ 64 = wSplit by decide,
    show wPiUp % 2 ^ 64 = wPiUp by decide]
  rfl

end Mathri.Special.Invgd.F64
