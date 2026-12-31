/-
The binary64 `invgd`, `asinh(tan x)` on `|x| < π/2`, as MathriIR and its Lean model (docs/invgd64.md). No
reduction and no `sin`: one quadrant, `a = |x|`,

    a < 0.79    a + (a·z)·P(z),                                z = a·a
    a < π/2     -K(m, c),  where m·(1 + c) = tan((π/2 - a)/2)

with `K m c ≈ log m + c` the kernel of the binary64 logarithm. Both arms are computed and one is selected.
`π/2 - a` is exact in double-double: `π/2 = pi2h + pi2l`, and `pi2h - a` is exact (Sterbenz). With
`vh + vl = π/2 - a` and `h = v²·H(v²)`, `tan(vh/2) = (vh/2)·(1 + h) = m + ml`. With `fu` the steps of
Estrin's schemes are fused (`maF`).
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

/-- `a + z·b`, fused if `fu`. -/
def maF (fu : Bool) (z b a : Binary64) : Binary64 :=
  if fu then ExecFloat.Binary.fma z b a else a + z * b

/-- `(P(z) - P(0))/z`, by Estrin's scheme. -/
def estP (fu : Bool) (z z2 z4 z8 : Binary64) : Binary64 :=
  (maF fu z8 (maF fu z4 (maF fu z2 (d64 Data.pw15) (maF fu z (d64 Data.pw14) (d64 Data.pw13))) (maF fu z2 (maF fu z (d64 Data.pw12) (d64 Data.pw11)) (maF fu z (d64 Data.pw10) (d64 Data.pw9)))) (maF fu z4 (maF fu z2 (maF fu z (d64 Data.pw8) (d64 Data.pw7)) (maF fu z (d64 Data.pw6) (d64 Data.pw5))) (maF fu z2 (maF fu z (d64 Data.pw4) (d64 Data.pw3)) (maF fu z (d64 Data.pw2) (d64 Data.pw1)))))

/-- `(H(w) - H(0))/w`, by Estrin's scheme. -/
def estH (fu : Bool) (w w2 w4 w8 : Binary64) : Binary64 :=
  (maF fu w8 (d64 Data.hw9) (maF fu w4 (maF fu w2 (maF fu w (d64 Data.hw8) (d64 Data.hw7)) (maF fu w (d64 Data.hw6) (d64 Data.hw5))) (maF fu w2 (maF fu w (d64 Data.hw4) (d64 Data.hw3)) (maF fu w (d64 Data.hw2) (d64 Data.hw1)))))

/-- `a + a³·P(a²)`, the constant of `P` added last. -/
def smallF (fu : Bool) (a : Binary64) : Binary64 :=
  let z := a * a
  let z2 := z * z
  let z4 := z2 * z2
  a + (a * z) * (d64 Data.pw0 + z * estP fu z z2 z4 (z4 * z4))

/-- The high part of `π/2 - a`. -/
def vhF (a : Binary64) : Binary64 := (d64 wPI2h - a) + d64 wPI2l

/-- The low part of `π/2 - a`. -/
def vlF (a : Binary64) : Binary64 := d64 wPI2l - (vhF a - (d64 wPI2h - a))

/-- `v²·H(v²)`. -/
def hF (fu : Bool) (v : Binary64) : Binary64 :=
  let w := v * v
  let w2 := w * w
  let w4 := w2 * w2
  w * (d64 Data.hw0 + w * estH fu w w2 w4 (w4 * w4))

/-- `tan(v/2)`. -/
def mF (fu : Bool) (v : Binary64) : Binary64 :=
  d64 wHalfI * v + d64 wHalfI * v * hF fu v

/-- What `mF` lost. -/
def mlF (fu : Bool) (v : Binary64) : Binary64 :=
  d64 wHalfI * v * hF fu v - (mF fu v - d64 wHalfI * v)

/-- The relative correction of `mF v` for `tan((v + l)/2)`. -/
def cF (fu : Bool) (v l : Binary64) : Binary64 :=
  (mlF fu v + d64 wHalfI * l * (d64 wOne64 + mF fu v * mF fu v)) / mF fu v

/-- `-log(tan((π/2 - a)/2))`. -/
def bigF (fu : Bool) (K : Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  -(K (mF fu (vhF a)) (cF fu (vhF a) (vlF a)))

/-- The model. -/
def igF (fu : Bool) (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wPiUp then
    a64Sgn (if (absW x).toNat < wSplit then smallF fu (d64 (absW x).toNat) else bigF fu K (d64 (absW x).toNat)) x
  else d64 wNanI

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `maF` in MathriIR. -/
def maIR (fu : Bool) (z b a : Exp Γ .f64) : Exp Γ .f64 :=
  if fu then .fma64 z b a else .add64 a (.mul64 z b)

/-- `estP` on `[z8, z4, z2, z, …]`. -/
def estPIR (fu : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  (maIR fu (v# 0) (maIR fu (v# 1) (maIR fu (v# 2) (.f64 Data.pw15) (maIR fu (v# 3) (.f64 Data.pw14) (.f64 Data.pw13))) (maIR fu (v# 2) (maIR fu (v# 3) (.f64 Data.pw12) (.f64 Data.pw11)) (maIR fu (v# 3) (.f64 Data.pw10) (.f64 Data.pw9)))) (maIR fu (v# 1) (maIR fu (v# 2) (maIR fu (v# 3) (.f64 Data.pw8) (.f64 Data.pw7)) (maIR fu (v# 3) (.f64 Data.pw6) (.f64 Data.pw5))) (maIR fu (v# 2) (maIR fu (v# 3) (.f64 Data.pw4) (.f64 Data.pw3)) (maIR fu (v# 3) (.f64 Data.pw2) (.f64 Data.pw1)))))

/-- `estH` on `[w8, w4, w2, w, …]`. -/
def estHIR (fu : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  (maIR fu (v# 0) (.f64 Data.hw9) (maIR fu (v# 1) (maIR fu (v# 2) (maIR fu (v# 3) (.f64 Data.hw8) (.f64 Data.hw7)) (maIR fu (v# 3) (.f64 Data.hw6) (.f64 Data.hw5))) (maIR fu (v# 2) (maIR fu (v# 3) (.f64 Data.hw4) (.f64 Data.hw3)) (maIR fu (v# 3) (.f64 Data.hw2) (.f64 Data.hw1)))))

/-- `smallF` on `a` on top of the context. -/
def smallIR (fu : Bool) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Below 0.79: a + a^3 P(a^2).") <|
  -- [z, a, …]
  .let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
  (.let_ "z4" (.mul64 (v# 0) (v# 0))
  (.let_ "z8" (.mul64 (v# 0) (v# 0))
  -- [z8, z4, z2, z, a, …]
  (.add64 (v# 4) (.mul64 (.mul64 (v# 4) (v# 3))
    (.add64 (.f64 Data.pw0) (.mul64 (v# 3) (estPIR fu))))))))

/-- `hF` on `v` on top of the context. -/
def hIR (fu : Bool) : Exp (.f64 :: Γ) .f64 :=
  -- [w, v, …]
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  (.let_ "w8" (.mul64 (v# 0) (v# 0))
  (.mul64 (v# 3) (.add64 (.f64 Data.hw0) (.mul64 (v# 3) (estHIR fu)))))))

/-- `bigF` on `[s, a, …]`, `s` the other arm. -/
def bigIR (fu : Bool) (KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "From 0.79: -log(tan(v/2)), v = pi/2 - a as vh + vl.") <|
  -- [uh, s, a, …]
  .let_ "uh" (.sub64 (.f64 wPI2h) (v# 1))
  -- [vh, uh, s, a, …]
  (.let_ "vh" (.add64 (v# 0) (.f64 wPI2l))
  -- [vl, vh, uh, …]
  (.let_ "vl" (.sub64 (.f64 wPI2l) (.sub64 (v# 0) (v# 1)))
  -- [h, vl, vh, …]
  (.let_ "h" (.let_ "v" (v# 1) (hIR fu))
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
def igFn (fu : Bool) (KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64) (name : String) : Fn1D :=
  ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits64 (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- [s, a, ax, ux, x]
  (.let_ "s" (smallIR fu)
  -- [b, s, a, ax, ux, x]
  (.let_ "b" (bigIR fu KIR)
  -- [r, b, s, a, ax, ux, x]
  (.let_ "r" (.ite (.ult (v# 3) (.word (BitVec.ofNat 64 wSplit))) (v# 1) (v# 0))
  (.ite (.ult (v# 4) (.word (BitVec.ofNat 64 wPiUp))) (thSgnIR (v# 0) (v# 5))
    (.note (.rem "\nOutside (-pi/2, pi/2), and NaN.")
      (.flag .invalid (v# 6) (.ofBits64 (.word (BitVec.ofNat 64 wNanI)))))))))))⟩

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32) {Γ : List Ty} {fu : Bool}

private theorem smallIR_eval (a : Binary64) (ρ : Env Γ) :
    (smallIR fu).evalP pool (.cons a ρ) = smallF fu a := by
  cases fu <;> simp only [smallIR, estPIR, maIR, maF, Exp.evalP, Env.get, smallF, estP,
    Bool.false_eq_true, ↓reduceIte]

private theorem hIR_eval (v : Binary64) (ρ : Env Γ) : (hIR fu).evalP pool (.cons v ρ) = hF fu v := by
  cases fu <;> simp only [hIR, estHIR, maIR, maF, Exp.evalP, Env.get, hF, estH,
    Bool.false_eq_true, ↓reduceIte]

set_option maxRecDepth 20000 in
private theorem bigIR_eval {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64}
    {K : Binary64 → Binary64 → Binary64}
    (hK : ∀ {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c) (s a : Binary64) (ρ : Env Γ) :
    (bigIR fu KIR).evalP pool (.cons s (.cons a ρ)) = bigF fu K a := by
  simp only [bigIR, Exp.evalP, Env.get, hIR_eval, hK]
  rfl

end

set_option maxRecDepth 20000 in
theorem igFn_run {fu : Bool} {KIR : ∀ {Δ : List Ty}, Exp (.f64 :: .f64 :: Δ) .f64}
    {K : Binary64 → Binary64 → Binary64}
    (hK : ∀ (pool : Nat → Binary32) {Δ : List Ty} (x c : Binary64) (ρ : Env Δ),
      (KIR (Δ := Δ)).evalP pool (.cons x (.cons c ρ)) = K x c) (name : String) (x : Binary64) :
    (igFn fu KIR name).run x = igF fu K x := by
  unfold igFn igF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, thSgnIR, decide_eq_true_eq, smallIR_eval, bigIR_eval _ (hK _)]
  simp only [BitVec.toNat_ofNat, show wSplit % 2 ^ 64 = wSplit by decide,
    show wPiUp % 2 ^ 64 = wPiUp by decide]
  rfl

end Mathri.Special.Invgd.F64
