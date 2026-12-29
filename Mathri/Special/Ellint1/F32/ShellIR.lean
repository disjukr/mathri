/-
The program around the core of an incomplete elliptic integral in binary32 (`Mathri.Special.Ellint1.F32.Shell`): `shF`
from `sin φ`, `cos φ` and the core `cor` of `(cos, 1 - k² sin², sin², k², 1 - k²)` as a C function; `ellF`, with the sine and the
cosine from two rows of a table for `2^-12 ≤ |φ| < 2^20` (`fst`) or from a binary64 `sin` and `cos`.
-/
module

public import Mathri.Special.Ellint1.F32.Shell
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Sin.Row Mathri.Special.Sincos FloatLib.Floats

/-- The core: `c, q, s2, m, m1`. -/
abbrev Cor := Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64

/-- The word without its sign. -/
def ax (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- The value from `s = sin x`, `c = cos x`. -/
def shF (cor : Cor) (x : Binary32) (s c m m1 : Binary64) : Binary32 :=
  if ax x < 0x3fc90fdb#32 then smF s (cor c (c * c + m1 * (s * s)) (s * s) m m1)
  else bgF (extF x) s c (cor (if c < d64 0 then -c else c) (c * c + m1 * (s * s)) (s * s) m m1) (cor (d64 0) m1 (d64 0x3ff0000000000000) m m1)

/-- A core as a program on `[m1, m, s2, q, c]`. -/
structure CorIR (cor : Cor) where
  name : String
  body : Exp [.f64, .f64, .f64, .f64, .f64] .f64
  ok : ∀ (pool : ℕ → Binary32) (c q s2 m m1 : Binary64),
    body.evalP pool (.cons m1 (.cons m (.cons s2 (.cons q (.cons c .nil))))) = cor c q s2 m m1

variable {Γ : List Ty} {cor : Cor}

def CorIR.at (C : CorIR cor) (c q s2 m m1 : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["c", "q", "s2", "m", "m1"]) C.name .dontCare C.body
    (.tcons c (.tcons q (.tcons s2 (.tcons m (.tcons m1 .tnil)))))

theorem CorIR.at_eval (C : CorIR cor) (pool : ℕ → Binary32) (c q s2 m m1 : Exp Γ .f64) (ρ : Env Γ) :
    (C.at c q s2 m m1).evalP pool ρ = cor (c.evalP pool ρ) (q.evalP pool ρ) (s2.evalP pool ρ) (m.evalP pool ρ) (m1.evalP pool ρ) :=
  C.ok pool _ _ _ _ _

/-- On `[m1, m, c, s, x]`. -/
def shBody (C : CorIR cor) : Exp [.f64, .f64, .f64, .f64, .f32] .f32 :=
  .let_ "s2" (.mul64 (v# 3) (v# 3)) <| .let_ "q" (.add64 (.mul64 (v# 3) (v# 3)) (.mul64 (v# 1) (v# 0))) <|
  -- [q, s2, m1, m, c, s, x]
  .ite (.ult (.and (.bits (v# 6)) (.word 0x7fffffff#32)) (.word 0x3fc90fdb#32))
    (.note (.rem "|phi| < pi/2.") <| .rnd (.mul64 (v# 5) (C.at (v# 4) (v# 0) (v# 1) (v# 3) (v# 2))))
    (.note (.rem "phi = n pi + r: 2n times the complete integral and the integral to r, whose sine is +-s.") <|
     .let_ "X" (.ext (v# 6)) <|
     .let_ "ca" (.ite (.lt64 (v# 5) (.f64 0)) (.neg64 (v# 5)) (v# 5)) <|
     .let_ "sr" (.ite (.lt64 (v# 6) (.f64 0)) (.neg64 (v# 7)) (v# 7)) <|
     .let_ "odd" (.ite (.lt64 (v# 7) (.f64 0)) (.f64 0x3ff0000000000000) (.f64 0)) <|
     -- [odd, sr, ca, X, q, s2, m1, m, c, s, x]
     .let_ "K" (C.at (.f64 0) (v# 6) (.f64 0x3ff0000000000000) (v# 7) (v# 6)) <|
     .let_ "A" (C.at (v# 3) (v# 5) (v# 6) (v# 8) (v# 7)) <|
     -- [A, K, odd, sr, ca, X, …]
     .let_ "n" (.let_ "xn" (v# 5) <| .let_ "o" (v# 3) nIR) <|
     .rnd (.add64 (.mul64 (.mul64 (.f64 0x4000000000000000) (v# 0)) (v# 2)) (.mul64 (v# 4) (v# 1))))

theorem shBody_eval (C : CorIR cor) (pool : ℕ → Binary32) (x : Binary32) (s c m m1 : Binary64) :
    (shBody C).evalP pool (.cons m1 (.cons m (.cons c (.cons s (.cons x .nil))))) = shF cor x s c m m1 := by
  unfold shBody shF smF bgF sgF nF nIR ax
  simp only [Exp.evalP, Env.get, CorIR.at_eval, decide_eq_true_eq]
  rfl

def shCall (nm : String) (C : CorIR cor) (x : Exp Γ .f32) (s c m m1 : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f32, .f64, .f64, .f64, .f64]) (params := ["x", "s", "c", "m", "m1"]) nm .dontCare (shBody C)
    (.tcons x (.tcons s (.tcons c (.tcons m (.tcons m1 .tnil)))))

theorem shCall_eval (nm : String) (C : CorIR cor) (pool : ℕ → Binary32) (x : Exp Γ .f32) (s c m m1 : Exp Γ .f64) (ρ : Env Γ) :
    (shCall nm C x s c m m1).evalP pool ρ =
      shF cor (x.evalP pool ρ) (s.evalP pool ρ) (c.evalP pool ρ) (m.evalP pool ρ) (m1.evalP pool ρ) :=
  shBody_eval C pool _ _ _ _ _

end Mathri.Special.Ellint1.F32
