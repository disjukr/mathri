/-
The continued fraction of `Q` (`cfG`), unrolled, with one division, as a binary64 function and as a MathriIR expression; the
functions of `a` and `x` that the programs call (`Body2`, `call2`).
-/
module

public import Mathri.IR
public import Mathri.Special.GammaInc.Const

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The binary64 `n`, `n < 40`. -/
def cN (n : Nat) : Binary64 := ExecFloat.Binary.ofNatBits (wN n)

/-- `n` steps from the step `k` on of `y_(k+1) = (d + 2k + 1)·y_k - k(k - a)·y_(k-1)`, `D = x - a`, for the numerators
and the denominators, and the quotient. -/
def cfG (A D : Binary64) : (n k : ℕ) → (A0 A1 B0 B1 : Binary64) → Binary64
  | 0, _, _, A1, _, B1 => A1 / B1
  | n + 1, k, A0, A1, B0, B1 =>
    cfG A D n (k + 1) A1 ((D + cN (2 * k + 1)) * A1 - cN k * (cN k - A) * A0)
      B1 ((D + cN (2 * k + 1)) * B1 - cN k * (cN k - A) * B0)

def cfIR : (n k : ℕ) → {Γ : List Ty} → (A D A0 A1 B0 B1 : Var Γ .f64) → Exp Γ .f64
  | 0, _, _, _, _, _, A1, _, B1 => .div64 (.var A1) (.var B1)
  | n + 1, k, _, A, D, A0, A1, B0, B1 =>
    .let_ "b" (.add64 (.var D) (.f64 (wN (2 * k + 1)))) <|
    .let_ "c" (.mul64 (.f64 (wN k)) (.sub64 (.f64 (wN k)) (.var A.succ))) <|
    .let_ "p" (.sub64 (.mul64 (v# 1) (.var A1.succ.succ)) (.mul64 (v# 0) (.var A0.succ.succ))) <|
    .let_ "q" (.sub64 (.mul64 (v# 2) (.var B1.succ.succ.succ)) (.mul64 (v# 1) (.var B0.succ.succ.succ))) <|
    cfIR n (k + 1) A.succ.succ.succ.succ D.succ.succ.succ.succ A1.succ.succ.succ.succ (.succ .zero) B1.succ.succ.succ.succ
      .zero

theorem cfIR_eval (pool : Nat → Binary32) : ∀ (n k : ℕ) {Γ : List Ty} (A D A0 A1 B0 B1 : Var Γ .f64) (ρ : Env Γ),
    (cfIR n k A D A0 A1 B0 B1).evalP pool ρ =
      cfG (ρ.get A) (ρ.get D) n k (ρ.get A0) (ρ.get A1) (ρ.get B0) (ρ.get B1)
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, k, _, _, _, _, _, _, _, _ => cfIR_eval pool n (k + 1) _ _ _ _ _ _ _

/-- The convergent `n + 2`, a function of `a` and `x`. -/
def cfF (n : ℕ) (A X : Binary64) : Binary64 :=
  let D := X - A
  let B1 := D + cN 1
  let P := D + cN 3
  cfG A D n 2 (cN 1) P B1 (P * B1 - (cN 1 - A))

/-- A function of two binary64 arguments, `[x, a]`. -/
abbrev Body2 := Exp [.f64, .f64] .f64

def cfBody (n : ℕ) : Body2 :=
  .note (.rem "Legendre's continued fraction 1/(x+1-a - (1-a)/(x+3-a - 2(2-a)/(x+5-a - ...))) = p/q, by the") <|
  .note (.rem "recurrence of its convergents y' = (x - a + 2k + 1) y - k(k - a) y_.") <|
  .let_ "d" (.sub64 (v# 0) (v# 1)) <|
  .let_ "q1" (.add64 (v# 0) (.f64 (wN 1))) <|
  .let_ "p2" (.add64 (v# 1) (.f64 (wN 3))) <|
  .let_ "q2" (.sub64 (.mul64 (v# 0) (v# 1)) (.sub64 (.f64 (wN 1)) (v# 4))) <|
  .let_ "p1" (.f64 (wN 1)) <|
  cfIR n 2 (v5) (.succ (.succ (.succ (.succ .zero)))) .zero (.succ (.succ .zero)) (.succ (.succ (.succ .zero))) (.succ .zero)
where v5 : Var [.f64, .f64, .f64, .f64, .f64, .f64, .f64] .f64 := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))

/-- The body `b` as the C function `name` of `a` and `x`. -/
def call2 (name : String) (b : Body2) {Γ : List Ty} (A X : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["a", "x"]) name .dontCare b (.tcons A (.tcons X .tnil))

theorem call_cf (pool : Nat → Binary32) (name : String) (n : ℕ) {Γ : List Ty} (A X : Exp Γ .f64) (ρ : Env Γ) :
    (call2 name (cfBody n) A X).evalP pool ρ = cfF n (A.evalP pool ρ) (X.evalP pool ρ) :=
  cfIR_eval pool n 2 _ _ _ _ _ _ _

end Mathri.Special.GammaInc
