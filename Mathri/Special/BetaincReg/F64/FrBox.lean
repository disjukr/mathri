/-
The boxes of the fractions of 21 and 24 steps, for the checks of `Mathri.Special.BetaincReg.F64.FracCheck`.
-/
module

public import Mathri.Special.BetaincReg.Boxes
public import Mathri.Special.BetaincReg.F64.FracCheck

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg PE

/-- `x0 = (2a + b - 1 - R)/(2a + b - 1 + R)`, `R = p/q`. -/
def frR (p q : ℤ) (A B K : PE) : BE :=
  ⟨A, B, K, add (mul (c (2 * q)) A) (add (mul (c q) B) (mul (c (-q - p)) K)), add (mul (c (2 * q)) A) (add (mul (c q) B) (mul (c (p - q)) K))⟩

/-- `a = l + u`, `b = 1/(1 + v)`. -/
def fr1B (f : PE → PE → PE → BE) (l : ℤ) : BE := f (mul (lin l 1 u) (o1 v)) (c 1) (o1 v)

/-- The boxes of fraction 1. -/
def fr1X : BE := fr1B (frR 34 5) 8

/-- The monotony and the comparison of `n` steps. -/
def frM (B D : ℕ) (q : BE) (n : ℕ) : Bool := monoS B D D (q.box B D) n 0
def frC (B D : ℕ) (q : BE) (n e : ℕ) : Bool := cmpS B D D (q.box B D) n e

theorem fr_tail {q : BE} {B D B' D' n e : ℕ} (hB : 0 < B) (hB' : 0 < B') (hn : 0 < n) (hm : frM B D q n = true) (hc : frC B' D' q n e = true) {w v α β x0 : ℝ}
    (hu : 0 ≤ w) (hv : 0 ≤ v) (hα : 0 < α) (hK : 0 < q.K.r w v) (hZ : 0 < q.Z.r w v) (h0 : 0 < x0) (eA : q.A.r w v = α * q.K.r w v)
    (eB : q.B.r w v = β * q.K.r w v) (eX : q.X.r w v = x0 * q.Z.r w v) {t : ℝ} (ht : 0 < t) (htx : t ≤ x0) :
    0 < qn α β t n ∧ |cn α β t n| ≤ 1 / 2 ^ e * qn α β t n ^ 2 := by
  unfold frM at hm
  unfold frC at hc
  rw [monoS_eq] at hm
  rw [cmpS_eq] at hc
  have h := box_tail (q.isBox B D D) (q.isBox B' D' D') hB hB' hn hm hc hu hv hα hK hZ h0 eA eB eX ht htx
  simpa using h

end Mathri.Special.BetaincReg.F64
