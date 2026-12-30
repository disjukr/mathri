/-
The sign check of a packed polynomial (`Mathri.Special.BetaincReg.nnP`) with its powers of two by shifts: the kernel evaluates no
power above `2^(2^24)`.
-/
module

public import Mathri.Special.BetaincReg.Dual

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Poly

/-- `mask` of `Mathri.Special.BetaincReg.Pack`. -/
def maskS (B K : ℕ) : ℕ := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 K) 1) (Nat.sub (Nat.shiftLeft 1 B) 1)) (B - 1)

/-- `nnP`. -/
def nnS (B D E T : ℕ) (P : Pk) : Bool := forceP P fun P =>
  Nat.blt P.d D && Nat.blt P.e E && Nat.blt P.m (Nat.shiftLeft 1 (B - 1)) &&
    match P.z with
    | .negSucc _ => false
    | .ofNat N => forceN (B * T) fun K => Nat.blt N (Nat.shiftLeft 1 K) && Nat.beq (Nat.land N (maskS B K)) 0

theorem nnS_eq (B D E T : ℕ) (P : Pk) : nnS B D E T P = nnP B D E T P := by
  have e : ∀ k, Nat.shiftLeft 1 k = 2 ^ k := fun k => by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  have m : ∀ T, maskS B (B * T) = mask B T := fun T => by
    unfold maskS mask
    rw [e, e, Nat.shiftLeft_eq', Nat.shiftLeft_eq, mul_comm]; rfl
  obtain ⟨z, a, d, g⟩ := P
  cases z <;> simp only [nnS, nnP, forceP_eq, forceN_eq, e, m]

/-- `hnn`. -/
def hnS (b : Bx) (T : ℕ) (H : HP) : Bool := forceH H fun H => nnS b.B b.D b.E T H.P

theorem hnS_spec {b : Bx} {f : ℝ → ℝ → ℝ → ℝ} {H : HP} {T : ℕ} (hH : IsH b f H) (h : hnS b T H = true) (hB : 0 < b.B) {x y z : ℝ}
    (hx : b.X.In x) (hy : b.Y.In y) (hz : b.Z.In z) : 0 ≤ f x y z := by
  refine hnn_spec hH (T := T) ?_ hB hx hy hz
  simpa only [hnS, hnn, forceH_eq, nnS_eq] using h

end Mathri.Special.BetaincReg
