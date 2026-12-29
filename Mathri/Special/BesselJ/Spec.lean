/-
The promises of `j0`, `j1`, `y0` and `y1` in binary32: `J_n(x)`, and `Y_n(x)` for `x > 0`, the Bessel functions of the first and
the second kind of the orders 0 and 1, by their series (`Mathri.Special.BesselJ.jR`, `yR`; DLMF 10.2.2 and 10.8.1).

`J_n` is entire, `J_0` even and `J_1` odd: `J_0(±0) = 1`, `J_1(±0) = ±0`, `J_0(±∞) = +0`, `J_1(±∞) = ±0`. `Y_n(±0) = -∞`,
`Y_n(+∞) = +0`, and `x < 0`, where `Y_n` is not real, gives NaN, as NaN does.
-/
module

public import Mathri.Special.BesselJ.Real
public import Mathri.Pow.Spec
public import Mathri.F32.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.BesselJ

open FloatLib.Floats

/-- `1` and `-0`. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- The values of `J_n`, `n ≤ 1`, at NaN, `±∞` and `±0`. -/
def JEnds32 (n : ℕ) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = F32.zero32 ∧ f F32.ninf32 = (if n = 0 then F32.zero32 else nzero32) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = if n = 0 then one32 else x)

/-- Within `2^p` binary32 ulp of `J_n(x)` at every finite `x`, and the ends. -/
def JSpec32 (n : ℕ) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - jR n (F32.val x)| ≤ 2 ^ p * F32.ulp (jR n (F32.val x))) ∧ JEnds32 n f

/-- The values of `Y_n` at NaN, `±∞`, `±0` and below `0`. -/
def YEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = F32.zero32 ∧ ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.ninf32) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `Y_n(x)` at every finite `x > 0`, `-∞` only where that reaches beyond the largest finite
value, and the ends. -/
def YSpec32 (n : ℕ) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Pow.Close32 (f x) (yR n (F32.val x)) p) ∧ YEnds32 f

/-- A binary32 MathriIR function together with its `JSpec32`. -/
structure CertifiedJf (n : ℕ) where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : JSpec32 n fn.run p

/-- A binary32 MathriIR function together with its `YSpec32`. -/
structure CertifiedYf (n : ℕ) where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : YSpec32 n fn.run p

theorem jR_neg {n : ℕ} (hn : n ≤ 1) (x : ℝ) : jR n (-x) = (if n = 0 then 1 else -1) * jR n x := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · rw [jR_zero, jR_zero, neg_sq]; simp
  · rw [jR_one, jR_one, neg_sq]; simp; ring

end Mathri.Special.BesselJ
