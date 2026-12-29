/-
The promises of `j0`, `j1`, `y0` and `y1` in binary64: `J_n(x)`, and `Y_n(x)` for `x > 0` (`Mathri.Special.BesselJ.jR`, `yR`),
within `2^p` ulp, subnormal arguments and results included.

`J_0(±0) = 1`, `J_1(±0) = ±0`, `J_0(±∞) = +0`, `J_1(±∞) = ±0`. `Y_n(±0) = -∞`, `Y_n(+∞) = +0`, and `x < 0`, where `Y_n` is not
real, gives NaN, as NaN does. `Y₁` leaves the finite range near 0.
-/
module

public import Mathri.Special.BesselJ.Real
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 FloatLib.Floats

/-- `1` and `-0`. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- The values of `J_n`, `n ≤ 1`, at NaN, `±∞` and `±0`. -/
def JEnds64 (n : ℕ) (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = zero64 ∧ f ninf64 = (if n = 0 then zero64 else nzero64) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = if n = 0 then one64 else x)

/-- Within `2^p` binary64 ulp of `J_n(x)` at every finite `x`, and the ends. -/
def JSpec64 (n : ℕ) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → Fin64 (f x) ∧ |val (f x) - jR n (val x)| ≤ 2 ^ p * ulp (jR n (val x))) ∧ JEnds64 n f

/-- The values of `Y_n` at NaN, `±∞`, `±0` and below `0`. -/
def YEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = zero64 ∧ ExecFloat.Binary.isNaN (f ninf64) = true ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = ninf64) ∧
  (∀ x : Binary64, Fin64 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `Y_n(x)` at every finite `x > 0`, `-∞` only where that reaches beyond the largest finite
value, and the ends. -/
def YSpec64 (n : ℕ) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → Close64 (f x) (yR n (val x)) p) ∧ YEnds64 f

theorem JSpec64.mono {k : ℕ} {f : Binary64 → Binary64} {m n : ℤ} (h : JSpec64 k f m) (hmn : m ≤ n) : JSpec64 k f n :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn)
    (le_trans (by positivity) (ulp_ge _)))⟩, h.2⟩

theorem YSpec64.mono {k : ℕ} {f : Binary64 → Binary64} {m n : ℤ} (h : YSpec64 k f m) (hmn : m ≤ n) : YSpec64 k f n :=
  ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩

/-- A binary64 MathriIR function together with its `JSpec64`. -/
structure CertifiedJ (n : ℕ) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : JSpec64 n fn.run p

/-- A binary64 MathriIR function together with its `YSpec64`. -/
structure CertifiedY (n : ℕ) where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : YSpec64 n fn.run p

end Mathri.Special.BesselJ.F64
