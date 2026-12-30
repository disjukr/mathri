/-
The promises of `jn` and `yn` in binary64: those of `Mathri.Special.BesselN.Spec`, with binary64 in the place of binary32.
-/
module

public import Mathri.Special.BesselN.Order
public import Mathri.Special.BesselJ.F64.Spec
public import Mathri.Promise.Cond

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselJ.F64

/-- The zero with the sign of `s·x^n`, `neg` the sign bit of `x`: negative for odd `n` where one of `x` and `n` is negative. -/
def zeroS (n : BitVec 32) (neg : Bool) : Binary64 := if n.toNat % 2 = 1 ∧ neg ≠ decide (n.toInt < 0) then nzero64 else zero64

/-- The values of `J_n` at NaN, `±∞` and `±0`. -/
def JnEnds64 (f : Binary64 → BitVec 64 → Binary64) : Prop :=
  (∀ (x : Binary64) (n : BitVec 32), ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x (n.signExtend 64)) = true) ∧
  (∀ n : BitVec 32, f inf64 (n.signExtend 64) = zeroS n false ∧ f ninf64 (n.signExtend 64) = zeroS n true) ∧
  (∀ n : BitVec 32, f zero64 (n.signExtend 64) = (if n = 0#32 then one64 else zeroS n false) ∧
    f nzero64 (n.signExtend 64) = if n = 0#32 then one64 else zeroS n true)

/-- Within `2^p·(1 + κ)` ulp of `J_n(x)`, `κ = |x·J_n'(x)/J_n(x)|`, at every finite `x ≠ 0` and every `n` of 32 bits, and the ends. -/
def JnSpec64 (f : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  (∀ (x : Binary64) (n : BitVec 32), Fin64 x → val x ≠ 0 →
    CondClose (f x (n.signExtend 64)) (jZ n.toInt (val x)) |val x * deriv (jZ n.toInt) (val x)| p) ∧ JnEnds64 f

/-- The values of `Y_n` at NaN, `±∞`, `±0` and below `0`. -/
def YnEnds64 (f : Binary64 → BitVec 64 → Binary64) : Prop :=
  (∀ (x : Binary64) (n : BitVec 32), ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x (n.signExtend 64)) = true) ∧
  (∀ n : BitVec 32, f inf64 (n.signExtend 64) = zero64 ∧ ExecFloat.Binary.isNaN (f ninf64 (n.signExtend 64)) = true) ∧
  (∀ (x : Binary64) (n : BitVec 32), Fin64 x → val x = 0 →
    f x (n.signExtend 64) = if n.toNat % 2 = 1 ∧ n.toInt < 0 then inf64 else ninf64) ∧
  (∀ (x : Binary64) (n : BitVec 32), Fin64 x → val x < 0 → ExecFloat.Binary.isNaN (f x (n.signExtend 64)) = true)

/-- Within `2^p·(1 + κ)` ulp of `Y_n(x)`, `κ = |x·Y_n'(x)/Y_n(x)|`, at every finite `x > 0` and every `n` of 32 bits, an infinity only
where that reaches beyond the largest finite value, and the ends. -/
def YnSpec64 (f : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  (∀ (x : Binary64) (n : BitVec 32), Fin64 x → 0 < val x →
    CondClose (f x (n.signExtend 64)) (yZ n.toInt (val x)) |val x * deriv (yZ n.toInt) (val x)| p) ∧ YnEnds64 f

/-- A binary64 MathriIR function together with its `JnSpec64`. -/
structure CertifiedJn where
  fn : Mathri.IR.Fn2ND
  p : ℤ
  theorem_ : String
  sound : JnSpec64 fn.run p

/-- A binary64 MathriIR function together with its `YnSpec64`. -/
structure CertifiedYn where
  fn : Mathri.IR.Fn2ND
  p : ℤ
  theorem_ : String
  sound : YnSpec64 fn.run p

end Mathri.Special.BesselN.F64
