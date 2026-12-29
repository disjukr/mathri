/-
The promises of `jn` and `yn` in binary32: `J_n(x)` and, for `x > 0`, `Y_n(x)`, the Bessel functions of the first and the second kind of
every integer order `n` of C's `int` (32 bits), `J_{-n} = (-1)^n·J_n` and `Y_{-n} = (-1)^n·Y_n` (`Mathri.Special.BesselN.jZ`, `yZ`; DLMF
10.4.1). The zeros accumulate with `n` and no one knows how near a binary32 comes to one, so the accuracy is that of
`Mathri.Promise.Cond`, with the condition number in `x` (`n` is exact).

The special values, `s = (-1)^n` for `n < 0` and 1 otherwise:

    J_0(±0) = 1, J_n(±0) and J_n(±∞) the zero with the sign of `s·x^n` (`+0` for even `n`)
    Y_n(±0) = -s·∞, Y_n(+∞) = +0, Y_n(x) = NaN for `x < 0`
    NaN for a NaN

The program sees `n` as a 64-bit word, sign-extended.
-/
module

public import Mathri.Special.BesselN.Order
public import Mathri.Special.BesselJ.Spec
public import Mathri.Promise.Cond

@[expose] public section

namespace Mathri.Special.BesselN

open FloatLib.Floats Mathri.Special.BesselJ

/-- The zero with the sign of `s·x^n`, `neg` the sign bit of `x`: negative for odd `n` where one of `x` and `n` is negative. -/
def zeroS (n : BitVec 32) (neg : Bool) : Binary32 :=
  if n.toNat % 2 = 1 ∧ neg ≠ decide (n.toInt < 0) then nzero32 else F32.zero32

/-- The values of `J_n` at NaN, `±∞` and `±0`. -/
def JnEnds32 (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  (∀ (x : Binary32) (n : BitVec 32), ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x (n.signExtend 64)) = true) ∧
  (∀ n : BitVec 32, f F32.inf32 (n.signExtend 64) = zeroS n false ∧ f F32.ninf32 (n.signExtend 64) = zeroS n true) ∧
  (∀ n : BitVec 32, f F32.zero32 (n.signExtend 64) = (if n = 0#32 then one32 else zeroS n false) ∧
    f nzero32 (n.signExtend 64) = if n = 0#32 then one32 else zeroS n true)

/-- Within `2^p·(1 + κ)` ulp of `J_n(x)`, `κ = |x·J_n'(x)/J_n(x)|`, at every finite `x ≠ 0` and every `n` of 32 bits, and the ends. -/
def JnSpec32 (f : Binary32 → BitVec 64 → Binary32) (p : ℤ) : Prop :=
  (∀ (x : Binary32) (n : BitVec 32), F32.Fin32 x → F32.val x ≠ 0 →
    F32.CondClose (f x (n.signExtend 64)) (jZ n.toInt (F32.val x)) |F32.val x * deriv (jZ n.toInt) (F32.val x)| p) ∧ JnEnds32 f

/-- The values of `Y_n` at NaN, `±∞`, `±0` and below `0`. -/
def YnEnds32 (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  (∀ (x : Binary32) (n : BitVec 32), ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x (n.signExtend 64)) = true) ∧
  (∀ n : BitVec 32, f F32.inf32 (n.signExtend 64) = F32.zero32 ∧ ExecFloat.Binary.isNaN (f F32.ninf32 (n.signExtend 64)) = true) ∧
  (∀ (x : Binary32) (n : BitVec 32), F32.Fin32 x → F32.val x = 0 →
    f x (n.signExtend 64) = if n.toNat % 2 = 1 ∧ n.toInt < 0 then F32.inf32 else F32.ninf32) ∧
  (∀ (x : Binary32) (n : BitVec 32), F32.Fin32 x → F32.val x < 0 → ExecFloat.Binary.isNaN (f x (n.signExtend 64)) = true)

/-- Within `2^p·(1 + κ)` ulp of `Y_n(x)`, `κ = |x·Y_n'(x)/Y_n(x)|`, at every finite `x > 0` and every `n` of 32 bits, an infinity only
where that reaches beyond the largest finite value, and the ends. -/
def YnSpec32 (f : Binary32 → BitVec 64 → Binary32) (p : ℤ) : Prop :=
  (∀ (x : Binary32) (n : BitVec 32), F32.Fin32 x → 0 < F32.val x →
    F32.CondClose (f x (n.signExtend 64)) (yZ n.toInt (F32.val x)) |F32.val x * deriv (yZ n.toInt) (F32.val x)| p) ∧ YnEnds32 f

/-- A binary32 MathriIR function together with its `JnSpec32`. -/
structure CertifiedJnf where
  fn : Mathri.IR.Fn2N
  p : ℤ
  theorem_ : String
  sound : JnSpec32 fn.run p

/-- A binary32 MathriIR function together with its `YnSpec32`. -/
structure CertifiedYnf where
  fn : Mathri.IR.Fn2N
  p : ℤ
  theorem_ : String
  sound : YnSpec32 fn.run p

end Mathri.Special.BesselN
