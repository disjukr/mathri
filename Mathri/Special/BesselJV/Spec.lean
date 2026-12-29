/-
The promises of `jv(v, x)` and `yv(v, x)` in binary32: `J_v(x)` and `Y_v(x)`, the Bessel functions of the first and the second kind of a
real order `v` (`Mathri.Special.BesselJV.jV`, `yV`; DLMF 10.2.2, 10.2.3), for every binary32 `v` with `|v| ≤ 2^24` and every `x`, the order
first as in SciPy. Beyond `2^24` the result is a NaN: every binary32 there is an even integer, so that `v` cannot be meant to the last bit,
and next to `x = |v|` the values change with it by much more than their size.

The functions have zeros in `x`, next to which no bound in ulps alone is possible, so the promise is `F32.CondClose` (`_pNk`), within
`2^N·(1 + κ)` ulp, with `κ·|f|` the sum of `|v·∂f/∂v|` and `|x·∂f/∂x|`. The term of `x` alone is enough (`Strong32`).

The special values, for `|v| ≤ 2^24`:

    J_0(±0) = 1, J_v(±0) = 0 for `v > 0` and for integers `v < 0`, with the sign of `x` for an odd `v > 0` and the opposite for an odd `v < 0`;
    J_v(±0) = ±∞ for `v < 0` not an integer, with the sign of `Γ(v + 1)`
    J_v(x) for `x < 0`: `(-1)^v·J_v(|x|)` for an integer `v`, NaN otherwise; J_v(±∞) = ±0 likewise
    Y_v(±0) = -∞ for `v ≥ 0`, and for `v < 0` 0 if `v` is half an odd integer, otherwise ∓∞ with the sign of `-cos(πv)`
    Y_v(+∞) = +0, Y_v(x) = NaN for `x < 0`
    NaN for a NaN
-/
module

public import Mathri.Special.BesselJV.Real
public import Mathri.Special.BesselV.Spec

@[expose] public section

namespace Mathri.Special.BesselJV

open FloatLib.Floats Mathri.Special.BesselJ Mathri.Special.BesselV

/-- The orders of the domain. -/
def Ord32 (v : Binary32) : Prop := F32.Fin32 v ∧ |F32.val v| ≤ 2 ^ 24

/-- `v` is half an odd integer. -/
def IsHalf (v : ℝ) : Prop := ∃ n : ℤ, v = n + 1 / 2

/-- `J_v` at 0, at `±∞`, where it is not real, out of the domain and at NaN. -/
def JvEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  -- `x = ±0`
  (∀ v x : Binary32, Ord32 v → F32.Fin32 x → F32.val x = 0 →
    (F32.val v = 0 → f v x = one32) ∧
    (IsOdd (F32.val v) → f v x = if 0 < F32.val v then x else if x = F32.zero32 then nzero32 else F32.zero32) ∧
    (F32.val v ≠ 0 → ¬ IsOdd (F32.val v) → (0 < F32.val v ∨ IsInt (F32.val v)) → f v x = F32.zero32) ∧
    (F32.val v < 0 → ¬ IsInt (F32.val v) → f v x = if 0 < Real.Gamma (F32.val v + 1) then F32.inf32 else F32.ninf32)) ∧
  -- `x` infinite
  (∀ v : Binary32, Ord32 v → (IsOdd (F32.val v) → F32.val v < 0 → f v F32.inf32 = nzero32) ∧
    (¬ IsOdd (F32.val v) ∨ 0 ≤ F32.val v → f v F32.inf32 = F32.zero32) ∧ (IsOdd (F32.val v) → 0 < F32.val v → f v F32.ninf32 = nzero32) ∧
    (IsInt (F32.val v) → ¬ IsOdd (F32.val v) ∨ F32.val v < 0 → f v F32.ninf32 = F32.zero32)) ∧
  -- not real, out of the domain, NaN
  (∀ v x : Binary32, Ord32 v → ¬ IsInt (F32.val v) → x = F32.ninf32 ∨ F32.Fin32 x ∧ F32.val x < 0 → ExecFloat.Binary.isNaN (f v x) = true) ∧
  (∀ v x : Binary32, ¬ Ord32 v → ExecFloat.Binary.isNaN (f v x) = true) ∧
  (∀ v x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f v x) = true)

/-- `Y_v` at 0, at `+∞`, where it is not real, out of the domain and at NaN. -/
def YvEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ v x : Binary32, Ord32 v → F32.Fin32 x → F32.val x = 0 →
    (0 ≤ F32.val v → f v x = F32.ninf32) ∧
    (F32.val v < 0 → IsHalf (F32.val v) → f v x = F32.zero32 ∨ f v x = nzero32) ∧
    (F32.val v < 0 → ¬ IsHalf (F32.val v) → f v x = if 0 < Real.cos (Real.pi * F32.val v) then F32.ninf32 else F32.inf32)) ∧
  (∀ v : Binary32, Ord32 v → f v F32.inf32 = F32.zero32) ∧
  (∀ v x : Binary32, x = F32.ninf32 ∨ F32.Fin32 x ∧ F32.val x < 0 → ExecFloat.Binary.isNaN (f v x) = true) ∧
  (∀ v x : Binary32, ¬ Ord32 v → ExecFloat.Binary.isNaN (f v x) = true) ∧
  (∀ v x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f v x) = true)

/-- Within `2^p·(1 + κ)` ulp of `J_v(x)`, an infinity only where that reaches beyond the largest finite value, and the ends. -/
def JvSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ v x : Binary32, Ord32 v → F32.Fin32 x → IDom (F32.val v) (F32.val x) →
    F32.CondClose (f v x) (jV (F32.val v) (F32.val x)) (sens jV (F32.val v) (F32.val x)) p) ∧ JvEnds32 f

/-- Within `2^p·(1 + κ)` ulp of `Y_v(x)`, an infinity only where that reaches beyond the largest finite value, and the ends. -/
def YvSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ v x : Binary32, Ord32 v → F32.Fin32 x → 0 < F32.val x →
    F32.CondClose (f v x) (yV (F32.val v) (F32.val x)) (sens yV (F32.val v) (F32.val x)) p) ∧ YvEnds32 f

/-- **The error that a change of `x` alone causes** is enough: within `2^p·(ulp f + 2^-24·|x·∂f/∂x|)`. -/
def JvStrong32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ v x : Binary32, Ord32 v → F32.Fin32 x → IDom (F32.val v) (F32.val x) →
    F32.CondClose (f v x) (jV (F32.val v) (F32.val x)) (sensX jV (F32.val v) (F32.val x)) p
def YvStrong32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ v x : Binary32, Ord32 v → F32.Fin32 x → 0 < F32.val x →
    F32.CondClose (f v x) (yV (F32.val v) (F32.val x)) (sensX yV (F32.val v) (F32.val x)) p

/-- A binary32 MathriIR function together with its `JvSpec32`. -/
structure CertifiedJvf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : JvSpec32 fn.run p

/-- A binary32 MathriIR function together with its `YvSpec32`. -/
structure CertifiedYvf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : YvSpec32 fn.run p

theorem JvStrong32.spec {f : Binary32 → Binary32 → Binary32} {p : ℤ} (h : JvStrong32 f p) (e : JvEnds32 f) : JvSpec32 f p :=
  ⟨fun v x hv hx hd => (h v x hv hx hd).mono (sensX_nonneg _ _ _) (sensX_le _ _ _) le_rfl, e⟩

theorem YvStrong32.spec {f : Binary32 → Binary32 → Binary32} {p : ℤ} (h : YvStrong32 f p) (e : YvEnds32 f) : YvSpec32 f p :=
  ⟨fun v x hv hx hd => (h v x hv hx hd).mono (sensX_nonneg _ _ _) (sensX_le _ _ _) le_rfl, e⟩

end Mathri.Special.BesselJV
