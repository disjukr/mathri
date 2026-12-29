/-
The promises of `iv(v, x)` and `kv(v, x)` in binary32: `I_v(x)` and `K_v(x)`, the modified Bessel functions of the first and the second kind
of a real order `v` (`Mathri.Special.BesselV.iV`, `kV`; DLMF 10.25.2, 10.32.9), for every binary32 `v` and `x`, the order first as in SciPy
and C++17.

`K_v` has no zero, but `I_v` has some for `v < 0`, and next to them, as for large arguments, where a last bit of `x` changes much, no bound in
ulps alone is possible. So the promise is `F32.CondClose` (`_pNk`), within `2^N·(1 + κ)` ulp, with `κ·|f|` the sum of `|v·∂f/∂v|` and
`|x·∂f/∂x|`. The term of `x` alone is enough (`Strong32`).

The special values:

    I_0(±0) = 1, I_v(±0) = 0 for `v > 0` and for integers `v < 0`, with the sign of `x` for an odd `v`;
    I_v(±0) = ±∞ for `v < 0` not an integer, with the sign of `Γ(v + 1)`
    I_v(x) for `x < 0`: `(-1)^v·I_v(|x|)` for an integer `v`, NaN otherwise; I_v(+∞) = +∞
    K_v(±0) = +∞, K_v(+∞) = +0, K_v(x) = NaN for `x < 0`
    I_{±∞}(x) = 0 and, for `x ≥ 0`, K_{±∞}(x) = +∞ for a finite `x`, NaN for an infinite one
    NaN for a NaN
-/
module

public import Mathri.Special.BesselV.IReal
public import Mathri.Special.BesselV.KReal
public import Mathri.Special.BesselJ.Spec
public import Mathri.Promise.Cond

@[expose] public section

namespace Mathri.Special.BesselV

open FloatLib.Floats Mathri.Special.BesselJ

/-- `|x·∂f/∂x|`, for a function of the order and `x`. -/
noncomputable def sensX (f : ℝ → ℝ → ℝ) (v x : ℝ) : ℝ := |x * deriv (f v) x|

/-- `|v·∂f/∂v| + |x·∂f/∂x|`; for `x < 0`, where only integers `v` have a value, the second term alone. -/
noncomputable def sens (f : ℝ → ℝ → ℝ) (v x : ℝ) : ℝ := (if 0 < x then |v * deriv (fun t => f t x) v| else 0) + sensX f v x

/-- `v` is an integer, and an odd one. -/
def IsInt (v : ℝ) : Prop := ∃ n : ℤ, v = n
def IsOdd (v : ℝ) : Prop := ∃ n : ℤ, v = n ∧ n % 2 = 1

/-- Where `I_v(x)` is a real number, 0 aside. -/
def IDom (v x : ℝ) : Prop := 0 < x ∨ x < 0 ∧ IsInt v

def Inf32 (x : Binary32) : Prop := x = F32.inf32 ∨ x = F32.ninf32

/-- `I_v` at 0, at `±∞`, where it is not real and at NaN. -/
def IvEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  -- `x = ±0`
  (∀ v x : Binary32, F32.Fin32 v → F32.Fin32 x → F32.val x = 0 →
    (F32.val v = 0 → f v x = one32) ∧
    (IsOdd (F32.val v) → f v x = x) ∧
    (F32.val v ≠ 0 → ¬ IsOdd (F32.val v) → (0 < F32.val v ∨ IsInt (F32.val v)) → f v x = F32.zero32) ∧
    (F32.val v < 0 → ¬ IsInt (F32.val v) → f v x = if 0 < Real.Gamma (F32.val v + 1) then F32.inf32 else F32.ninf32)) ∧
  -- `x` infinite
  (∀ v : Binary32, F32.Fin32 v → f v F32.inf32 = F32.inf32 ∧
    (IsOdd (F32.val v) → f v F32.ninf32 = F32.ninf32) ∧ (IsInt (F32.val v) → ¬ IsOdd (F32.val v) → f v F32.ninf32 = F32.inf32)) ∧
  -- `v` infinite
  (∀ v x : Binary32, Inf32 v → (F32.Fin32 x → f v x = F32.zero32) ∧ (Inf32 x → ExecFloat.Binary.isNaN (f v x) = true)) ∧
  -- not real, NaN
  (∀ v x : Binary32, F32.Fin32 v → ¬ IsInt (F32.val v) → x = F32.ninf32 ∨ F32.Fin32 x ∧ F32.val x < 0 → ExecFloat.Binary.isNaN (f v x) = true) ∧
  (∀ v x : Binary32, ExecFloat.Binary.isNaN v = true ∨ ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f v x) = true)

/-- `K_v` at 0, at `±∞`, where it is not real and at NaN. -/
def KvEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ v x : Binary32, ExecFloat.Binary.isNaN v = false → F32.Fin32 x → F32.val x = 0 → f v x = F32.inf32) ∧
  (∀ v : Binary32, F32.Fin32 v → f v F32.inf32 = F32.zero32) ∧
  (∀ v x : Binary32, Inf32 v → (F32.Fin32 x → 0 ≤ F32.val x → f v x = F32.inf32) ∧ (x = F32.inf32 → ExecFloat.Binary.isNaN (f v x) = true)) ∧
  (∀ v x : Binary32, x = F32.ninf32 ∨ F32.Fin32 x ∧ F32.val x < 0 → ExecFloat.Binary.isNaN (f v x) = true) ∧
  (∀ v x : Binary32, ExecFloat.Binary.isNaN v = true ∨ ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f v x) = true)

/-- Within `2^p·(1 + κ)` ulp of `I_v(x)`, an infinity only where that reaches beyond the largest finite value, and the ends. -/
def IvSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ v x : Binary32, F32.Fin32 v → F32.Fin32 x → IDom (F32.val v) (F32.val x) →
    F32.CondClose (f v x) (iV (F32.val v) (F32.val x)) (sens iV (F32.val v) (F32.val x)) p) ∧ IvEnds32 f

/-- Within `2^p·(1 + κ)` ulp of `K_v(x)`, an infinity only where that reaches beyond the largest finite value, and the ends. -/
def KvSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ v x : Binary32, F32.Fin32 v → F32.Fin32 x → 0 < F32.val x →
    F32.CondClose (f v x) (kV (F32.val v) (F32.val x)) (sens kV (F32.val v) (F32.val x)) p) ∧ KvEnds32 f

/-- **The error that a change of `x` alone causes** is enough: within `2^p·(ulp f + 2^-24·|x·∂f/∂x|)`. -/
def IvStrong32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ v x : Binary32, F32.Fin32 v → F32.Fin32 x → IDom (F32.val v) (F32.val x) →
    F32.CondClose (f v x) (iV (F32.val v) (F32.val x)) (sensX iV (F32.val v) (F32.val x)) p
def KvStrong32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  ∀ v x : Binary32, F32.Fin32 v → F32.Fin32 x → 0 < F32.val x →
    F32.CondClose (f v x) (kV (F32.val v) (F32.val x)) (sensX kV (F32.val v) (F32.val x)) p

/-- A binary32 MathriIR function together with its `IvSpec32`. -/
structure CertifiedIvf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : IvSpec32 fn.run p

/-- A binary32 MathriIR function together with its `KvSpec32`. -/
structure CertifiedKvf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : KvSpec32 fn.run p

theorem sensX_nonneg (f : ℝ → ℝ → ℝ) (v x : ℝ) : 0 ≤ sensX f v x := abs_nonneg _

theorem sensX_le (f : ℝ → ℝ → ℝ) (v x : ℝ) : sensX f v x ≤ sens f v x := by
  unfold sens; split_ifs
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [zero_add]

theorem IvStrong32.spec {f : Binary32 → Binary32 → Binary32} {p : ℤ} (h : IvStrong32 f p) (e : IvEnds32 f) : IvSpec32 f p :=
  ⟨fun v x hv hx hd => (h v x hv hx hd).mono (sensX_nonneg _ _ _) (sensX_le _ _ _) le_rfl, e⟩

theorem KvStrong32.spec {f : Binary32 → Binary32 → Binary32} {p : ℤ} (h : KvStrong32 f p) (e : KvEnds32 f) : KvSpec32 f p :=
  ⟨fun v x hv hx hd => (h v x hv hx hd).mono (sensX_nonneg _ _ _) (sensX_le _ _ _) le_rfl, e⟩

end Mathri.Special.BesselV
