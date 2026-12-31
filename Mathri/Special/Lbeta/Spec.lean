/-
The promises of `lbeta`, `log B(a, b) = log(Γ(a)Γ(b)/Γ(a + b))` for `a, b > 0`, in binary32 and binary64.

`log B` is `0` on a curve through `(1, 1)`, and no nonzero bound of `|log B|` at the pairs of doubles next to that curve is known. So
the promise is `F32.CondClose` (`_pNk`), within `2^N·(1 + κ)` ulp, with `κ·|log B|` the sum of `|a·∂/∂a log B|` and `|b·∂/∂b log B|`
(`sens`). A stronger one holds (`Strong32`, `Strong64`): an ulp of the result or a fixed small error, whichever is larger: `2^-53` in
binary64, `2^-51` in binary32, which is below an ulp of every binary32 result of magnitude `2^-28` or more. It implies the promise, as
`sens ≥ 1` (`one_le_sens`).

At the special inputs the limits: `+∞` at a zero of either sign with a zero or a finite positive argument, `-∞` at `+∞` with
`+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN give NaN.
-/
module

public import Mathri.Special.Beta.Spec
public import Mathri.Special.Beta.Spec64
public import Mathri.Promise.Cond
import Mathri.Special.Lbeta.Sens
import Mathri.Special.CloseCond

@[expose] public section

namespace Mathri.Special.Lbeta

open FloatLib.Floats Mathri.Special.Beta

/-- `log B(a, b)`. -/
noncomputable def lbetaR (a b : ℝ) : ℝ := Real.log (betaR a b)

/-- `|a·∂/∂a log B(a, b)| + |b·∂/∂b log B(a, b)|`. -/
noncomputable def sens (a b : ℝ) : ℝ := |a * deriv (fun t => lbetaR t b) a| + |b * deriv (fun t => lbetaR a t) b|

theorem sens_nonneg (a b : ℝ) : 0 ≤ sens a b := by unfold sens; positivity

/-- Within `2^p·(1 + κ)` ulp of `log B(a, b)` for finite positive `a` and `b`, and the special inputs. -/
def Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a b : Binary64, Pos64 a → Pos64 b →
    F64.CondClose (f a b) (lbetaR (F64.val a) (F64.val b)) (sens (F64.val a) (F64.val b)) p) ∧ Ends64 F64.ninf64 f

/-- Within `2^p` ulp of `log B(a, b)`, or within `2^(p - 53)`, for finite positive `a` and `b`; `-∞` where a value within `2^p`
ulp lies beyond the largest finite one; and the special inputs. -/
def Strong64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ a b : Binary64, Pos64 a → Pos64 b → F64.Close64 (f a b) (lbetaR (F64.val a) (F64.val b)) p ∨
    (F64.Fin64 (f a b) ∧ |F64.val (f a b) - lbetaR (F64.val a) (F64.val b)| ≤ 2 ^ p * (1 / 2 ^ 53))) ∧ Ends64 F64.ninf64 f

/-- The special inputs of `lbetaf`. -/
def Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ a b : Binary32, (ExecFloat.Binary.isNaN a = true ∨ ExecFloat.Binary.isNaN b = true ∨ Neg32 a ∨ Neg32 b) →
    ExecFloat.Binary.isNaN (f a b) = true) ∧
  (∀ a b : Binary32, (Zero32 a ∧ b = F32.inf32 ∨ a = F32.inf32 ∧ Zero32 b) →
    ExecFloat.Binary.isNaN (f a b) = true) ∧
  (∀ a b : Binary32, (Zero32 a ∧ (Zero32 b ∨ Pos32 b) ∨ Pos32 a ∧ Zero32 b) → f a b = F32.inf32) ∧
  (∀ a b : Binary32, (a = F32.inf32 ∧ (b = F32.inf32 ∨ Pos32 b) ∨ Pos32 a ∧ b = F32.inf32) → f a b = F32.ninf32)

/-- Within `2^p·(1 + κ)` binary32 ulp of `log B(a, b)` for finite positive `a` and `b`, and the special inputs. -/
def Spec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a b : Binary32, Pos32 a → Pos32 b →
    F32.CondClose (f a b) (lbetaR (F32.val a) (F32.val b)) (sens (F32.val a) (F32.val b)) p) ∧ Ends32 f

/-- Within `2^p` binary32 ulp of `log B(a, b)`, or within `2^(p - 51)`, for finite positive `a` and `b`; `-∞` where a value within
`2^p` ulp lies beyond the largest finite one; and the special inputs. -/
def Strong32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ a b : Binary32, Pos32 a → Pos32 b → Pow.Close32 (f a b) (lbetaR (F32.val a) (F32.val b)) p ∨
    (F32.Fin32 (f a b) ∧ |F32.val (f a b) - lbetaR (F32.val a) (F32.val b)| ≤ 2 ^ p * (1 / 2 ^ 51))) ∧ Ends32 f

theorem Strong64.spec {f : Binary64 → Binary64 → Binary64} {p : ℤ} (h : Strong64 f p) : Spec64 f p := by
  refine ⟨fun a b ha hb => ?_, h.2⟩
  have hD : 1 ≤ sens (F64.val a) (F64.val b) := one_le_sens ha.2 hb.2
  have hp : (0 : ℝ) < 2 ^ p := zpow_pos (by norm_num) p
  rcases h.1 a b ha hb with h | ⟨h1, h2⟩
  · exact h.cond (by linarith only [hD])
  · refine .inl ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hp.le)⟩
    have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F64.ulp_ge (lbetaR (F64.val a) (F64.val b)))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    linarith only [hu, hD]

theorem Strong32.spec {f : Binary32 → Binary32 → Binary32} {p : ℤ} (h : Strong32 f p) : Spec32 f p := by
  refine ⟨fun a b ha hb => ?_, h.2⟩
  have hD : 1 ≤ sens (F32.val a) (F32.val b) := one_le_sens ha.2 hb.2
  have hp : (0 : ℝ) < 2 ^ p := zpow_pos (by norm_num) p
  rcases h.1 a b ha hb with h | ⟨h1, h2⟩
  · exact h.cond (by linarith only [hD])
  · refine .inl ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hp.le)⟩
    have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (F32.ulp_ge (lbetaR (F32.val a) (F32.val b)))
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    linarith only [hu, hD]

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Lbeta
