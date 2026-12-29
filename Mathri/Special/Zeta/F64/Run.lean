/-
The running sum of the terms of `zeta(s, q)`: `S` sums the leading parts `T`, whose rounding errors are exact for
terms that are not larger than the first (Fast2Sum), and `L` those errors and the small parts `W`. With all terms
together at most `B`, a step costs at most `0.0033·2^-53·B` (`Run.step`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The sum and its small part with one more term. -/
def addF (S L : Binary64) (P : Binary64 × Binary64 × Binary64) : Binary64 × Binary64 :=
  (S + P.1, L + ((P.1 - ((S + P.1) - S)) + P.2.1))

/-- `(S, L)` stands for `τ + ω`, the sums of the `T` and of the `W`, after `k` steps; `T0` is the first `T`. -/
structure Run (T0 τ ω B : ℝ) (k : ℕ) (S L : Binary64) : Prop where
  fS : Fin64 S
  fL : Fin64 L
  T0 : T0 ≤ val S
  τ0 : 0 ≤ τ
  aω : |ω| ≤ 16 / 10000 * τ
  hS : |val S - τ| ≤ k * (1 / 2 ^ 52 * B + 1 / 2 ^ 1000 * 2)
  err : |val S + val L - (τ + ω)| ≤ k * (33 / 10000 / 2 ^ 53 * B + 1 / 2 ^ 990)

theorem Run.start {T W : Binary64} (fT : Fin64 T) (fW : Fin64 W) (h0 : 0 ≤ val T) (aW : |val W| ≤ 16 / 10000 * val T) (B : ℝ) :
    Run (val T) (val T) (val W) B 0 T W :=
  ⟨fT, fW, le_rfl, h0, aW, by simp, by simp⟩

/-- **One more term.** -/
theorem Run.step {T0 τ ω B : ℝ} {k : ℕ} {S L T W : Binary64} {th : Binary64} (R : Run T0 τ ω B k S L) (hk : k ≤ 6)
    (h0 : 0 ≤ T0) (fT : Fin64 T) (fW : Fin64 W) (t0 : 0 ≤ val T) (aW : |val W| ≤ 16 / 10000 * val T) (le : val T ≤ T0)
    (hB : τ + val T ≤ B) (B1 : B ≤ 2 ^ 899) :
    Run T0 (τ + val T) (ω + val W) B (k + 1) (addF S L (T, W, th)).1 (addF S L (T, W, th)).2 := by
  obtain ⟨fS, fL, S0, τ0, aω, hS, err⟩ := R
  have k6 : (k : ℝ) ≤ 6 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have B0 : 0 ≤ B := by linarith only [hB, τ0, t0]
  have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have e2 : (1 : ℝ) / 2 ^ 1000 * 4 ≤ 1 / 2 ^ 990 := by norm_num
  have e3 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have e4 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 100 := by norm_num
  have big : ∀ x : ℝ, |x| ≤ 3 * B + 3 → |x| ≤ 2 ^ 1000 := fun x h => by
    have : (3 : ℝ) * 2 ^ 899 + 3 ≤ 2 ^ 1000 := by norm_num
    linarith only [h, this, B1]
  have hS' : |val S - τ| ≤ 6 / 2 ^ 52 * B + 1 / 2 ^ 1000 * 12 := hS.trans (by
    have := mul_le_mul_of_nonneg_right k6 (show 0 ≤ 1 / 2 ^ 52 * B + 1 / 2 ^ 1000 * 2 by positivity); linarith only [this])
  have err' : |val S + val L - (τ + ω)| ≤ 1 / 2 ^ 58 * B + 1 / 2 ^ 1000 * 6144 := err.trans (by
    have := mul_le_mul_of_nonneg_right k6 (show 0 ≤ 33 / 10000 / 2 ^ 53 * B + 1 / 2 ^ 990 by positivity)
    have n : (1 : ℝ) / 2 ^ 990 = 1 / 2 ^ 1000 * 1024 := by norm_num
    rw [n] at this ⊢; linarith only [this, B0])
  obtain ⟨s1, s2⟩ := abs_le.1 hS'
  have T0' : 0 ≤ val S := h0.trans S0
  have sB : val S + val T ≤ (1 + 6 / 2 ^ 52) * B + 1 / 2 ^ 1000 * 12 := by linarith only [s2, hB]
  obtain ⟨f1, v1, r1⟩ := op_add fS fT (big _ (by
    rw [abs_of_nonneg (add_nonneg T0' t0)]; linarith only [sB, B0, e1]))
  rw [abs_of_nonneg (add_nonneg T0' t0)] at r1
  have l1 : (2 : ℝ) ^ 899 * 2 + 100 ≤ 2 ^ (1000 : ℤ) := by norm_num
  have l1000 : B * 2 ≤ 2 ^ (1000 : ℤ) := by
    have : (2 : ℝ) ^ 899 * 2 ≤ 2 ^ (1000 : ℤ) := by norm_num
    linarith only [this, B1]
  obtain ⟨f2, v2⟩ := f2s fS fT f1 v1 t0 (.inl (le.trans S0)) (by linarith only [hB, S0, s2, l1000, t0, B0, τ0, B1, e1, l1])
    (by linarith only [hB, l1000, τ0, B0])
  have ev : |val (T - (S + T - S))| ≤ 101 / 100 / 2 ^ 53 * B + 1 / 2 ^ 1000 * 2 := by
    rw [v2, abs_sub_comm]; linarith only [r1, sB, B0, e3]
  obtain ⟨f3, -, r3⟩ := op_add f2 fW (big _ (by
    have := abs_add_le (val (T - (S + T - S))) (val W)
    linarith only [this, ev, aW, hB, τ0, B0, e1]))
  have a3 := abs_add_le (val (T - (S + T - S))) (val W)
  have b3 := abs_le_of_sub r3
  -- `L`
  have aL : |val L| ≤ 16 / 10000 * τ + 1 / 2 ^ 49 * B + 1 / 2 ^ 1000 * 6170 := by
    have t := abs_add_le (val S + val L - (τ + ω)) (ω - (val S - τ))
    rw [show val S + val L - (τ + ω) + (ω - (val S - τ)) = val L by ring] at t
    have t2 := abs_sub ω (val S - τ)
    linarith only [t, t2, err', hS', aω, B0]
  have a4 := abs_add_le (val L) (val (T - (S + T - S) + W))
  have a5 : |val L| + |val (T - (S + T - S) + W)| ≤ 1601 / 1000000 * B + 1 / 2 ^ 1000 * 6180 := by
    linarith only [aL, b3, a3, ev, aW, hB, B0, e3, τ0, t0]
  obtain ⟨f4, -, r4⟩ := op_add fL f3 (big _ (by
    have : (1 : ℝ) / 2 ^ 1000 * 6180 ≤ 1 := by norm_num
    linarith only [a4, a5, this, B0]))
  refine ⟨f1, f4, ?_, by linarith only [τ0, t0], ?_, ?_, ?_⟩
  · have := Model.roundAt_mono fmt (show val S ≤ val S + val T by linarith only [t0])
    rw [roundAt_of_onGrid (onGrid_val fS), ← v1] at this
    exact S0.trans this
  · have := abs_add_le ω (val W); linarith only [this, aω, aW]
  · have t := abs_add_le (val (S + T) - (val S + val T)) (val S - τ)
    rw [show val (S + T) - (val S + val T) + (val S - τ) = val (S + T) - (τ + val T) by ring] at t
    change |val (S + T) - _| ≤ _
    push_cast
    linarith only [t, r1, hS, sB, B0, e3]
  · change |val (S + T) + val (L + (T - (S + T - S) + W)) - _| ≤ _
    have t := abs_add_le (val (L + (T - (S + T - S) + W)) - (val L + val (T - (S + T - S) + W)))
      (val (T - (S + T - S) + W) - (val (T - (S + T - S)) + val W))
    have t2 := abs_add_le (val S + val L - (τ + ω)) (val (L + (T - (S + T - S) + W)) - (val L + val (T - (S + T - S) + W)) +
      (val (T - (S + T - S) + W) - (val (T - (S + T - S)) + val W)))
    rw [show val S + val L - (τ + ω) + (val (L + (T - (S + T - S) + W)) - (val L + val (T - (S + T - S) + W)) +
      (val (T - (S + T - S) + W) - (val (T - (S + T - S)) + val W))) =
      val (S + T) + val (L + (T - (S + T - S) + W)) - (τ + val T + (ω + val W)) by rw [v2]; ring] at t2
    push_cast
    have a6 : |val (T - (S + T - S)) + val W| ≤ 1601 / 1000000 * B + 1 / 2 ^ 1000 * 2 := by
      linarith only [a3, ev, aW, hB, τ0, B0]
    have n : (1 : ℝ) / 2 ^ 990 = 1 / 2 ^ 1000 * 1024 := by norm_num
    rw [n] at err ⊢
    linarith only [t, t2, err, r3, r4, a4, a5, a6, B0, e3]

end Mathri.Special.Zeta.F64
