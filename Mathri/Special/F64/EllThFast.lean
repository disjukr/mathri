/-
The angle of the fast path of the incomplete elliptic integrals: `ς·(x + σ·d)` in a pair, `d` the shift in a pair (`fTh`,
`fTh_near`). The products with `τ = σς` are exact, or below the last bit by far.
-/
module

public import Mathri.Special.F64.EllScale
import Mathri.F64.TwoSum
import Mathri.Special.F64.RootScale
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `xs + τ·d`. -/
def fTh (xs τ : Binary64) (d : Pair) : Pair :=
  let r := t2s xs (τ * d.1)
  (r.1, r.2 + τ * d.2)

/-- A product with `±1` or `±2^-530`. -/
theorem tau_mul {τ y : Binary64} {ς σ : ℝ} (hς : ς = 1 ∨ ς = 1 / 2 ^ 530) (hσ : σ = 1 ∨ σ = -1) (fτ : Fin64 τ) (vτ : val τ = σ * ς) (fy : Fin64 y) (hy : |val y| ≤ 64) :
    Fin64 (τ * y) ∧ |val (τ * y) - σ * ς * val y| ≤ 1 / 2 ^ 900 := by
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  have ς0 : 0 < ς ∧ ς ≤ 1 := by rcases hς with q | q <;> rw [q] <;> norm_num
  have m : |val τ * val y| = ς * |val y| := by rw [vτ, abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1]
  have b : |val τ * val y| ≤ 64 := by
    rw [m]; have := mul_le_mul ς0.2 hy (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f, v, -⟩ := op_mul fτ fy (b.trans (by norm_num))
  refine ⟨f, ?_⟩
  have ex : OnGrid (ς * val y) → |val (τ * y) - σ * ς * val y| ≤ 1 / 2 ^ 900 := fun g => by
    have g' : OnGrid (val τ * val y) := by
      rw [vτ]
      rcases hσ with q | q
      · rw [q, one_mul]; exact g
      · rw [q, show -1 * ς * val y = -(ς * val y) by ring]; exact onGrid_neg g
    rw [v, roundAt_of_onGrid g', vτ, sub_self, abs_zero]; positivity
  rcases hς with q | q
  · exact ex (by rw [q, one_mul]; exact onGrid_val fy)
  · by_cases h : (2 : ℝ) ^ (-400 : ℤ) ≤ |val y|
    · refine ex ?_
      have := RootFaithful.onGrid_scale_down (onGrid_val fy) (m := -530) h (by norm_num)
      rwa [show (2 : ℝ) ^ (-530 : ℤ) = 1 / 2 ^ 530 by norm_num, mul_comm, ← q] at this
    · have r := rerr (val τ * val y)
      rw [← v, m] at r
      rw [← vτ]
      refine r.trans ?_
      have h' := (not_le.1 h).le
      have := mul_le_mul_of_nonneg_left h' ς0.1.le
      rw [q] at this ⊢
      have z : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 530 * 2 ^ (-400 : ℤ)) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
      linarith only [this, z]

/-- **The angle.** `Θ = X + σΔ`. -/
theorem fTh_near {xs τ : Binary64} {d : Pair} {ς σ X Δ e s Θ : ℝ} (hς : ς = 1 ∨ ς = 1 / 2 ^ 530) (hσ : σ = 1 ∨ σ = -1) (fx : Fin64 xs) (vx : val xs = ς * X)
    (X0 : 0 < X) (X1 : ς * X ≤ 2 ^ 500) (fτ : Fin64 τ) (vτ : val τ = σ * ς) (f1 : Fin64 d.1) (f2 : Fin64 d.2) (h1 : |val d.1| ≤ 66 / 100 * s) (h2 : |val d.2| ≤ 1 / 2 ^ 52 * s)
    (s0 : 1 / 2 ^ 100 ≤ s) (s1 : s ≤ 2) (hd : |val d.1 + val d.2 - Δ| ≤ e) (hΘ : Θ = X + σ * Δ) (hXΘ : X ≤ 3 * Θ) (hsΘ : s ≤ 2 * Θ) :
    Fin64 (fTh xs τ d).1 ∧ Fin64 (fTh xs τ d).2 ∧ |val (fTh xs τ d).1 + val (fTh xs τ d).2 - ς * Θ| ≤ ς * (e + 1 / 2 ^ 80 * Θ) ∧
      |val (fTh xs τ d).2| ≤ 1 / 2 ^ 49 * (ς * Θ) := by
  have ς0 : 0 < ς ∧ ς ≤ 1 ∧ 1 / 2 ^ 530 ≤ ς := by rcases hς with q | q <;> rw [q] <;> norm_num
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  have Θp : 1 / 2 ^ 101 ≤ Θ := by linarith only [s0, hsΘ, (by norm_num : (1 : ℝ) / 2 ^ 101 = 1 / 2 ^ 100 / 2)]
  have T0 : 1 / 2 ^ 700 ≤ ς * Θ := le_trans (by norm_num) (mul_le_mul ς0.2.2 Θp (by positivity) ς0.1.le)
  have sT : ς * s ≤ 2 * (ς * Θ) := by have := mul_le_mul_of_nonneg_left hsΘ ς0.1.le; linarith only [this]
  have xT : ς * X ≤ 3 * (ς * Θ) := by have := mul_le_mul_of_nonneg_left hXΘ ς0.1.le; linarith only [this]
  have x0 : 0 < ς * X := mul_pos ς0.1 X0
  obtain ⟨g1, e1⟩ := tau_mul hς hσ fτ vτ f1 (by linarith only [h1, s1])
  obtain ⟨g2, e2⟩ := tau_mul hς hσ fτ vτ f2 (by linarith only [h2, s1])
  have b1 : |σ * ς * val d.1| ≤ 66 / 100 * (ς * s) := by
    rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1]; have := mul_le_mul_of_nonneg_left h1 ς0.1.le; linarith only [this]
  have b2 : |σ * ς * val d.2| ≤ 1 / 2 ^ 52 * (ς * s) := by
    rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1]; have := mul_le_mul_of_nonneg_left h2 ς0.1.le; linarith only [this]
  have tiny : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 700) := by norm_num
  have tiny' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 700) := by norm_num
  have hz : |σ * ς * (val d.1 + val d.2 - Δ)| ≤ ς * e := by
    rw [abs_mul, abs_mul, σ1, one_mul, abs_of_pos ς0.1]; exact mul_le_mul_of_nonneg_left hd ς0.1.le
  have ss : ς * s ≤ 2 := by have := mul_le_mul ς0.2.1 s1 (by linarith only [s0, (by positivity : (0 : ℝ) < 1 / 2 ^ 100)]) zero_le_one; linarith only [this]
  have big : (2 : ℝ) ^ 500 + 8 ≤ 2 ^ 900 := by norm_num
  have ex : ς * Θ = ς * X + σ * ς * Δ := by rw [hΘ]; ring
  generalize hT : ς * Θ = T at *
  generalize ς * s = Y at *
  generalize ha1 : σ * ς * val d.1 = A1 at *
  generalize ha2 : σ * ς * val d.2 = A2 at *
  rw [show σ * ς * (val d.1 + val d.2 - Δ) = A1 + A2 - σ * ς * Δ by rw [← ha1, ← ha2]; ring] at hz
  rw [abs_le] at e1 e2 b1 b2 hz
  have p500 : (0 : ℝ) < 2 ^ 500 := by positivity
  obtain ⟨r1, r2, r3, r4⟩ := t2s_spec fx g1 (by rw [vx, abs_of_pos x0]; linarith only [X1, big])
    (by rw [abs_le]; constructor <;> linarith only [e1.1, e1.2, b1.1, b1.2, ss, big, tiny, T0, p500])
  have q := rerr (val xs + val (τ * d.1))
  rw [← r3] at q
  have m1 : |val xs + val (τ * d.1)| ≤ 5 * T := by
    rw [vx, abs_le]; constructor <;> linarith only [e1.1, e1.2, b1.1, b1.2, x0, xT, sT, tiny, T0]
  have q' := abs_le.1 q
  have l2 : |val (t2s xs (τ * d.1)).2| ≤ 6 / 2 ^ 53 * T := by
    rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, r4, m1, tiny', T0]
  have l2' := abs_le.1 l2
  have m2 : |val (t2s xs (τ * d.1)).2 + val (τ * d.2)| ≤ 11 / 2 ^ 53 * T := by
    rw [abs_le]; constructor <;> linarith only [l2'.1, l2'.2, e2.1, e2.2, b2.1, b2.2, sT, tiny, T0]
  have m3 : |val xs + val (τ * d.1)| ≤ 2 ^ 500 + 8 := by
    rw [vx, abs_le]; constructor <;> linarith only [e1.1, e1.2, b1.1, b1.2, x0, X1, ss, p500, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1)]
  have k1 : (1 : ℝ) / 2 ^ 900 ≤ 1 := by norm_num
  have k2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have k3 : (2 : ℝ) ^ 500 + 20 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨o1, -, o2⟩ := op_add r2 g2 (by
    rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, r4, m3, e2.1, e2.2, b2.1, b2.2, ss, k1, k2, k3, p500])
  have o2' := abs_le.1 o2
  change Fin64 (t2s xs (τ * d.1)).1 ∧ Fin64 ((t2s xs (τ * d.1)).2 + τ * d.2) ∧
    |val (t2s xs (τ * d.1)).1 + val ((t2s xs (τ * d.1)).2 + τ * d.2) - T| ≤ ς * (e + 1 / 2 ^ 80 * Θ) ∧ |val ((t2s xs (τ * d.1)).2 + τ * d.2)| ≤ 1 / 2 ^ 49 * T
  have m2' := abs_le.1 m2
  refine ⟨r1, o1, ?_, ?_⟩
  · rw [show ς * (e + 1 / 2 ^ 80 * Θ) = ς * e + 1 / 2 ^ 80 * T by rw [← hT]; ring, abs_le]
    constructor <;> linarith only [o2'.1, o2'.2, r4, vx, ex, hz.1, hz.2, m2, e1.1, e1.2, e2.1, e2.2, tiny, tiny', T0]
  · rw [abs_le]; constructor <;> linarith only [o2'.1, o2'.2, m2, m2'.1, m2'.2, tiny', T0]

end Mathri.Special.F64
