/-
From the residual of an approximation to its error. `y > 0` solves `x·(x·y')' = (x² + v²)·y`, `z` is the approximation,
`q = z/y`, `P = y²·x·q' = y·x·z' - z·x·y'`; then `x·P' = y·ρ` for the residual `ρ` of `z`. Given `|ρ| ≤ ε·q·y·g`,
`|P| ≤ Q·ε·w·y²` where `q ≤ Q`, for a `w` with `x·(w·y²)' ≤ -g·y²` if `P` starts from 0 at `∞` (`barI`), `≥ g·y²` if it starts
from 0 at 0 (`bar0`). With `w = -x·H'` and `H → 0`, `q → 1` at `∞` this gives `|q - 1| ≤ ε·H/(1 - ε·max H)` (`near_one`).
-/
module

public import Mathri.Special.BesselV.Lim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Set Filter Topology

/-- `P` from 0 at `∞`. -/
theorem barI {P P' W W' : ℝ → ℝ} {x₀ : ℝ} (hP : ∀ x, x₀ ≤ x → HasDerivAt P (P' x) x) (hW : ∀ x, x₀ ≤ x → HasDerivAt W (W' x) x)
    (h : ∀ x, x₀ ≤ x → |P' x| ≤ -W' x) (lP : Tendsto P atTop (𝓝 0)) (lW : Tendsto W atTop (𝓝 0)) {x : ℝ} (hx : x₀ ≤ x) :
    |P x| ≤ W x := by
  have a := ge_limI (fun y hy => (hW y hy).sub (hP y hy)) (fun y hy => by linarith only [(abs_le.1 (h y hy)).1]) (lW.sub lP) hx
  have b := ge_limI (fun y hy => (hW y hy).add (hP y hy)) (fun y hy => by linarith only [(abs_le.1 (h y hy)).2]) (lW.add lP) hx
  simp only [Pi.sub_apply, Pi.add_apply, sub_zero, add_zero] at a b
  exact abs_le.2 ⟨by linarith only [b], by linarith only [a]⟩

/-- `P` from 0 at 0. -/
theorem bar0 {P P' W W' : ℝ → ℝ} (hP : ∀ x, 0 < x → HasDerivAt P (P' x) x) (hW : ∀ x, 0 < x → HasDerivAt W (W' x) x)
    (h : ∀ x, 0 < x → |P' x| ≤ W' x) (lP : Tendsto P (𝓝[>] 0) (𝓝 0)) (lW : Tendsto W (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    |P x| ≤ W x := by
  have a := le_lim0 (fun y hy => (hP y hy).sub (hW y hy)) (fun y hy => by linarith only [(abs_le.1 (h y hy)).2]) (lP.sub lW) hx
  have b := le_lim0 (fun y hy => ((hP y hy).add (hW y hy)).neg) (fun y hy => by linarith only [(abs_le.1 (h y hy)).1]) (lP.add lW).neg hx
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_zero, add_zero, neg_zero] at a b
  exact abs_le.2 ⟨by linarith only [b], by linarith only [a]⟩

/-- `q` near its limit 1, from a bound of `q'` by a bound of `q`. -/
theorem near_one {S : Set ℝ} (up : ∀ x ∈ S, ∀ y, x ≤ y → y ∈ S) {q q' H w : ℝ → ℝ} {ε M : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ x ∈ S, HasDerivAt q (q' x) x) (hH : ∀ x ∈ S, HasDerivAt H (-w x) x) (lq : Tendsto q atTop (𝓝 1))
    (lH : Tendsto H atTop (𝓝 0)) (hM : ∀ x ∈ S, H x ≤ M) (H0 : ∀ x ∈ S, 0 ≤ H x) (h1 : ε * M < 1) (bd : ∃ B, ∀ x ∈ S, q x ≤ B)
    (h : ∀ Q, 0 ≤ Q → (∀ x ∈ S, q x ≤ Q) → ∀ x ∈ S, |q' x| ≤ Q * ε * w x) {x : ℝ} (hx : x ∈ S) :
    |q x - 1| ≤ ε * H x / (1 - ε * M) := by
  have step : ∀ Q, 0 ≤ Q → (∀ x ∈ S, q x ≤ Q) → ∀ x ∈ S, |q x - 1| ≤ Q * ε * H x := fun Q h0 hQ x hx => by
    refine barI (P := fun x => q x - 1) (W := fun x => Q * ε * H x) (x₀ := x) (fun y hy => (hq y (up x hx y hy)).sub_const 1)
      (fun y hy => (hH y (up x hx y hy)).const_mul (Q * ε)) (fun y hy => ?_) ?_ ?_ le_rfl
    · rw [mul_neg, neg_neg]; exact h Q h0 hQ y (up x hx y hy)
    · simpa using lq.sub_const 1
    · simpa using lH.const_mul (Q * ε)
  obtain ⟨B, hB⟩ := bd
  have hne : (q '' S).Nonempty := ⟨_, mem_image_of_mem q hx⟩
  have hb : BddAbove (q '' S) := ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hB y hy⟩
  have hm : (0 : ℝ) < 1 - ε * M := sub_pos.2 h1
  set Q := max (sSup (q '' S)) 0
  have hQ : ∀ y ∈ S, q y ≤ Q := fun y hy => (le_csSup hb (mem_image_of_mem q hy)).trans (le_max_left _ _)
  have Q0 : 0 ≤ Q := le_max_right _ _
  have M0 : 0 ≤ M := (H0 x hx).trans (hM x hx)
  have s := step Q Q0 hQ
  have k : Q ≤ 1 + Q * (ε * M) := by
    refine max_le (csSup_le hne ?_) (by positivity)
    rintro _ ⟨y, hy, rfl⟩
    have := (abs_le.1 (s y hy)).2
    have := mul_le_mul_of_nonneg_left (hM y hy) (mul_nonneg Q0 hε)
    linarith
  have k2 : Q ≤ 1 / (1 - ε * M) := by rw [le_div_iff₀ hm]; linarith only [k]
  refine (s x hx).trans ?_
  have := mul_le_mul_of_nonneg_right k2 (mul_nonneg hε (H0 x hx))
  rw [div_mul_eq_mul_div, one_mul] at this
  rwa [← mul_assoc] at this

/-- A continuous function with a limit at `∞` is bounded from any point on. -/
theorem bdd_Ici {q : ℝ → ℝ} {x₀ l : ℝ} (hc : ContinuousOn q (Ici x₀)) (hl : Tendsto q atTop (𝓝 l)) : ∃ B, ∀ x, x₀ ≤ x → q x ≤ B := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hl.eventually_lt_const (lt_add_one l))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x₀) (b := X)).bddAbove_image (hc.mono Icc_subset_Ici_self)
  refine ⟨max B (l + 1), fun x hx => ?_⟩
  rcases le_total x X with h | h
  · exact (hB (mem_image_of_mem q ⟨hx, h⟩)).trans (le_max_left _ _)
  · exact (hX x h).le.trans (le_max_right _ _)

end Mathri.Special.BesselV
