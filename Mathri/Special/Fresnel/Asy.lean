/-
The asymptotic series of the auxiliary functions of the Fresnel integrals, with any number of terms: with
`A n = 1·3·5···(4n - 1)`,

    F_N(x) = ∑_{n < N} (-1)ⁿ·A n/(π^(2n+1)·x^(4n+1)),   G_N(x) = ∑_{n < N} (-1)ⁿ·(4n + 1)·A n/(π^(2n+2)·x^(4n+3)).

Of the two rests of `Mathri.Special.Fresnel.Real`, `r₁ = 0` and `r₂ = (-1)^N·A N/(πx²)^(2N)` (`rests`), so that from
`x₀` on the combinations change by at most `A N/(π^(2N)·x₀^(4N-1))` (`asy_near`).
-/
module

public import Mathri.Special.Fresnel.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Special.Fresnel

open _root_.Real Finset

/-- `1·3·5···(4n - 1)`. -/
def oddF : ℕ → ℕ
  | 0 => 1
  | n + 1 => oddF n * ((4 * n + 1) * (4 * n + 3))

noncomputable def asyF (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range N, (-1) ^ n * (oddF n : ℝ) / (π ^ (2 * n + 1) * x ^ (4 * n + 1))
noncomputable def asyG (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, (-1) ^ n * ((4 * n + 1) * (oddF n : ℝ)) / (π ^ (2 * n + 2) * x ^ (4 * n + 3))

private theorem dInv (k p : ℝ) (n : ℕ) {x : ℝ} (hp : p ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => k / (p * x ^ (n + 1))) (-(k * (n + 1)) / (p * x ^ (n + 2))) x := by
  have h := (hasDerivAt_const x k).div ((hasDerivAt_pow (n + 1) x).const_mul p) (mul_ne_zero hp (pow_ne_zero _ hx))
  refine h.congr_deriv ?_
  have h1 := pow_ne_zero (n + 1) hx
  field_simp
  push_cast
  ring_nf

/-- The rests of the series. -/
theorem rests (N : ℕ) {x : ℝ} (hx : x ≠ 0) : ∃ F' G' : ℝ, HasDerivAt (asyF N) F' x ∧ HasDerivAt (asyG N) G' x ∧
    F' + π * x * asyG N x = 0 ∧ G' - π * x * asyF N x + 1 = (-1) ^ N * oddF N / (π ^ (2 * N) * x ^ (4 * N)) := by
  have hπ := pi_pos.ne'
  induction N with
  | zero =>
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [asyF])
    · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [asyG])
    · simp [asyG]
    · simp [asyF, oddF]
  | succ N ih =>
    obtain ⟨F', G', h1, h2, h3, h4⟩ := ih
    have a := dInv ((-1) ^ N * (oddF N : ℝ)) (π ^ (2 * N + 1)) (4 * N) (pow_ne_zero _ hπ) hx
    have b := dInv ((-1) ^ N * ((4 * N + 1) * (oddF N : ℝ))) (π ^ (2 * N + 2)) (4 * N + 2) (pow_ne_zero _ hπ) hx
    have eF : asyF (N + 1) = fun x => asyF N x + (-1) ^ N * (oddF N : ℝ) / (π ^ (2 * N + 1) * x ^ (4 * N + 1)) := by
      funext y; exact sum_range_succ _ _
    have eG : asyG (N + 1) = fun x => asyG N x + (-1) ^ N * ((4 * N + 1) * (oddF N : ℝ)) / (π ^ (2 * N + 2) * x ^ (4 * N + 3)) := by
      funext y; exact sum_range_succ _ _
    refine ⟨_, _, by rw [eF]; exact h1.add a, by rw [eG]; exact h2.add b, ?_, ?_⟩
    · rw [eG, show ∀ p q r s : ℝ, p + q + r * (s + (-1) ^ N * ((4 * N + 1) * (oddF N : ℝ)) / (π ^ (2 * N + 2) * x ^ (4 * N + 3))) =
        (p + r * s) + (q + r * ((-1) ^ N * ((4 * N + 1) * (oddF N : ℝ)) / (π ^ (2 * N + 2) * x ^ (4 * N + 3)))) from fun p q r s => by ring, h3]
      push_cast
      have e1 : π ^ (2 * N + 2) = π ^ (2 * N + 1) * π := by ring
      have e2 : x ^ (4 * N + 3) = x ^ (4 * N + 2) * x := by ring
      rw [e1, e2]; field_simp; ring
    · rw [eF, show ∀ p q r s t : ℝ, p + q - r * (s + t) + 1 = (p - r * s + 1) + (q - r * t) from fun p q r s t => by ring, h4]
      push_cast [oddF]
      have e1 : π ^ (2 * N + 2) = π ^ (2 * N) * π * π := by ring
      have e2 : x ^ (4 * N + 2 + 2) = x ^ (4 * N) * x * x * x * x := by ring
      have e3 : π ^ (2 * N + 1) = π ^ (2 * N) * π := by ring
      have e4 : x ^ (4 * N + 1) = x ^ (4 * N) * x := by ring
      have e5 : π ^ (2 * (N + 1)) = π ^ (2 * N) * π * π := by ring
      have e6 : x ^ (4 * (N + 1)) = x ^ (4 * N) * x * x * x * x := by ring
      rw [e1, e2, e3, e4, e5, e6, pow_succ (-1 : ℝ) N]; field_simp; ring

/-- A function whose derivative is at most `K/t^(m+2)`. -/
private theorem tail_le {K a x : ℝ} {m : ℕ} (hK : 0 ≤ K) (ha : 0 < a) (hx : a ≤ x) {U d : ℝ → ℝ}
    (hU : ∀ t : ℝ, a ≤ t → HasDerivAt U (d t) t) (hd : ∀ t : ℝ, a ≤ t → |d t| ≤ K / t ^ (m + 2)) :
    |U x - U a| ≤ K / a ^ (m + 1) := by
  have t0 : ∀ t : ℝ, a ≤ t → 0 < t := fun t ht => ha.trans_le ht
  have dB : ∀ t : ℝ, a ≤ t → HasDerivAt (fun x : ℝ => K / (1 * x ^ (m + 1))) (-(K * (m + 1)) / (1 * t ^ (m + 2))) t :=
    fun t ht => dInv K 1 m one_ne_zero (t0 t ht).ne'
  have hle : ∀ t : ℝ, a ≤ t → |d t| ≤ K * (m + 1) / (1 * t ^ (m + 2)) := fun t ht => by
    refine (hd t ht).trans ?_
    rw [one_mul]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (t0 t ht).le _)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith only [mul_nonneg hK this]
  have hI : ∀ t ∈ interior (Set.Ici a), a ≤ t := fun t ht => interior_subset ht
  have m1 : AntitoneOn (fun x => U x + K / (1 * x ^ (m + 1))) (Set.Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun t ht => ((hU t ht).add (dB t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hU t (hI t ht)).add (dB t (hI t ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
    refine (le_of_eq ((hU t (hI t ht)).add (dB t (hI t ht))).deriv).trans ?_
    rw [neg_div]; linarith only [(abs_le.1 (hle t (hI t ht))).2]
  have m2 : MonotoneOn (fun x => U x - K / (1 * x ^ (m + 1))) (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun t ht => ((hU t ht).sub (dB t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hU t (hI t ht)).sub (dB t (hI t ht))).differentiableAt.differentiableWithinAt) fun t ht => ?_
    refine le_trans ?_ (ge_of_eq ((hU t (hI t ht)).sub (dB t (hI t ht))).deriv)
    rw [neg_div]; linarith only [(abs_le.1 (hle t (hI t ht))).1]
  have a1 := m1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have a2 := m2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [one_mul] at a1 a2
  have b0 : 0 ≤ K / x ^ (m + 1) := div_nonneg hK (pow_nonneg (t0 x hx).le _)
  rw [abs_le]; constructor <;> linarith only [a1, a2, b0]

/-- **From `a` on**, the series are as good as at `a` but for the integral of the rest. -/
theorem asy_near {N : ℕ} (hN : 1 ≤ N) {a x E : ℝ} (ha : 0 < a) (hx : a ≤ x) (h : Near (asyF N) (asyG N) E a) :
    Near (asyF N) (asyG N) (E + oddF N / π ^ (2 * N) / a ^ (4 * N - 1)) x := by
  obtain ⟨m, hm⟩ : ∃ m, 4 * N = m + 2 := ⟨4 * N - 2, by omega⟩
  have hK : (0 : ℝ) ≤ oddF N / π ^ (2 * N) := div_nonneg (Nat.cast_nonneg _) (pow_nonneg pi_pos.le _)
  have bd : ∀ t : ℝ, a ≤ t → ∀ s : ℝ, |s| ≤ 1 →
      |(-1) ^ N * oddF N / (π ^ (2 * N) * t ^ (4 * N)) * s| ≤ oddF N / π ^ (2 * N) / t ^ (m + 2) := fun t ht s hs => by
    have t0 : 0 < t := ha.trans_le ht
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (oddF N) : (0 : ℝ) ≤ _),
      abs_of_pos (mul_pos (pow_pos pi_pos _) (pow_pos t0 _)), ← hm, div_div]
    exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (mul_pos (pow_pos pi_pos _) (pow_pos t0 _)).le) hs
  choose! F' G' r using fun t : ℝ => rests N (x := t)
  have t0 : ∀ t : ℝ, a ≤ t → t ≠ 0 := fun t ht => (ha.trans_le ht).ne'
  have n1 := tail_le (m := m) hK ha hx (U := US (asyF N) (asyG N)) (d := fun t => (-1) ^ N * oddF N / (π ^ (2 * N) * t ^ (4 * N)) *
      sin (π / 2 * t ^ 2)) (fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := r t (t0 t ht)
    refine (hasDerivAt_US h1 h2).congr_deriv ?_
    rw [h3, h4]; ring) (fun t ht => bd t ht _ (abs_sin_le_one _))
  have n2 := tail_le (m := m) hK ha hx (U := UC (asyF N) (asyG N)) (d := fun t => (-1) ^ N * oddF N / (π ^ (2 * N) * t ^ (4 * N)) *
      cos (π / 2 * t ^ 2)) (fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := r t (t0 t ht)
    refine (hasDerivAt_UC h1 h2).congr_deriv ?_
    rw [h3, h4]; ring) (fun t ht => bd t ht _ (abs_cos_le_one _))
  rw [show m + 1 = 4 * N - 1 by omega] at n1 n2
  have t1 := abs_sub_le (US (asyF N) (asyG N) x) (US (asyF N) (asyG N) a) (1 / 2)
  have t2 := abs_sub_le (UC (asyF N) (asyG N) x) (UC (asyF N) (asyG N) a) (1 / 2)
  exact ⟨by linarith only [t1, n1, h.1], by linarith only [t2, n2, h.2]⟩

end Mathri.Special.Fresnel
