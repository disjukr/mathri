/-
The series `P(a, x) = x·p(x)/a·Σ_{k ≥ 0} x^k/((a+1)…(a+k))`, cut after `x^N` (`ser_near`): the rest is at most
`x^(N+1)/((a+1)…(a+N)·(a+N+1-x))` relatively, for `x < a + N + 1`.
-/
module

public import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology Finset

/-- `(a+1)…(a+n)`. -/
def ris (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ris a n * (a + n + 1)

theorem ris_pos {a : ℝ} (ha : 0 < a) : ∀ n, 0 < ris a n
  | 0 => one_pos
  | n + 1 => mul_pos (ris_pos ha n) (by positivity)

/-- `Σ_{k ≤ N} x^k/((a+1)…(a+k))`. -/
noncomputable def serT (a x : ℝ) (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), x ^ k / ris a k

theorem serT_succ (a x : ℝ) (N : ℕ) : serT a x (N + 1) = serT a x N + x ^ (N + 1) / ris a (N + 1) := sum_range_succ _ _

theorem one_le_serT {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : ∀ N, 1 ≤ serT a x N
  | 0 => by simp [serT, ris]
  | N + 1 => by
    rw [serT_succ]
    have := one_le_serT ha hx N
    have := ris_pos ha (N + 1)
    have : 0 ≤ x ^ (N + 1) / ris a (N + 1) := by positivity
    linarith only [‹1 ≤ serT a x N›, this]

/-- The derivative of `x·p·x^k/((a+1)…(a+k))`. -/
private theorem term_der {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (k : ℕ) :
    HasDerivAt (fun t => t * dens a t * (t ^ k / ris a k)) ((a + k - t) * dens a t * (t ^ k / ris a k)) t := by
  refine ((hasDerivAt_xdens ht).mul ((hasDerivAt_pow k t).div_const _)).congr_deriv ?_
  have := (ris_pos ha k).ne'
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring

private theorem ser_der {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : ∀ N : ℕ,
    HasDerivAt (fun t => t * dens a t * serT a t N) (dens a t * (a - t * (t ^ N / ris a N))) t
  | 0 => by
    refine (term_der ha ht 0).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [serT]) |>.congr_deriv ?_
    simp [ris]; ring
  | N + 1 => by
    have h := (ser_der ha ht N).add (term_der ha ht (N + 1))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [serT_succ, Pi.add_apply]; ring
    · have := (ris_pos ha N).ne'
      have h2 : a + N + 1 ≠ 0 := by positivity
      simp only [ris]; push_cast; field_simp; ring

private theorem lim0 {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun t => t * dens a t * f t) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_xdens_zero ha).mul (hf.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at h1
  exact h1.congr' (eventually_nhdsWithin_of_forall fun t ht => by simp only; rw [xdens_eq ht])

private theorem cont_serT (a : ℝ) (N : ℕ) : Continuous (fun t => serT a t N) := by unfold serT; fun_prop

/-- **The series.** -/
theorem ser_near {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (N : ℕ) (hN : x < a + N + 1) :
    x * dens a x / a * serT a x N ≤ igamma a x ∧
      igamma a x - x * dens a x / a * serT a x N ≤ x ^ (N + 1) / (ris a N * (a + N + 1 - x)) * igamma a x := by
  have r0 := ris_pos ha N
  have d0 : 0 < a + N + 1 - x := by linarith only [hN]
  have h1 := le_zero (s := 1) ha hx (F := fun t => t * dens a t * serT a t N / a) (fun t ht => (ser_der ha ht.1 N).div_const a)
    (fun t ht => by
      have p := dens_pos ha ht.1
      have t0 := ht.1
      have e : dens a t - dens a t * (a - t * (t ^ N / ris a N)) / a = dens a t * (t * (t ^ N / ris a N)) / a := by
        field_simp; ring
      rw [e, one_mul]; positivity) (by simpa using (lim0 ha (cont_serT a N)).div_const a)
  have h2 := le_zero (s := -1) ha hx (F := fun t => t * dens a t * serT a t N / a +
      t * dens a t * (t ^ (N + 1) / ris a (N + 1)) * ((a + N + 1) / (a * (a + N + 1 - x))))
    (fun t ht => ((ser_der ha ht.1 N).div_const a).add ((term_der ha ht.1 (N + 1)).mul_const _))
    (fun t ht => by
      have p := dens_pos ha ht.1
      have t0 := ht.1
      have q : 0 < a + N + 1 := by positivity
      have e : -1 * (dens a t - (dens a t * (a - t * (t ^ N / ris a N)) / a +
          (a + ((N + 1 : ℕ) : ℝ) - t) * dens a t * (t ^ (N + 1) / ris a (N + 1)) * ((a + N + 1) / (a * (a + N + 1 - x))))) =
          dens a t * t ^ (N + 1) * (x - t) / (ris a N * a * (a + N + 1 - x)) := by
        simp only [ris]; push_cast; field_simp; ring
      rw [e]
      have := sub_nonneg.2 ht.2
      positivity) (by
      have l1 := (lim0 ha (cont_serT a N)).div_const a
      have l2 := (lim0 ha (f := fun t => t ^ (N + 1) / ris a (N + 1)) (by fun_prop)).mul_const ((a + N + 1) / (a * (a + N + 1 - x)))
      simpa using l1.add l2)
  have h3 := xdens_le_P ha hx
  have e1 : x * dens a x / a * serT a x N = x * dens a x * serT a x N / a := by ring
  refine ⟨by rw [e1]; linarith only [h1], ?_⟩
  have e2 : x * dens a x * (x ^ (N + 1) / ris a (N + 1)) * ((a + N + 1) / (a * (a + N + 1 - x))) =
      x ^ (N + 1) / (ris a N * (a + N + 1 - x)) * (x * dens a x / a) := by
    have q : a + N + 1 ≠ 0 := by positivity
    simp only [ris]; field_simp
  rw [e2] at h2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ x ^ (N + 1) / (ris a N * (a + N + 1 - x)))
  rw [e1]
  linarith only [h2, h4]

end Mathri.Special.GammaInc
