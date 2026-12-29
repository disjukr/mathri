/-
`E` of `nπ + σr` from the end of a run (`GRun.E_near`): `Θ·γ + σ(T - S·R·μ·Z)`, `γ = (Wₚ/a - A·h(μ))·P(μ)` with `A = 2^i·a` and
`Wₚ` the value of `W` before the last step. `γ` is `2E/π` up to the truncation, so it lies between `3/5` and `1` (`GRun.E_gamma`).
-/
module

public import Mathri.Special.Real.EllGaussFin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {m b₀ s a b U V C r r' W T μ σ Wp A t : ℝ} {i n : ℕ}

/-- `1 - ellW`. -/
noncomputable def ellH (μ : ℝ) : ℝ := μ * (1 / 2 + μ * (1 / 16 * μ ^ 0 + 1 / 32 * μ ^ 1 + 41 / 2048 * μ ^ 2 + 59 / 4096 * μ ^ 3))

theorem ellH_eq (μ : ℝ) : ellW μ = 1 - ellH μ := by unfold ellW ellH; ring

/-- The factor of the angle. -/
noncomputable def ellG (Wp a A μ : ℝ) : ℝ := (Wp / a - A * ellH μ) * ellP μ

/-- The factor of `sin·cos·μ`. -/
noncomputable def ellZ (Wp a A μ S2 : ℝ) : ℝ := A * ellY μ S2 + (Wp / a - A) * ellX μ S2

/-- The two parts of `gauJ` from the end. -/
private theorem part {J G Q P S X Y θ e ea c : ℝ} (hJ : |J - a * (θ * Q - S * Y)| ≤ a * (6 / 1000 * e * θ)) (hG : |a * G - (θ * P - S * X)| ≤ 61 / 1000 * e * θ)
    (p0 : 0 ≤ (2 : ℝ) ^ i) (hA : A = 2 ^ i * a) (hP : |(1 - ea) * P - Q| ≤ 1 / 16 * e) (θ0 : 0 ≤ θ) (A0 : 0 ≤ A) :
    |2 ^ i * J + a * c * G - (θ * ((A + c - A * ea) * P) - S * (A * Y + c * X))| ≤ (A * (685 / 10000) + |c| * (61 / 1000)) * e * θ := by
  have h1 := mul_le_mul_of_nonneg_left hJ p0
  rw [← abs_of_nonneg p0, ← abs_mul, abs_of_nonneg p0] at h1
  have h2 := mul_le_mul_of_nonneg_left hG (abs_nonneg c)
  rw [← abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hP (mul_nonneg A0 θ0)
  rw [← abs_of_nonneg (mul_nonneg A0 θ0), ← abs_mul, abs_of_nonneg (mul_nonneg A0 θ0)] at h3
  have := (abs_sub (2 ^ i * (J - a * (θ * Q - S * Y)) + c * (a * G - (θ * P - S * X))) (A * θ * ((1 - ea) * P - Q))).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · congr 1; rw [hA]; ring
  · rw [hA]; ring

/-- `E` at `π/2` and at the start's angle. -/
theorem GRun.E_parts (h : GRun b₀ r' i s a b U V C W T) (h₀ : b₀ ^ 2 = 1 - m) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 146 / 100000) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2)
    (hA : A = 2 ^ i * a) (hW : W = Wp - A * a * μ / 2) (ht : (A * (685 / 10000) + |Wp / a - A| * (61 / 1000)) * μ ^ 6 ≤ t) :
    |2 * incE m (π / 2) - π * ellG Wp a A μ| ≤ t * π ∧
      |incE m r' - (gAng s a U * ellG Wp a A μ + (T - a * s / U * (C / U) * μ * ellZ Wp a A μ ((a * s / U) ^ 2)))| ≤ t * gAng s a U := by
  have g := h.toGSt
  have a0 := g.a0
  have m8 : μ ≤ 1 / 8 := μ1.trans (by norm_num)
  have p2 : 0 ≤ π / 2 := by positivity
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have hP := ellW_err μ0 m8
  rw [ellH_eq] at hP
  have c1 : W - 2 ^ i * ((a ^ 2 + b ^ 2) / 2) = a * (Wp / a - A) := by
    rw [mul_sub, mul_div_cancel₀ _ a0.ne', hW, hA]; linear_combination 2 ^ i / 2 * hμ
  have gg : A + (Wp / a - A) - A * ellH μ = Wp / a - A * ellH μ := by ring
  constructor
  · have j := h.Jc
    have k := part (S := 0) (X := 0) (Y := 0) (c := Wp / a - A) (e := μ ^ 6) (θ := π / 2) (by
      have := gauJ_end' (φ := π / 2) a0 μ0 m8 hμ p2 le_rfl
      rw [cos_pi_div_two, mul_zero, zero_mul, zero_mul, sub_zero] at this
      rw [zero_mul, sub_zero]; exact this) (by
      have := gauG_end' (φ := π / 2) a0 μ0 m8 hμ p2 le_rfl
      rw [cos_pi_div_two, mul_zero, zero_mul, zero_mul, sub_zero] at this
      rw [zero_mul, sub_zero]; exact this) (show 0 ≤ (2 : ℝ) ^ i by positivity) hA hP p2 A0
    rw [← h.Gc, ← c1, ← j, ← incE_gau h₀, gg, zero_mul, sub_zero] at k
    change |_ - π / 2 * ellG Wp a A μ| ≤ _ at k
    have k' := abs_le.1 (k.trans (mul_le_mul_of_nonneg_right ht p2))
    rw [abs_le]; constructor <;> linarith only [k'.1, k'.2]
  · have j := h.J
    have e1 := gauJ_end' a0 μ0 m8 hμ g.ang_nonneg g.ang_le
    have e2 := gauG_end' a0 μ0 m8 hμ g.ang_nonneg g.ang_le
    rw [g.sin, g.cos] at e1 e2
    have k := part (c := Wp / a - A) (e := μ ^ 6) e1 e2 (show 0 ≤ (2 : ℝ) ^ i by positivity) hA hP g.ang_nonneg A0
    rw [← h.G, ← c1, gg] at k
    rw [incE_gau h₀, j]
    refine le_trans (le_of_eq ?_) (k.trans (mul_le_mul_of_nonneg_right ht g.ang_nonneg))
    congr 1; unfold ellG ellZ; ring

/-- The factor is `2E/π`. -/
theorem GRun.E_gamma (h : GRun b₀ r' i s a b U V C W T) (h₀ : b₀ ^ 2 = 1 - m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 146 / 100000) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2)
    (hA : A = 2 ^ i * a) (hW : W = Wp - A * a * μ / 2) (ht : (A * (685 / 10000) + |Wp / a - A| * (61 / 1000)) * μ ^ 6 ≤ t) (t1 : t ≤ 1 / 2 ^ 50) :
    3 / 5 ≤ ellG Wp a A μ ∧ ellG Wp a A μ ≤ 1 + 1 / 2 ^ 50 ∧ π / 2 * (ellG Wp a A μ - 1 / 2 ^ 50) ≤ incE m (π / 2) := by
  have e := (h.E_parts h₀ μ0 μ1 hμ hA hW ht).1
  have pp := pi_pos
  have p3 := pi_lt_d2
  have l := sin_le_incE m1 (show 0 ≤ π / 2 by positivity)
  rw [sin_pi_div_two] at l
  have u : incE m (π / 2) ≤ π / 2 := by

    have c : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop
    have := integral_mono_on (a := 0) (b := π / 2) (by positivity) (c.intervalIntegrable (μ := MeasureTheory.volume) _ _) (g := fun _ => (1 : ℝ)) (by simp)
      fun θ _ => Real.sqrt_le_one.2 (by have := mul_nonneg m0 (sq_nonneg (sin θ)); linarith only [this])
    simpa [incE] using this
  have e := abs_le.1 (e.trans (mul_le_mul_of_nonneg_right t1 pp.le))
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ pp
    linarith only [e.2, l, p3, pp]
  · refine le_of_mul_le_mul_left ?_ pp
    linarith only [e.1, u, pp]
  · linarith only [e.1]

/-- `E` between two angles. -/
theorem incE_lip (m0 : 0 ≤ m) (x y : ℝ) : ∃ ξ, 0 ≤ ξ ∧ ξ ≤ 1 ∧ incE m x - incE m y = ξ * (x - y) := by
  have c : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop
  have k : ∀ u v : ℝ, u ≤ v → 0 ≤ incE m v - incE m u ∧ incE m v - incE m u ≤ v - u := fun u v uv => by
    have e : incE m v - incE m u = ∫ θ in u..v, √(1 - m * sin θ ^ 2) := integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)
    rw [e]
    refine ⟨integral_nonneg uv fun θ _ => Real.sqrt_nonneg _, ?_⟩
    have := integral_mono_on (a := u) (b := v) uv (c.intervalIntegrable (μ := MeasureTheory.volume) _ _) (g := fun _ => (1 : ℝ)) (by simp)
      fun θ _ => Real.sqrt_le_one.2 (by have := mul_nonneg m0 (sq_nonneg (sin θ)); linarith only [this])
    simpa using this
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨p, q⟩ := k x y h.le
    have d : 0 < y - x := by linarith only [h]
    exact ⟨(incE m y - incE m x) / (y - x), div_nonneg p d.le, (div_le_one d).2 q, by
      have := div_mul_cancel₀ (incE m y - incE m x) d.ne'; linarith only [this]⟩
  · exact ⟨0, le_rfl, zero_le_one, by rw [h]; ring⟩
  · obtain ⟨p, q⟩ := k y x h.le
    have d : 0 < x - y := by linarith only [h]
    exact ⟨(incE m x - incE m y) / (x - y), div_nonneg p d.le, (div_le_one d).2 q, (div_mul_cancel₀ _ d.ne').symm⟩

/-- `E` of `nπ + σr`. -/
theorem incE_turns (hσ : σ = 1 ∨ σ = -1) (n : ℕ) (r : ℝ) :
    incE m (n * π + σ * r) = 2 * n * incE m (π / 2) + σ * incE m r := by
  have := incE_shift m (n : ℤ) (σ * r)
  push_cast at this
  rw [this]
  rcases hσ with q | q <;> rw [q]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, incE_neg]

/-- `E(nπ + σr)` is at least `E(r)`, and at least `E(π/2)` for `n ≠ 0`. -/
theorem incE_turns_ge (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (r0 : 0 ≤ r) (r1 : r ≤ π / 2) :
    incE m r ≤ incE m (n * π + σ * r) ∧ (n ≠ 0 → incE m (π / 2) ≤ incE m (n * π + σ * r)) := by
  obtain ⟨p, q⟩ := incE_mono m r0 r1
  rw [incE_turns hσ]
  by_cases h : n = 0
  · rw [hn h, h, Nat.cast_zero]; exact ⟨by linarith only [], fun q => absurd rfl q⟩
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have := mul_le_mul_of_nonneg_right n1 (p.trans q)
    rcases hσ with e | e <;> rw [e] <;> exact ⟨by linarith only [this, p, q], fun _ => by linarith only [this, p, q]⟩

/-- **`E` from the end.** `v` is 1 if the angle at hand has the error of the start's angle taken off, and 0 if not. -/
theorem GRun.E_near (h : GRun b₀ r' i s a b U V C W T) (h₀ : b₀ ^ 2 = 1 - m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (hσ : σ = 1 ∨ σ = -1) (μ0 : 0 ≤ μ)
    (μ1 : μ ≤ 146 / 100000) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (hA : A = 2 ^ i * a) (hW : W = Wp - A * a * μ / 2)
    (ht : (A * (685 / 10000) + |Wp / a - A| * (61 / 1000)) * μ ^ 6 ≤ t) (t1 : t ≤ 1 / 2 ^ 50) {v : ℝ} (hv : v = 0 ∨ v = 1) :
    |(ellT n σ (gAng s a U) + v * (σ * (r - r'))) * ellG Wp a A μ + σ * (T - a * s / U * (C / U) * μ * ellZ Wp a A μ ((a * s / U) ^ 2)) - incE m (n * π + σ * r)| ≤
      t * (n * π + gAng s a U) + (1 + 1 / 2 ^ 50) * |r' - r| := by
  obtain ⟨e1, e2⟩ := h.E_parts h₀ μ0 μ1 hμ hA hW ht
  obtain ⟨g1, g2, -⟩ := h.E_gamma h₀ m0 m1 μ0 μ1 hμ hA hW ht t1
  obtain ⟨ξ, x0, x1, hξ⟩ := incE_lip m0 r r'
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [incE_turns hσ]
  have k1 := mul_le_mul_of_nonneg_left e1 n0
  rw [← abs_of_nonneg n0, ← abs_mul, abs_of_nonneg n0] at k1
  have k2 : |σ * (incE m r' - (gAng s a U * ellG Wp a A μ + (T - a * s / U * (C / U) * μ * ellZ Wp a A μ ((a * s / U) ^ 2))))| ≤ t * gAng s a U := by
    rw [abs_mul, σ1, one_mul]; exact e2
  have k3 : |σ * ((v * ellG Wp a A μ - ξ) * (r - r'))| ≤ (1 + 1 / 2 ^ 50) * |r' - r| := by
    rw [abs_mul, σ1, one_mul, abs_mul, abs_sub_comm r r']
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    rcases hv with q | q <;> rw [q] <;> constructor <;> linarith only [g1, g2, x0, x1]
  have := (abs_sub (σ * ((v * ellG Wp a A μ - ξ) * (r - r'))) (n * (2 * incE m (π / 2) - π * ellG Wp a A μ) +
    σ * (incE m r' - (gAng s a U * ellG Wp a A μ + (T - a * s / U * (C / U) * μ * ellZ Wp a A μ ((a * s / U) ^ 2)))))).trans
      (add_le_add k3 ((abs_add_le _ _).trans (add_le_add k1 k2)))
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  congr 1
  unfold ellT
  linear_combination -σ * hξ

/-- `Wₚ/a` and the truncation, for `μ` as small as the programs leave it. -/
theorem GRun.E_omega (h : GRun b₀ r' i s a b U V C W T) (h₀ : b₀ ^ 2 = 1 - m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2)
    (hA : A = 2 ^ i * a) (hW : W = Wp - A * a * μ / 2) (A0 : 102 / 100 ≤ A) (A1 : A ≤ 64) (Aμ : A * μ ≤ 23 / 10000) :
    1 / 2 ≤ Wp / a ∧ Wp / a ≤ 102 / 100 ∧ (A * (685 / 10000) + |Wp / a - A| * (61 / 1000)) * μ ^ 6 ≤ 1 / 1000 / 2 ^ 53 := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = Wp / a := ⟨_, rfl⟩
  have Ap : 0 < A := by linarith only [A0]
  have e := (h.E_parts h₀ μ0 (μ1.trans (by norm_num)) hμ hA hW le_rfl).1
  have pp := pi_pos
  have p3 := pi_lt_d2
  have l := sin_le_incE m1 (show 0 ≤ π / 2 by positivity)
  rw [sin_pi_div_two] at l
  obtain ⟨ξ, x0, x1, hξ⟩ := incE_lip (m := m) m0 (π / 2) 0
  have z : incE m 0 = 0 := by simp [incE]
  have u : incE m (π / 2) ≤ π / 2 := by
    rw [z, sub_zero, sub_zero] at hξ; rw [hξ]; exact mul_le_of_le_one_left (by positivity) x1
  rw [← hω] at e ⊢
  have m5 : μ ^ 5 ≤ 61 / 10 ^ 18 := (pow_le_pow_left₀ μ0 μ1 5).trans (by norm_num)
  have m6 : μ ^ 6 ≤ 1 / 10 ^ 18 := (pow_le_pow_left₀ μ0 μ1 6).trans (by norm_num)
  have μ5 : 0 ≤ μ ^ 5 := by positivity
  have μ6 : 0 ≤ μ ^ 6 := by positivity
  -- `h` and `P`
  have h1 : 1 / 16 * μ ^ 0 + 1 / 32 * μ ^ 1 + 41 / 2048 * μ ^ 2 + 59 / 4096 * μ ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ μ0 μ1 2; have := pow_le_pow_left₀ μ0 μ1 3
    linarith only [pow_le_pow_left₀ μ0 μ1 2, pow_le_pow_left₀ μ0 μ1 3, μ1]
  have h2 : 0 ≤ ellH μ := by unfold ellH; positivity
  have h3 : ellH μ ≤ 51 / 100 * μ := by
    unfold ellH
    have := mul_le_mul_of_nonneg_left h1 μ0
    have := mul_le_mul_of_nonneg_left (show 1 / 2 + μ * (1 / 16 * μ ^ 0 + 1 / 32 * μ ^ 1 + 41 / 2048 * μ ^ 2 + 59 / 4096 * μ ^ 3) ≤ 51 / 100 by linarith only [this, μ1]) μ0
    linarith only [this]
  have Ah0 := mul_nonneg Ap.le h2
  have Ah : A * ellH μ ≤ 118 / 100000 := by have := mul_le_mul_of_nonneg_left h3 Ap.le; linarith only [this, Aμ]
  have P1 : 1 ≤ ellP μ := by unfold ellP; linarith only [pow_nonneg μ0 1, pow_nonneg μ0 2, pow_nonneg μ0 3, pow_nonneg μ0 4, pow_nonneg μ0 5]
  have P2 : ellP μ ≤ 1 + 1 / 1000 := by
    have p : ∀ i : ℕ, μ ^ (i + 1) ≤ (57 / 100000) ^ i * μ := fun i => by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ μ0 μ1 i) μ0
    unfold ellP; linarith only [p 0, p 1, p 2, p 3, p 4, μ1, μ0]
  -- a first bound
  have tr : (A * (685 / 10000) + |ω - A| * (61 / 1000)) * μ ^ 6 ≤ 1 / 10 ^ 16 + 1 / 10 ^ 16 * |ω| := by
    have a1 : |ω - A| ≤ |ω| + A := (abs_sub _ _).trans (by rw [abs_of_pos Ap])
    have a2 := mul_le_mul_of_nonneg_right (show A * (685 / 10000) + |ω - A| * (61 / 1000) ≤ 9 + |ω| by linarith only [a1, A1, abs_nonneg ω]) μ6
    have a3 := mul_le_mul_of_nonneg_left m6 (show 0 ≤ 9 + |ω| by linarith only [abs_nonneg ω])
    linarith only [a2, a3, abs_nonneg ω]
  obtain ⟨g, hg⟩ : ∃ g, g = ellG Wp a A μ := ⟨_, rfl⟩
  have hg' : g = (ω - A * ellH μ) * ellP μ := by rw [hg, hω]; rfl
  rw [← hg] at e
  have e := abs_le.1 (e.trans (mul_le_mul_of_nonneg_right tr pp.le))
  have g1 : g ≤ 1 + (1 / 10 ^ 16 + 1 / 10 ^ 16 * |ω|) := by
    refine le_of_mul_le_mul_left ?_ pp; linarith only [e.1, u]
  have g2 : 63 / 100 - (1 / 10 ^ 16 + 1 / 10 ^ 16 * |ω|) ≤ g := by
    refine le_of_mul_le_mul_left ?_ pp; linarith only [e.2, l, p3]
  -- `|ω| ≤ |g| + 0.0012`
  have w0 : |ω - A * ellH μ| ≤ |g| := by
    rw [hg', abs_mul, abs_of_pos (show 0 < ellP μ by linarith only [P1])]; exact le_mul_of_one_le_right (abs_nonneg _) P1
  have w1 : |ω| ≤ |g| + 118 / 100000 := by
    have := abs_sub_abs_le_abs_sub ω (A * ellH μ); rw [abs_of_nonneg Ah0] at this; linarith only [this, w0, Ah]
  have w2 : |ω| ≤ 11 / 10 := by
    have : |g| ≤ 1 + (1 / 10 ^ 16 + 1 / 10 ^ 16 * |ω|) := abs_le.2 ⟨by linarith only [g2, abs_nonneg ω], g1⟩
    linarith only [this, w1]
  have g3 : 62 / 100 ≤ g := by linarith only [g2, w2]
  have k0 : 0 < ω - A * ellH μ := pos_of_mul_pos_left (by rw [← hg']; linarith only [g3]) (by linarith only [P1])
  have k1 := mul_le_mul_of_nonneg_left P2 k0.le
  have k2 := le_mul_of_one_le_right k0.le P1
  rw [← hg'] at k1 k2
  have ω0 : 1 / 2 ≤ ω := by linarith only [k1, g3, Ah0, k0]
  have ω1 : ω ≤ 102 / 100 := by linarith only [k2, g1, w2, Ah]
  refine ⟨ω0, ω1, ?_⟩
  have a1 : |ω - A| ≤ A := by rw [abs_le]; constructor <;> linarith only [ω0, ω1, A0]
  have a2 := mul_le_mul_of_nonneg_right (show A * (685 / 10000) + |ω - A| * (61 / 1000) ≤ 13 / 100 * A by linarith only [a1, Ap]) μ6
  have a3 := mul_le_mul Aμ m5 μ5 (by norm_num)
  refine a2.trans ?_
  rw [show 13 / 100 * A * μ ^ 6 = 13 / 100 * (A * μ * μ ^ 5) by ring]
  refine (mul_le_mul_of_nonneg_left a3 (by norm_num)).trans (by norm_num)

/-- The size of `E`. -/
theorem incE_size (m0 : 0 ≤ m) (m1 : m ≤ 1) (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (r0 : 0 ≤ r) (r1 : r ≤ π / 2) :
    sin r ≤ incE m (n * π + σ * r) ∧ (n * π + σ * r) / 100 ≤ incE m (n * π + σ * r) ∧ incE m (n * π + σ * r) ≤ n * π + σ * r := by
  have pp := pi_pos
  have p3 := pi_lt_d2
  obtain ⟨e1, e2⟩ := incE_turns_ge (m := m) hσ hn r0 r1
  have l1 := sin_le_incE m1 r0
  have l2 := sin_le_incE m1 (show 0 ≤ π / 2 by positivity)
  rw [sin_pi_div_two] at l2
  refine ⟨l1.trans e1, ?_, ?_⟩
  · by_cases h : n = 0
    · refine le_trans ?_ (l1.trans e1)
      rw [hn h, h, Nat.cast_zero, zero_mul, zero_add, one_mul]
      have := mul_le_sin r0 r1
      have : 1 / 100 * r ≤ 2 / π * r := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) pp]; linarith only [p3]) r0
      linarith only [mul_le_sin r0 r1, this]
    · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have mo := (incE_mono m r0 r1).2
      have mp := (incE_mono m r0 r1).1
      have a1 := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ n - 1 by linarith only [n1])
      have a2 := mul_le_mul_of_nonneg_left p3.le (show (0 : ℝ) ≤ n by linarith only [n1])
      rw [incE_turns hσ]
      rcases hσ with q | q <;> rw [q] <;> linarith only [a1, a2, mo, mp, l2, n1, r1, p3, r0]
  · obtain ⟨ξ, x0, x1, hξ⟩ := incE_lip (m := m) m0 (n * π + σ * r) 0
    rw [show incE m 0 = 0 by simp [incE], sub_zero, sub_zero] at hξ
    have X0 : 0 ≤ n * π + σ * r := (ellT_ge hσ hn r0 r1).2.2.1
    rw [hξ]; exact mul_le_of_le_one_left X0 x1

end Mathri.Real
