/-
`F(k, nπ + σr)` from the end of Gauss's transformation (`Mathri.Real.GRun`): the run is at an angle `r'` near `r`, and with
`T = nπ + σθ`, `θ` the last angle, `(T·P(μ) - σ·S·(C/U)·μ·X(μ, S²))/a` is within `(0.27 or 0.81)·μ⁶·T/a` and the error of `r'`
(`GRun.F_near`); `T/a ≤ 1.001·F`.
-/
module

public import Mathri.Special.Real.EllGaussRun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real

variable {m b₀ s a b U V C r r' W T δ μ σ : ℝ} {i n : ℕ}

/-- The last angle with the turns. -/
noncomputable def ellT (n : ℕ) (σ θ : ℝ) : ℝ := n * π + σ * θ

theorem ellT_ge (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    θ ≤ ellT n σ θ ∧ n * π + θ ≤ (if n = 0 then 1 else 3) * ellT n σ θ ∧ 0 ≤ ellT n σ θ ∧ (n ≠ 0 → π / 2 ≤ ellT n σ θ) := by
  have pp := pi_pos
  unfold ellT
  by_cases h : n = 0
  · rw [hn h, h]; norm_num; exact h0
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have := mul_le_mul_of_nonneg_right n1 pp.le
    rw [ite_eq_right h]
    rcases hσ with q | q <;> rw [q] <;> refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> linarith only [this, h0, h1, pp]

/-- `F` of `nπ + σr`. -/
theorem incF_turns (m1 : m < 1) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) (r : ℝ) :
    incF m (n * π + σ * r) = 2 * n * incF m (π / 2) + σ * incF m r := by
  have := incF_shift m1 (n : ℤ) (σ * r)
  push_cast at this
  rw [this]
  rcases hσ with q | q <;> rw [q]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, incF_neg]

/-- `F(φ) ≥ φ`. -/
theorem le_incF_turns (h : Ang m r) (m1 : m < 1) (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) : n * π + σ * r ≤ incF m (n * π + σ * r) := by
  have pp := pi_pos
  rw [incF_turns m1 hσ]
  have h2 : Ang m (π / 2) := ⟨h.m0, h.m1, by linarith only [pp], le_rfl, by rw [sin_pi_div_two]; linarith only [m1]⟩
  have k := le_incF h2
  have k1 := le_incF h
  have k2 := (incF_mono h2 h.p0 h.p1).2
  rcases hσ with q | q
  · have := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 2 * n by positivity)
    rw [q]; linarith only [this, k1]
  · -- `F(π/2) - F(r) ≥ π/2 - r`
    have n1 : (1 : ℝ) ≤ n := by
      refine Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun z => ?_)
      have := hn z; rw [q] at this; norm_num at this
    have k3 : π / 2 - r ≤ incF m (π / 2) - incF m r := by
      have e := intervalIntegral.integral_interval_sub_left (incF_integrable h2) (incF_integrable h)
      have : incF m (π / 2) - incF m r = ∫ θ in r..π / 2, (√(1 - m * sin θ ^ 2))⁻¹ := e
      rw [this]
      have := intervalIntegral.integral_mono_on (a := r) (b := π / 2) h.p1 (f := fun _ => (1 : ℝ)) (by simp)
        ((incF_integrable h).symm.trans (incF_integrable h2)) fun θ hθ => by
          have d := (h2.sub (h.p0.trans hθ.1) hθ.2).d
          rw [one_le_inv₀ (Real.sqrt_pos.2 d)]
          exact Real.sqrt_le_one.2 (by have := mul_nonneg h.m0 (sq_nonneg (sin θ)); linarith only [this])
      simpa using this
    have := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 2 * n - 1 by linarith only [n1])
    rw [q]; linarith only [this, k3]

/-- **`F` from the end.** -/
theorem GRun.F_near (h : GRun b₀ r' i s a b U V C W T) (h₀ : b₀ ^ 2 = 1 - m) (hA : Ang m r) (m1 : m < 1) (c0 : 0 < cos r) (hr' : 0 ≤ r' ∧ r' ≤ π / 2)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2 ^ 50) (hr : |r' - r| ≤ δ * (sin r * cos r)) (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 146 / 100000)
    (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2) (hX : ellX μ ((a * s / U) ^ 2) ≤ 252 / 1000) (hX0 : 0 ≤ ellX μ ((a * s / U) ^ 2)) :
    |(ellT n σ (gAng s a U) * ellP μ - σ * (a * s / U * (C / U) * μ * ellX μ ((a * s / U) ^ 2))) * (1 / a) - incF m (n * π + σ * r)| ≤
        (if n = 0 then 27 / 100 else 81 / 100) * μ ^ 6 * (ellT n σ (gAng s a U) * (1 / a)) + (1 + 1 / 2 ^ 20) * δ * sin r ∧
      ellT n σ (gAng s a U) * (1 / a) ≤ 1001 / 1000 * incF m (n * π + σ * r) := by
  have g := h.toGSt
  have a0 := g.a0
  have θ0 := g.ang_nonneg
  obtain ⟨t1, t2, t3, -⟩ := ellT_ge hσ hn θ0 g.ang_le
  have e := h.F_end μ0 (μ1.trans (by norm_num)) hμ (Nat.cast_nonneg n) hσ
  rw [← incF_gau h₀, ← incF_gau h₀] at e
  have N := incF_near hA hr' m1 c0 d0 (d1.trans (by norm_num)) hr
  have F := incF_turns m1 hσ n r
  have Fl := le_incF_turns hA m1 hσ hn
  have s0 := sin_nonneg_of_nonneg_of_le_pi hA.p0 (by linarith only [hA.p1, pi_pos])
  have sr := sin_le hA.p0
  have rT := (ellT_ge hσ hn hA.p0 hA.p1).1
  have Fr : sin r ≤ incF m (n * π + σ * r) := sr.trans (rT.trans Fl)
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  change |a * _ - (ellT n σ (gAng s a U) * ellP μ - _)| ≤ _ at e
  generalize incF m (n * π + σ * r) = Φ at *
  generalize incF m (π / 2) = K at *
  generalize ellT n σ (gAng s a U) = Θ at *
  -- `S·C/U ≤ θ`
  have S0 := g.sin_nonneg
  have Sθ : a * s / U ≤ gAng s a U := by rw [← g.sin]; exact sin_le θ0
  have R0 : 0 ≤ C / U := div_nonneg g.C0 g.U0.le
  have R1 : C / U ≤ 1 := by rw [← g.cos]; exact cos_le_one _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a * s / U * (C / U) * μ * ellX μ ((a * s / U) ^ 2) := ⟨_, rfl⟩
  rw [← hQ] at e ⊢
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Q1 : Q ≤ 37 / 100000 * Θ := by
    have k1 := mul_le_mul (Sθ.trans t1) R1 R0 t3
    have k2 := mul_le_mul k1 μ1 μ0 (by linarith only [t3])
    have k3 := mul_le_mul k2 hX hX0 (by positivity)
    rw [hQ]; linarith only [k3, t3]
  have P1 : 1 ≤ ellP μ := by unfold ellP; linarith only [pow_nonneg μ0 1, pow_nonneg μ0 2, pow_nonneg μ0 3, pow_nonneg μ0 4, pow_nonneg μ0 5]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = if n = 0 then 27 / 100 else 81 / 100 := ⟨_, rfl⟩
  have c1 : 0 ≤ c ∧ c ≤ 1 := by rw [hc]; split_ifs <;> norm_num
  have μ6 : 0 ≤ μ ^ 6 := by positivity
  have μ61 : μ ^ 6 ≤ 1 / 2 ^ 56 := (pow_le_pow_left₀ μ0 μ1 6).trans (by norm_num)
  have e' : |a * (2 * n * K + σ * incF m r') - (Θ * ellP μ - σ * Q)| ≤ c * μ ^ 6 * Θ := by
    refine e.trans ?_
    have := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 27 / 100 * μ ^ 6 by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hc]; split_ifs <;> ring
  rw [← hc]
  have V0 : 0 < 1 / a := by positivity
  have aV : a * (1 / a) = 1 := by field_simp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * n * K + σ * incF m r' := ⟨_, rfl⟩
  rw [← hZ] at e'
  have e2 : |(Θ * ellP μ - σ * Q) * (1 / a) - Z| ≤ c * μ ^ 6 * (Θ * (1 / a)) := by
    rw [abs_sub_comm] at e'
    have := mul_le_mul_of_nonneg_right e' V0.le
    rw [← abs_of_pos V0, ← abs_mul, abs_of_pos V0] at this
    rw [show (Θ * ellP μ - σ * Q) * (1 / a) - Z = (Θ * ellP μ - σ * Q) * (1 / a) - a * Z * (1 / a) by linear_combination Z * aV]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1; ring
  have e3 : |Z - Φ| ≤ (1 + 1 / 2 ^ 20) * δ * sin r := by
    rw [hZ, F, show 2 * n * K + σ * incF m r' - (2 * n * K + σ * incF m r) = σ * (incF m r' - incF m r) by ring, abs_mul, σ1, one_mul]; exact N
  constructor
  · have := abs_add_le ((Θ * ellP μ - σ * Q) * (1 / a) - Z) (Z - Φ)
    rw [sub_add_sub_cancel] at this
    linarith only [this, e2, e3]
  · have y0 : 0 ≤ Θ * (1 / a) := by positivity
    have k1 : c * μ ^ 6 * (Θ * (1 / a)) ≤ 1 / 2 ^ 56 * (Θ * (1 / a)) := mul_le_mul_of_nonneg_right (by
      have := mul_le_mul c1.2 μ61 μ6 (by norm_num); linarith only [this]) y0
    have k2 : δ * sin r ≤ 1 / 2 ^ 50 * Φ := mul_le_mul d1 Fr s0 (by positivity)
    have k3 := mul_le_mul_of_nonneg_right Q1 V0.le
    have k4 := mul_le_mul_of_nonneg_right P1 y0
    have k5 : σ * Q * (1 / a) ≤ Q * (1 / a) := by
      refine mul_le_mul_of_nonneg_right ?_ V0.le
      rcases hσ with q | q <;> rw [q] <;> linarith only [Q0]
    have a1 := (abs_le.1 e2).2
    have a2 := (abs_le.1 e3).2
    linarith only [k1, k2, k3, k4, k5, a1, a2, y0, s0.trans Fr]

end Mathri.Real
