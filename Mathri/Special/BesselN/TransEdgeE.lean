/-
The edge between the region below the transition and the form near `x = n`, at `θσ = -r⁴`: `r`, `ω`, `g` and `η` of `Mathri.Special.BesselN.Exp` in terms
of `σ` (`geoE`), with `ρ` near 1, and the values of both forms (`edge_vals`).
-/
module

public import Mathri.Special.BesselN.TransEdge
public import Mathri.Special.BesselN.Exp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

variable {T : TPol}

theorem rho_neg {ε δ h σ : ℝ} (hs : σ < 0) (ε1 : ε ≤ 1 / 4) (hz : ZOK T.P T.k ε δ h σ) :
    0 < T.ρ σ ∧ |T.ρ σ ^ 2 - 1| ≤ ε ∧ |T.ρ σ - 1| ≤ ε ∧ T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ)) = 2 * σ * T.ρ σ ^ 2 := by
  have e := hz.eq
  have hs' := hs.ne
  change |T.S σ ^ 2 * _ - _| ≤ _ at e
  rw [TPol.ρ]
  set w := T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ))
  have s2 : 0 < 2 * |σ| := by have := abs_pos.2 hs.ne; positivity
  have q : |w / (2 * σ) - 1| ≤ ε := by
    rw [show w / (2 * σ) - 1 = (w - 2 * σ) / (2 * σ) by field_simp, abs_div, abs_mul 2 σ, abs_two, div_le_iff₀ s2]
    exact e
  have q1 := (abs_le.1 q).1
  have p : 0 < w / (2 * σ) := by linarith only [q1, ε1]
  have s := Real.sq_sqrt p.le
  have s0 := Real.sqrt_pos.2 p
  refine ⟨s0, by rw [s]; exact q, ?_, by rw [s]; field_simp⟩
  refine le_trans ?_ (show |√(w / (2 * σ)) ^ 2 - 1| ≤ ε by rw [s]; exact q)
  rw [show √(w / (2 * σ)) ^ 2 - 1 = (√(w / (2 * σ)) - 1) * (√(w / (2 * σ)) + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos (by linarith only [s0])]; linarith only [s0])

theorem rE_eq {n : ℕ} {θ σ ε δ h : ℝ} (hn : 0 < n) (hθ : 0 < θ) (h3 : θ ^ 3 = 2 * (n : ℝ) ^ 2) (hs : σ < 0) (ε1 : ε ≤ 1 / 4)
    (hz : ZOK T.P T.k ε δ h σ) : 0 < T.x n σ ∧ T.x n σ < n ∧ rE n (T.x n σ) = θ * √(θ * -σ) * T.ρ σ / T.S σ := by
  obtain ⟨r0, -, -, r⟩ := rho_neg hs ε1 hz
  have S0 := S_pos hz
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e := x_sq_sub (n := n) hz
  have t0 : 0 < θ * -σ := mul_pos hθ (neg_pos.2 hs)
  have q := Real.sq_sqrt t0.le
  have q0 := Real.sqrt_pos.2 t0
  have x0 : 0 < T.x n σ := xL_pos n0 hz.z
  have e2 : (n : ℝ) ^ 2 - T.x n σ ^ 2 = (θ * √(θ * -σ) * T.ρ σ / T.S σ) ^ 2 := by
    rw [← neg_sub, e, div_pow, eq_div_iff (by positivity)]
    calc _ = -((n : ℝ) ^ 2 * (T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ)))) := by ring
      _ = _ := by rw [r]; linear_combination (σ * T.ρ σ ^ 2) * h3 - θ ^ 2 * T.ρ σ ^ 2 * q
  have p : 0 < θ * √(θ * -σ) * T.ρ σ / T.S σ := by positivity
  refine ⟨x0, lt_of_pow_lt_pow_left₀ 2 n0.le (by linarith only [e2, pow_pos p 2]), ?_⟩
  rw [rE, e2, Real.sqrt_sq p.le]

/-- `η` at `σ`. -/
theorem eta_edge {n : ℕ} {θ σ ε δ : ℝ} {h : ℝ → ℝ} (hn : 0 < n) (hθ : 0 < θ) (h3 : θ ^ 3 = 2 * (n : ℝ) ^ 2) (hs : σ < 0) (ε1 : ε ≤ 1 / 4)
    (hz : ∀ s, σ ≤ s → s ≤ 0 → ZOK T.P T.k ε δ (h s) s) :
    |etaE n (T.x n σ) - 2 / 3 * (θ * -σ * √(θ * -σ))| ≤ 2 / 3 * ε * (θ * -σ * √(θ * -σ)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have X : ∀ s, 0 ≤ s → s ≤ -σ → HasDerivAt (fun s => T.x n (-s)) (-(T.x n (-s) * T.S (-s))) s ∧ 0 < T.x n (-s) := fun s s0 s1 => by
    have z := hz (-s) (by linarith only [s1]) (by linarith only [s0])
    refine ⟨?_, xL_pos n0 z.z⟩
    have := (xL_has (n := (n : ℝ)) z.z (zf_has T.P (0 :: T.k) (-s))).comp s (hasDerivAt_neg s)
    exact this.congr_deriv (by rw [mul_neg_one]; rfl)
  have x0 : T.x n (-0) = n := by rw [neg_zero, TPol.x, zf_zero, zero_mul, xL]; simp
  have a := phase_edge (s := -σ) (c := θ * √θ) (e := θ * √θ * ε) (w := fun s => etaE n (T.x n (-s))) (ρ := fun s => θ * √θ * T.ρ (-s)) (by linarith only [hs])
    (fun s hs => by
      have c := (X s hs.1 hs.2).1.continuousAt
      have p := (X s hs.1 hs.2).2.ne'
      refine ContinuousAt.continuousWithinAt ?_
      have r : ContinuousAt (fun s => rE n (T.x n (-s))) s := by unfold rE; exact (continuousAt_const.sub (c.pow 2)).sqrt
      unfold etaE
      refine ((continuousAt_const.mul (((continuousAt_const.add r).log ?_).sub (c.log p)))).sub r
      have : 0 ≤ rE n (T.x n (-s)) := Real.sqrt_nonneg _
      exact (add_pos_of_pos_of_nonneg n0 this).ne')
    (by simp only [x0, etaE, rE]; rw [sub_self, Real.sqrt_zero, add_zero]; ring)
    (fun s s0 s1 => by
      obtain ⟨g1, g2⟩ := X s s0.le s1.le
      have z := hz (-s) (by linarith only [s1]) (by linarith only [s0])
      obtain ⟨-, u1, u2⟩ := rE_eq hn hθ h3 (neg_lt_zero.2 s0) ε1 z
      refine ((etaE_has g2 u1).comp s g1).congr_deriv ?_
      have := S_pos z
      rw [u2, neg_neg, show θ * √θ * T.ρ (-s) * √s = θ * (√θ * √s) * T.ρ (-s) by ring, ← Real.sqrt_mul hθ.le]
      field_simp)
    (fun s s0 s1 => by
      have r := (rho_neg (neg_lt_zero.2 s0) ε1 (hz (-s) (by linarith only [s1]) (by linarith only [s0]))).2.2.1
      rw [show θ * √θ * T.ρ (-s) - θ * √θ = θ * √θ * (T.ρ (-s) - 1) by ring, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left r (by positivity))
  simp only [neg_neg] at a
  rw [Real.sqrt_mul hθ.le, show θ * -σ * (√θ * √(-σ)) = θ * √θ * (-σ * √(-σ)) by ring]
  rw [show etaE n (T.x n σ) - 2 / 3 * (θ * √θ * (-σ * √(-σ))) = etaE n (T.x n σ) - 2 / 3 * (θ * √θ) * (-σ * √(-σ)) by ring]
  exact a.trans (le_of_eq (by ring))

/-- The geometry at the edge. -/
theorem geoE {n : ℕ} {θ r σ ε δ : ℝ} {h : ℝ → ℝ} (hn : 0 < n) (hθ : 0 < θ) (hr : 0 < r) (h3 : θ ^ 3 = 2 * (n : ℝ) ^ 2) (ht : θ * σ = -r ^ 4) (ε1 : ε ≤ 1 / 4)
    (hz : ∀ s, σ ≤ s → s ≤ 0 → ZOK T.P T.k ε δ (h s) s) :
    σ < 0 ∧ 0 < T.S σ ∧ 0 < T.ρ σ ∧ |T.ρ σ ^ 2 - 1| ≤ ε ∧ 0 < T.x n σ ∧ T.x n σ < n ∧ rE n (T.x n σ) = θ * r ^ 2 * T.ρ σ / T.S σ ∧
      wE n (T.x n σ) = -2 * σ * T.ρ σ ^ 2 / T.S σ ^ 2 ∧ gE n (T.x n σ) = T.S σ ^ 3 / (2 * r ^ 6 * T.ρ σ ^ 3) ∧
      |etaE n (T.x n σ) - 2 / 3 * r ^ 6| ≤ 2 / 3 * ε * r ^ 6 := by
  have hs : σ < 0 := by
    by_contra c
    have := mul_nonneg hθ.le (not_lt.1 c)
    linarith only [this, ht, pow_pos hr 4]
  have z := hz σ le_rfl hs.le
  obtain ⟨r1, r2, -, -⟩ := rho_neg hs ε1 z
  obtain ⟨x0, x1, e⟩ := rE_eq hn hθ h3 hs ε1 z
  have et := eta_edge hn hθ h3 hs ε1 hz
  have S0 := S_pos z
  have t : θ * -σ = r ^ 4 := by linarith only [ht]
  have q : √(θ * -σ) = r ^ 2 := by rw [t, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [q] at e et
  rw [t, ← pow_add] at et
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n2 : (n : ℝ) ^ 2 = θ ^ 3 / 2 := by linarith only [h3]
  refine ⟨hs, S0, r1, r2, x0, x1, e, ?_, ?_, et⟩
  · rw [wE_eq x0 x1, e, n2, show σ = -r ^ 4 / θ by rw [← ht]; field_simp]; field_simp
  · rw [gE, e, n2]; field_simp

/-- The values at the edge: `Y`, `D` those of the function, `G`, `H` the form near `x = n` with its errors, `w`, `w₁` the form below the transition. -/
theorem edge_valsE {θ r σ S L ρ R ω g A a κ s X w w₁ Y D G H : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : θ * σ = -r ^ 4) (hS : 0 < S) (hρ : 0 < ρ) (ha : 0 < a)
    (hκ : κ ≠ 0) (X0 : 0 < X) (w0 : 0 < w) (hR : R = θ * r ^ 2 * ρ / S) (hg : g = S ^ 3 / (2 * r ^ 6 * ρ ^ 3)) (hA : A = √(1 / R) * X)
    (hG : G = √θ / a * (Y / √S)) (hH : H = √θ / a / θ * (√S * D - L / 2 * (Y / √S))) :
    r * G = κ * X / √ρ * (w * (Y / (κ * a) / (A * w))) ∧
      A * w * (D / (κ * a)) - Y / (κ * a) * (A * (((1 - ω) * g * R / 2 - s * R) * w + (1 - ω) * g * R * w₁)) =
        w / (κ * X / √ρ) * (r * H / (r ^ 2 * ρ) - r * G / w * ((1 - ω) * S ^ 3 / (2 * r ^ 6 * ρ ^ 3) * (w / 2 + w₁) - s * w + L * σ / (2 * r ^ 6 * ρ) * w)) * (A ^ 2 * R) := by
  have t0 := Real.sqrt_pos.2 hθ
  have s0 := Real.sqrt_pos.2 hS
  have r0 := Real.sqrt_pos.2 hρ
  have tq := Real.sq_sqrt hθ.le
  have sq := Real.sq_sqrt hS.le
  have rq := Real.sq_sqrt hρ.le
  have R0 : 0 < R := by rw [hR]; positivity
  have k : √(1 / R) = √S / (√θ * r * √ρ) := by
    rw [hR, one_div_div, Real.sqrt_div hS.le, show θ * r ^ 2 * ρ = θ * ρ * r ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le,
      Real.sqrt_mul hθ.le]
    ring
  have σe : σ = -r ^ 4 / θ := by rw [← ht]; field_simp
  rw [k] at hA
  constructor
  · rw [hG, hA]; field_simp
  · rw [hG, hH, hA, hR, hg, σe]
    generalize √θ = u at *
    generalize √S = v at *
    generalize √ρ = z at *
    subst tq sq rq
    field_simp
    ring

end Mathri.Special.BesselN
