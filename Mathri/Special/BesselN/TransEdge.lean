/-
The edge between the oscillating region and the form near `x = n`, at `θσ = r⁴`: `u`, `g` and the phase of `Mathri.Special.BesselN.Osc` in terms of `σ`
(`edge_geo`), with `ρ` near 1.
-/
module

public import Mathri.Special.BesselN.TransRun
public import Mathri.Special.BesselN.OscD
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv)

/-- `S²·Z/(1 - Z) = σρ²`. -/
noncomputable def TPol.ρ (T : TPol) (σ : ℝ) : ℝ := √(T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ)) / (2 * σ))

variable {T : TPol}

theorem rho_near {ε δ h σ : ℝ} (hs : 0 < σ) (ε1 : ε ≤ 1 / 4) (hz : ZOK T.P T.k ε δ h σ) :
    0 < T.ρ σ ∧ |T.ρ σ ^ 2 - 1| ≤ ε ∧ |T.ρ σ - 1| ≤ ε ∧ T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ)) = 2 * σ * T.ρ σ ^ 2 := by
  have e := hz.eq
  change |T.S σ ^ 2 * _ - _| ≤ _ at e
  rw [TPol.ρ]
  set w := T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ))
  rw [abs_of_pos hs] at e
  have q : |w / (2 * σ) - 1| ≤ ε := by
    rw [show w / (2 * σ) - 1 = (w - 2 * σ) / (2 * σ) by field_simp, abs_div, abs_of_pos (by positivity : 0 < 2 * σ), div_le_iff₀ (by positivity)]
    exact e
  have q1 := (abs_le.1 q).1
  have p : 0 < w / (2 * σ) := by linarith only [q1, ε1]
  have s := Real.sq_sqrt p.le
  have s0 := Real.sqrt_pos.2 p
  refine ⟨s0, by rw [s]; exact q, ?_, by rw [s]; field_simp⟩
  refine le_trans ?_ (show |√(w / (2 * σ)) ^ 2 - 1| ≤ ε by rw [s]; exact q)
  rw [show √(w / (2 * σ)) ^ 2 - 1 = (√(w / (2 * σ)) - 1) * (√(w / (2 * σ)) + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos (by linarith only [s0])]; linarith only [s0])

theorem x_sq_sub {n σ : ℝ} {ε δ h : ℝ} (hz : ZOK T.P T.k ε δ h σ) :
    T.x n σ ^ 2 - n ^ 2 = n ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ)) := by
  have o : 0 < 1 - zf T.P (0 :: T.k) σ := by linarith only [(abs_lt.1 hz.z).2]
  rw [TPol.x, xL_sq hz.z]; field_simp; ring

theorem S_pos {ε δ h σ : ℝ} (hz : ZOK T.P T.k ε δ h σ) : 0 < T.S σ := sL_pos hz.z hz.z₁

theorem u_eq {n : ℕ} {θ σ ε δ h : ℝ} (hn : 0 < n) (hθ : 0 < θ) (h3 : θ ^ 3 = 2 * (n : ℝ) ^ 2) (hs : 0 < σ) (ε1 : ε ≤ 1 / 4)
    (hz : ZOK T.P T.k ε δ h σ) : (n : ℝ) ^ 2 < T.x n σ ^ 2 ∧ uN ((n : ℝ) ^ 2) (T.x n σ) = T.S σ / (θ * √(θ * σ) * T.ρ σ) := by
  obtain ⟨r0, -, -, r⟩ := rho_near hs ε1 hz
  have S0 := S_pos hz
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e := x_sq_sub (n := n) hz
  have t0 : 0 < θ * σ := by positivity
  have q := Real.sq_sqrt t0.le
  have q0 := Real.sqrt_pos.2 t0
  have e2 : T.x n σ ^ 2 - (n : ℝ) ^ 2 = (θ * √(θ * σ) * T.ρ σ / T.S σ) ^ 2 := by
    rw [e, div_pow, eq_div_iff (by positivity)]
    calc _ = (n : ℝ) ^ 2 * (T.S σ ^ 2 * (2 * zf T.P (0 :: T.k) σ / (1 - zf T.P (0 :: T.k) σ))) := by ring
      _ = _ := by rw [r]; linear_combination -(σ * T.ρ σ ^ 2) * h3 - θ ^ 2 * T.ρ σ ^ 2 * q
  have p : 0 < θ * √(θ * σ) * T.ρ σ / T.S σ := by positivity
  refine ⟨by linarith only [e2, pow_pos p 2], ?_⟩
  rw [uN, e2, Real.sqrt_sq p.le, one_div_div]

/-- The phase at `σ`. -/
theorem phase {n : ℕ} {θ σ ε δ φ : ℝ} {h : ℝ → ℝ} (hn : 0 < n) (hθ : 0 < θ) (h3 : θ ^ 3 = 2 * (n : ℝ) ^ 2) (hs : 0 < σ) (ε1 : ε ≤ 1 / 4)
    (hz : ∀ s, 0 ≤ s → s ≤ σ → ZOK T.P T.k ε δ (h s) s) :
    |thN n φ (T.x n σ) - (2 / 3 * (θ * σ * √(θ * σ)) + φ)| ≤ 2 / 3 * ε * (θ * σ * √(θ * σ)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have X : ∀ s, 0 ≤ s → s ≤ σ → HasDerivAt (T.x n) (T.x n s * T.S s) s ∧ 0 < T.x n s := fun s s0 s1 =>
    ⟨xL_has (hz s s0 s1).z (zf_has T.P (0 :: T.k) s), xL_pos n0 (hz s s0 s1).z⟩
  have x0 : T.x n 0 = n := by rw [TPol.x, zf_zero, zero_mul, xL]; simp
  have a := phase_edge (s := σ) (c := θ * √θ) (e := θ * √θ * ε) (w := fun s => thN n φ (T.x n s) - φ) (ρ := fun s => θ * √θ * T.ρ s) hs.le
    (fun s hs => by
      have c := (X s hs.1 hs.2).1.continuousAt
      have p := (X s hs.1 hs.2).2.ne'
      refine ContinuousAt.continuousWithinAt ?_
      unfold thN
      refine (((((c.pow 2).sub continuousAt_const).sqrt).sub (continuousAt_const.mul
        (Real.continuous_arccos.continuousAt.comp (continuousAt_const.div c p)))).add continuousAt_const).sub continuousAt_const)
    (by simp only [x0, thN]; rw [sub_self, Real.sqrt_zero, div_self n0.ne', Real.arccos_one]; ring)
    (fun s s0 s1 => by
      obtain ⟨g1, g2⟩ := X s s0.le s1.le
      obtain ⟨u1, u2⟩ := u_eq hn hθ h3 s0 ε1 (hz s s0.le s1.le)
      refine (((thN_has φ g2 u1).comp s g1).sub_const φ).congr_deriv ?_
      have := S_pos (hz s s0.le s1.le)
      have r0 := (rho_near s0 ε1 (hz s s0.le s1.le)).1
      have q0 : 0 < √(θ * s) := Real.sqrt_pos.2 (by positivity)
      rw [u2, show θ * √θ * T.ρ s * √s = θ * (√θ * √s) * T.ρ s by ring, ← Real.sqrt_mul hθ.le]
      field_simp)
    (fun s s0 s1 => by
      have r := (rho_near s0 ε1 (hz s s0.le s1.le)).2.2.1
      rw [show θ * √θ * T.ρ s - θ * √θ = θ * √θ * (T.ρ s - 1) by ring, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left r (by positivity))
  rw [Real.sqrt_mul hθ.le, show θ * σ * (√θ * √σ) = θ * √θ * (σ * √σ) by ring]
  rw [show thN n φ (T.x n σ) - (2 / 3 * (θ * √θ * (σ * √σ)) + φ) = thN n φ (T.x n σ) - φ - 2 / 3 * (θ * √θ) * (σ * √σ) by ring]
  exact a.trans (le_of_eq (by ring))

theorem g_eq {n : ℕ} {θ x S ρ r σ : ℝ} (hθ : 0 < θ) (hr : 0 < r) (h3 : θ ^ 3 = 2 * (n : ℝ) ^ 2) (ht : θ * σ = r ^ 4) (hρ : 0 < ρ)
    (hu : uN ((n : ℝ) ^ 2) x = S / (θ * √(θ * σ) * ρ)) :
    uN ((n : ℝ) ^ 2) x = S * σ / (r ^ 6 * ρ) ∧ gN ((n : ℝ) ^ 2) x = S ^ 3 / (2 * r ^ 6 * ρ ^ 3) ∧ uN ((n : ℝ) ^ 2) x = S / (θ * r ^ 2 * ρ) := by
  have q : √(θ * σ) = r ^ 2 := by rw [ht, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [q] at hu
  have n2 : (n : ℝ) ^ 2 = θ ^ 3 / 2 := by linarith only [h3]
  refine ⟨?_, ?_, hu⟩
  · rw [hu, div_eq_div_iff (by positivity) (by positivity)]; linear_combination -(S * r ^ 2 * ρ) * ht
  · rw [gN, hu, n2]; field_simp

private theorem sq_unit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := (sq_eq_sq₀ hx hy).1 h

/-- The value and the derivative at the edge: `Y` and `D` those of the function, `P`, …, `c`, `s` those of the oscillating form. -/
theorem edge_vals {θ r σ S L ρ u a y₀ d₀ Y D P Q M N ν ν' F F₁ : ℝ} (hθ : 0 < θ) (hr : 0 < r) (ht : θ * σ = r ^ 4) (hS : 0 < S) (hρ : 0 < ρ)
    (hσ : 0 < σ) (ha : 0 < a) (u0 : 0 < u) (hu : u = S / (θ * r ^ 2 * ρ)) (hy : y₀ = √u * (P - Q)) (hd : d₀ = √u * (-M / u - 1 / u * N))
    (e1 : |a * y₀ - Y| ≤ ν * (a * √u)) (e2 : |a * d₀ - D| * √u ≤ ν' * a) :
    |r * (√θ / a * (Y / √S) - F) - ((P - Q) / √ρ - r * F)| ≤ ν / √ρ ∧
      |(√θ / a / θ * (√S * D - L / 2 * (Y / √S)) - F₁) / r - (√ρ * (-M - N) - L * σ / (2 * r ^ 6) * ((P - Q) / √ρ) - F₁ / r)| ≤
        ν' * √ρ + |L| * σ / (2 * r ^ 6) * (ν / √ρ) := by
  have t0 := Real.sqrt_pos.2 hθ
  have s0 := Real.sqrt_pos.2 hS
  have r0 := Real.sqrt_pos.2 hρ
  have v0 := Real.sqrt_pos.2 u0
  have tq := Real.sq_sqrt hθ.le
  have sq := Real.sq_sqrt hS.le
  have rq := Real.sq_sqrt hρ.le
  have vq := Real.sq_sqrt u0.le
  have k1 : r * √θ * √u * √ρ = √S := sq_unit (by positivity) s0.le (by
    rw [mul_pow, mul_pow, mul_pow, tq, vq, rq, sq, hu]; field_simp)
  have k2 : √θ * √S = r * √ρ * θ * √u := by
    rw [← k1]; linear_combination r * √u * √ρ * tq
  have A : r * (√θ / a * (Y / √S)) - (P - Q) / √ρ = -(r * √θ / (a * √S) * (a * y₀ - Y)) := by
    rw [hy]
    have : r * √θ / (a * √S) * (a * (√u * (P - Q))) = (P - Q) / √ρ := by
      rw [← k1]; field_simp
    rw [mul_sub, this]; ring
  have B : r * √θ / (a * √S) * (ν * (a * √u)) = ν / √ρ := by rw [← k1]; field_simp
  have C : |r * (√θ / a * (Y / √S)) - (P - Q) / √ρ| ≤ ν / √ρ := by
    rw [A, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < r * √θ / (a * √S)), ← B]
    exact mul_le_mul_of_nonneg_left e1 (by positivity)
  refine ⟨by rw [show r * (√θ / a * (Y / √S) - F) - ((P - Q) / √ρ - r * F) = r * (√θ / a * (Y / √S)) - (P - Q) / √ρ by ring]; exact C, ?_⟩
  have G : √θ / a / θ * √S / r * (a * d₀) = √ρ * (-M - N) := by
    rw [hd, show √θ / a / θ * √S / r * (a * (√u * (-M / u - 1 / u * N))) = √θ * √S * √u / (θ * r * u) * (-M - N) by field_simp, k2,
      show r * √ρ * θ * √u * √u = r * √ρ * θ * √u ^ 2 by ring, vq]
    field_simp
  have H : √θ / a / θ * (L / 2 * (Y / √S)) / r = L * σ / (2 * r ^ 6) * (r * (√θ / a * (Y / √S))) := by
    rw [show L * σ / (2 * r ^ 6) = L * (θ * σ) / (2 * r ^ 6 * θ) by field_simp, ht]; field_simp
  have I : |√θ / a / θ * √S / r * (a * d₀ - D)| ≤ ν' * √ρ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine le_of_mul_le_mul_right ?_ v0
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq ?_)
    rw [show √θ / a / θ * √S / r * (ν' * a) = ν' * (√θ * √S) / (θ * r) by field_simp, k2]; field_simp
  rw [show (√θ / a / θ * (√S * D - L / 2 * (Y / √S)) - F₁) / r - (√ρ * (-M - N) - L * σ / (2 * r ^ 6) * ((P - Q) / √ρ) - F₁ / r) =
    -(√θ / a / θ * √S / r * (a * d₀ - D)) - L * σ / (2 * r ^ 6) * (r * (√θ / a * (Y / √S)) - (P - Q) / √ρ) by
      rw [← G, mul_sub (L * σ / (2 * r ^ 6)), ← H]; ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_neg _).trans_le I) ?_)
  rw [abs_mul, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos (by positivity : 0 < 2 * r ^ 6)]
  exact mul_le_mul_of_nonneg_left C (by positivity)

end Mathri.Special.BesselN
