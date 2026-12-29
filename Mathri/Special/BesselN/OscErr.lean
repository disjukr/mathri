/-
The error of the oscillating form for `J_n` and `Y_n`, every `n ≥ 2`, where `g = n²·u³ ≤ 101/1000`: if its residual is at most
`e·(u + g)` for the values of `u` and `g` from `x` on (`Res`), its error is at most `3.29·e·(u + g/3)` of the amplitude `√(2u/π)`
(`osc_j`, `osc_y`). Also `J_n² , Y_n² ≤ 1.16·(2u/π)` there (`size`).
-/
module

public import Mathri.Special.BesselN.Osc
public import Mathri.Special.BesselN.Lim
public import Mathri.Special.BesselN.Inf
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ Filter Topology

/-- The residual is at most `e·(u + g)` on the box. -/
def Res (e u₀ g₀ : ℝ) (p q : Pol) : Prop := ∀ u g : ℝ, 0 ≤ u → u ≤ u₀ → 0 ≤ g → g ≤ g₀ →
  |rs 2 p q u g| ≤ e * (u + g) ∧ |rs (-2) q p u g| ≤ e * (u + g)

theorem gN_nonneg {n : ℕ} {x : ℝ} (h : (n : ℝ) ^ 2 < x ^ 2) : 0 ≤ gN (n ^ 2) x :=
  mul_nonneg (by positivity) (pow_nonneg (uN_pos h).le 3)

theorem uN_anti {N x t : ℝ} (h0 : 0 < x) (h : N < x ^ 2) (ht : x ≤ t) : uN N t ≤ uN N x :=
  one_div_le_one_div_of_le (Real.sqrt_pos.2 (sub_pos.2 h)) (Real.sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ h0.le ht 2) N))

theorem size {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) (hA : Amp A f₀ f₁) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x)
    (hN : (n : ℝ) ^ 2 < x ^ 2) (hg : gN (n ^ 2) x ≤ 101 / 1000) : sN f₀ f₁ n x ^ 2 ≤ 29 / 25 * (A * uN (n ^ 2) x) := by
  have n2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have := pow_le_pow_left₀ (by norm_num) this 2
    linarith only [this]
  have E := en_le h hA (adm_A hn) hx (lt_of_pow_lt_pow_left₀ 2 hx.le hN).le
  have c0 := cA_pos (by omega : 1 ≤ n)
  have c3 := cA_cube n
  have cN : cA n ≤ 1 * (n : ℝ) ^ 2 := cA_le zero_le_one (by linarith only [n2])
  have d0 := sub_pos.2 hN
  have g0 := gN_nonneg hN
  have u0 := uN_pos hN
  -- with `r`
  obtain ⟨r, r0, hr, hu⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = x ^ 2 - (n : ℝ) ^ 2 ∧ uN (n ^ 2) x = 1 / r :=
    ⟨_, Real.sqrt_pos.2 d0, Real.sq_sqrt d0.le, rfl⟩
  have gr : (n : ℝ) ^ 2 ≤ 101 / 1000 * r ^ 3 := by
    rw [gN, hu, one_div_pow, mul_one_div, div_le_iff₀ (by positivity)] at hg; exact hg
  have cr : cA n ≤ 216 / 625 * r ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    have := pow_le_pow_left₀ (by positivity) gr 2
    have p : 0 ≤ r ^ 6 := by positivity
    rw [c3]; linarith only [this, p]
  rw [hu, mul_one_div, mul_div_assoc', le_div_iff₀ r0]
  rw [en, ← hr] at E
  have R0 : 0 < r ^ 2 + cA n := by positivity
  have hs : √(r ^ 2 + cA n) ≤ 29 / 25 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [cr]
  have s0 := Real.sqrt_pos.2 R0
  have s2 := Real.sq_sqrt R0.le
  have ph1 : r ^ 2 / (r ^ 2 + cA n) ≤ ph (n ^ 2) (cA n) (x ^ 2) := by
    have e : ph (n ^ 2) (cA n) (x ^ 2) = r ^ 2 / (r ^ 2 + cA n) + x ^ 2 * (x ^ 2 / 4 + n ^ 2 - cA n) / (r ^ 2 + cA n) ^ 3 := by
      rw [ph, ← hr]; field_simp; ring
    have : 0 ≤ x ^ 2 / 4 + (n : ℝ) ^ 2 - cA n := by linarith only [cN, sq_nonneg x]
    rw [e]; exact le_add_of_nonneg_right (by positivity)
  have F0 := sq_nonneg (sN f₀ f₁ n x)
  have E2 : √(r ^ 2 + cA n) * (r ^ 2 / (r ^ 2 + cA n) * sN f₀ f₁ n x ^ 2) ≤ A := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ s0.le) E
    exact (mul_le_mul_of_nonneg_right ph1 F0).trans (le_add_of_nonneg_left (by positivity))
  have e3 : √(r ^ 2 + cA n) * (r ^ 2 / (r ^ 2 + cA n) * sN f₀ f₁ n x ^ 2) = r ^ 2 * sN f₀ f₁ n x ^ 2 / √(r ^ 2 + cA n) := by
    field_simp; rw [s2]
  rw [e3, div_le_iff₀ s0] at E2
  have A0 : 0 ≤ A := by
    by_contra hh
    have := mul_neg_of_neg_of_pos (not_le.1 hh) s0
    have : 0 ≤ r ^ 2 * sN f₀ f₁ n x ^ 2 := by positivity
    linarith only [this, E2, ‹A * √(r ^ 2 + cA n) < 0›]
  have := E2.trans (mul_le_mul_of_nonneg_left hs A0)
  refine le_of_mul_le_mul_left ?_ r0
  linarith only [this]

private theorem ang {R S c s E : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (hR : |R| ≤ E) (hS : |S| ≤ E) : (R * c - S * s) ^ 2 ≤ 2 * E ^ 2 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) hR 2
  have b := pow_le_pow_left₀ (abs_nonneg _) hS 2
  rw [sq_abs] at a b
  have : (R * c - S * s) ^ 2 + (R * s + S * c) ^ 2 = R ^ 2 + S ^ 2 := by
    linear_combination (R ^ 2 + S ^ 2) * hc
  linarith only [this, a, b, sq_nonneg (R * s + S * c)]

/-- One Wronskian with the form. -/
theorem one_wr {a φ δ e u₀ g₀ : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) (a0 : 0 < a) (hA : Amp (a ^ 2) f₀ f₁) (h0 : Asy a φ f₀)
    (h1 : Asy a (φ - Real.pi / 2) f₁) {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0)
    (he : 0 ≤ e) (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀)
    (hg : gN (n ^ 2) x ≤ g₀) :
    |(sN f₀ f₁ n x * dO n δ p q x - dN f₀ f₁ n x * yO n δ p q x) - a * Real.sin (φ - δ)| ≤
      381 / 250 * a * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) := by
  have hX : ∀ t, x ≤ t → 0 < t ∧ (n : ℝ) ^ 2 < t ^ 2 := fun t ht => ⟨hx.trans_le ht, hN.trans_le (pow_le_pow_left₀ hx.le ht 2)⟩
  refine from_inf hx hN (fun t ht => wr_has h n (hX t ht).1 (yO_has δ p q (hX t ht).1 (hX t ht).2) (dO_has δ p q (hX t ht).1 (hX t ht).2))
    (fun t ht => ?_) (wr_lim h0 h1 n hp hq)
  obtain ⟨t0, tN⟩ := hX t ht
  have u0 := uN_pos tN
  have g0 := gN_nonneg tN
  have ul := uN_anti hx hN ht
  have gl : gN (n ^ 2) t ≤ g₀ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0.le ul 3) (by positivity)).trans hg
  obtain ⟨r1, r2⟩ := hR _ _ u0.le (ul.trans hu) g0 gl
  have F2 := size h hA hn t0 tN (gl.trans hg0)
  have T2 := ang (Real.cos_sq_add_sin_sq (thN n δ t)) r1 r2
  have hgu : uN ((n : ℝ) ^ 2) t ^ 3 + (n : ℝ) ^ 2 * uN (n ^ 2) t ^ 5 = uN (n ^ 2) t ^ 2 * (uN (n ^ 2) t + gN (n ^ 2) t) := by
    rw [gN]; ring
  rw [hgu]
  generalize rs 2 p q (uN (↑n ^ 2) t) (gN (↑n ^ 2) t) * Real.cos (thN n δ t) -
    rs (-2) q p (uN (↑n ^ 2) t) (gN (↑n ^ 2) t) * Real.sin (thN n δ t) = T at *
  generalize sN f₀ f₁ n t = F at *
  generalize gN ((n : ℝ) ^ 2) t = g at *
  generalize uN ((n : ℝ) ^ 2) t = u at *
  have s0 := Real.sqrt_nonneg u
  have s2 := Real.sq_sqrt u0.le
  have k : |F * T| ≤ 381 / 250 * a * e * √u * (u + g) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have m := mul_le_mul F2 T2 (sq_nonneg _) (by positivity)
    have p : 0 ≤ a ^ 2 * u * (e * (u + g)) ^ 2 := by positivity
    calc (F * T) ^ 2 = F ^ 2 * T ^ 2 := by ring
      _ ≤ _ := m
      _ ≤ (381 / 250) ^ 2 * (a ^ 2 * u * (e * (u + g)) ^ 2) := by linarith only [p]
      _ = (381 / 250 * a * e * √u * (u + g)) ^ 2 := by
        linear_combination -(381 / 250) ^ 2 * a ^ 2 * e ^ 2 * (u + g) ^ 2 * s2
  have e1 : F * (√u * (t ^ 2 * u) * T) / t = t * u * √u * (F * T) := by field_simp
  rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left k (by positivity)).trans (le_of_eq ?_)
  linear_combination 381 / 250 * a * e * (u + g) * t * u * s2

theorem a_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
theorem a_sq : √(2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by have := Real.pi_pos; positivity)

private theorem osc_both {δ e u₀ g₀ α β : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀) (hg : gN (n ^ 2) x ≤ g₀)
    (h1 : Real.sin (-(Real.pi / 4) - δ) = β) (h2 : Real.sin (-(Real.pi / 4) - Real.pi / 2 - δ) = -α) :
    |√(2 / Real.pi) * yO n δ p q x - (α * sN (jR 0) (jR 1) n x + β * sN (yR 0) (yR 1) n x)| ≤
      329 / 100 * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi * uN (n ^ 2) x) := by
  have a0 := a_pos
  have a2 := a_sq
  have wj := one_wr (δ := δ) sol_j a0 (by rw [a2]; exact amp_j) asy_j0 asy_j1 hn hp hq he hR hg0 hx hN hu hg
  have wy := one_wr (δ := δ) sol_y a0 (by rw [a2]; exact amp_y) asy_y0 asy_y1 hn hp hq he hR hg0 hx hN hu hg
  have sj := size sol_j amp_j hn hx hN (hg.trans hg0)
  have sy := size sol_y amp_y hn hx hN (hg.trans hg0)
  have W := wr_d wr_jy hx n
  rw [h1] at wj
  rw [h2] at wy
  have u0 := uN_pos hN
  have g0 := gN_nonneg hN
  rw [Real.sqrt_mul (by have := Real.pi_pos; positivity)]
  rw [← a2] at W sj sy
  generalize √(2 / Real.pi) = a at *
  generalize uN ((n : ℝ) ^ 2) x = u at *
  generalize gN ((n : ℝ) ^ 2) x = g at *
  have s0 := Real.sqrt_nonneg u
  have s2 := Real.sq_sqrt u0.le
  have B : ∀ F : ℝ, F ^ 2 ≤ 29 / 25 * (a ^ 2 * u) → |F| ≤ 10771 / 10000 * (a * √u) := fun F hF => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have p : 0 ≤ a ^ 2 * u := by positivity
    calc F ^ 2 ≤ _ := hF
      _ ≤ (10771 / 10000) ^ 2 * (a ^ 2 * u) := by linarith only [p]
      _ = (10771 / 10000 * (a * √u)) ^ 2 := by rw [mul_pow _ (a * √u), mul_pow a, s2]
  have r := of_wr (α := α / a) (β := β / a) (E := 381 / 250 * e * (u + g / 3) / a) (by positivity : 0 < a ^ 2) W rfl rfl
    (by convert wj using 1 <;> [congr 2; skip] <;> field_simp) (by convert wy using 1 <;> [congr 2; skip] <;> field_simp) (B _ sj) (B _ sy)
  have m := mul_le_mul_of_nonneg_left r a0.le
  rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0] at m
  rw [show a * yO n δ p q x - (α * sN (jR 0) (jR 1) n x + β * sN (yR 0) (yR 1) n x) =
    a * (yO n δ p q x - (α / a * sN (jR 0) (jR 1) n x + β / a * sN (yR 0) (yR 1) n x)) by field_simp]
  refine m.trans ?_
  have p : 0 ≤ e * (u + g / 3) * (a * √u) := by positivity
  have e1 : a * (2 * (10771 / 10000 * (a * √u)) * (381 / 250 * e * (u + g / 3) / a)) =
    2 * (10771 / 10000) * (381 / 250) * (e * (u + g / 3) * (a * √u)) := by field_simp
  rw [e1]; linarith only [p]

/-- **The oscillating form of `J_n`.** -/
theorem osc_j {e u₀ g₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀) (hg : gN (n ^ 2) x ≤ g₀) :
    |√(2 / Real.pi) * yO n (-(Real.pi / 4)) p q x - sN (jR 0) (jR 1) n x| ≤
      329 / 100 * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi * uN (n ^ 2) x) := by
  have := osc_both (δ := -(Real.pi / 4)) (α := 1) (β := 0) hn hp hq he hR hg0 hx hN hu hg (by simp)
    (by rw [show -(Real.pi / 4) - Real.pi / 2 - -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two])
  simpa using this

/-- **The oscillating form of `Y_n`**: a quarter turn later. -/
theorem osc_y {e u₀ g₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀) (hg : gN (n ^ 2) x ≤ g₀) :
    |√(2 / Real.pi) * yO n (-(Real.pi / 4) - Real.pi / 2) p q x - sN (yR 0) (yR 1) n x| ≤
      329 / 100 * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi * uN (n ^ 2) x) := by
  have := osc_both (δ := -(Real.pi / 4) - Real.pi / 2) (α := 0) (β := 1) hn hp hq he hR hg0 hx hN hu hg
    (by rw [show -(Real.pi / 4) - (-(Real.pi / 4) - Real.pi / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]) (by simp)
  simpa using this

end Mathri.Special.BesselN
