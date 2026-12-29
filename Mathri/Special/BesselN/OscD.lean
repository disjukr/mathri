/-
The error of the derivative of the oscillating form, beside `Mathri.Special.BesselN.OscErr`: `x·y'` is within
`3.7·e·(u + g/3)·√(2/π)/√u` of `x·J_n'`, `x·Y_n'` (`osc_dj`, `osc_dy`), and `(x·J_n')² ≤ 1.44·(2/π)/u` (`size_d`).
-/
module

public import Mathri.Special.BesselN.OscErr
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ Filter Topology

theorem size_d {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) (hA : Amp A f₀ f₁) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x)
    (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ 1 / 8) (hg : gN (n ^ 2) x ≤ 101 / 1000) :
    dN f₀ f₁ n x ^ 2 * uN (n ^ 2) x ≤ 36 / 25 * A := by
  have F2 := size h hA hn hx hN hg
  have n2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have := pow_le_pow_left₀ (by norm_num) this 2
    linarith only [this]
  have E := en_le h hA (adm_A hn) hx (lt_of_pow_lt_pow_left₀ 2 hx.le hN).le
  have c0 := cA_pos (by omega : 1 ≤ n)
  have c3 := cA_cube n
  have cN : cA n ≤ 1 * (n : ℝ) ^ 2 := cA_le zero_le_one (by linarith only [n2])
  have d0 := sub_pos.2 hN
  obtain ⟨r, r0, hr, hu'⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = x ^ 2 - (n : ℝ) ^ 2 ∧ uN (n ^ 2) x = 1 / r :=
    ⟨_, Real.sqrt_pos.2 d0, Real.sq_sqrt d0.le, rfl⟩
  have r8 : 8 ≤ r := by
    rw [hu', div_le_div_iff₀ r0 (by norm_num)] at hu; linarith only [hu]
  have gr : (n : ℝ) ^ 2 ≤ 101 / 1000 * r ^ 3 := by
    rw [gN, hu', one_div_pow, mul_one_div, div_le_iff₀ (by positivity)] at hg; exact hg
  have cr : cA n ≤ 216 / 625 * r ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    have := pow_le_pow_left₀ (by positivity) gr 2
    have p : 0 ≤ r ^ 6 := by positivity
    rw [c3]; linarith only [this, p]
  rw [hu', mul_one_div, mul_div_assoc', le_div_iff₀ r0] at F2
  rw [hu', mul_one_div, div_le_iff₀ r0]
  rw [en, ← hr] at E
  have R0 : 0 < r ^ 2 + cA n := by positivity
  have hs : √(r ^ 2 + cA n) ≤ 29 / 25 * r := by
    rw [Real.sqrt_le_left (by positivity)]; linarith only [cr]
  have s0 := Real.sqrt_pos.2 R0
  have s2 := Real.sq_sqrt R0.le
  have ph0 : 0 ≤ ph (n ^ 2) (cA n) (x ^ 2) := by
    have e : ph (n ^ 2) (cA n) (x ^ 2) = r ^ 2 / (r ^ 2 + cA n) + x ^ 2 * (x ^ 2 / 4 + n ^ 2 - cA n) / (r ^ 2 + cA n) ^ 3 := by
      rw [ph, ← hr]; field_simp; ring
    have : 0 ≤ x ^ 2 / 4 + (n : ℝ) ^ 2 - cA n := by linarith only [cN, sq_nonneg x]
    rw [e]; positivity
  have A0 : 0 ≤ A := by
    have : 0 ≤ sN f₀ f₁ n x ^ 2 * r := by positivity
    linarith only [this, F2]
  have al0 : 0 ≤ x ^ 2 / (2 * (r ^ 2 + cA n)) := by positivity
  have al1 : x ^ 2 / (2 * (r ^ 2 + cA n)) ≤ 113 / 1000 * r := by
    rw [div_le_iff₀ (by positivity)]
    have p := mul_nonneg r0.le c0.le
    have q := mul_nonneg (sub_nonneg.2 r8) (sq_nonneg r)
    linarith only [p, q, gr, hr]
  generalize x ^ 2 / (2 * (r ^ 2 + cA n)) = al at *
  generalize sN f₀ f₁ n x = F at *
  generalize dN f₀ f₁ n x = D at *
  have e1 : (D + al * F) ^ 2 ≤ 29 / 25 * (A * r) := by
    have e : √(r ^ 2 + cA n) * ((D + al * F) ^ 2 / (r ^ 2 + cA n)) ≤ A := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ s0.le) E
      exact le_add_of_nonneg_right (by positivity)
    have e2 : √(r ^ 2 + cA n) * ((D + al * F) ^ 2 / (r ^ 2 + cA n)) = (D + al * F) ^ 2 / √(r ^ 2 + cA n) := by
      field_simp; rw [s2]
    rw [e2, div_le_iff₀ s0] at e
    have := mul_le_mul_of_nonneg_left hs A0
    linarith only [e, this]
  have e3 : (al * F) ^ 2 ≤ (113 / 1000) ^ 2 * (29 / 25 * (A * r)) := by
    have a := pow_le_pow_left₀ al0 al1 2
    have b := mul_le_mul_of_nonneg_right a (sq_nonneg F)
    have c := mul_le_mul_of_nonneg_left F2 r0.le
    linarith only [b, c]
  have e4 : D ^ 2 ≤ 9 / 8 * (D + al * F) ^ 2 + 9 * (al * F) ^ 2 := by
    linarith only [sq_nonneg (D + al * F + 8 * (al * F))]
  have : 0 ≤ A * r := by positivity
  linarith only [e1, e3, e4, this]

private theorem of_wr_d {w F G D K y d a b α β B E : ℝ} (hw : 0 < w) (hW : F * K - D * G = w) (ha : F * d - D * y = a) (hb : G * d - K * y = b)
    (e1 : |a - β * w| ≤ w * E) (e2 : |b - -(α * w)| ≤ w * E) (hF : |D| ≤ B) (hG : |K| ≤ B) :
    |d - (α * D + β * K)| ≤ 2 * B * E := by
  have e : w * (d - (α * D + β * K)) = K * (a - β * w) - D * (b - -(α * w)) := by
    rw [← ha, ← hb, ← hW]; ring
  have B0 := (abs_nonneg D).trans hF
  refine le_of_mul_le_mul_left ?_ hw
  rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have p := mul_le_mul hG e1 (abs_nonneg _) B0
  have q := mul_le_mul hF e2 (abs_nonneg _) B0
  linarith only [p, q]

private theorem osc_d {δ e u₀ g₀ α β : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) (hu0 : u₀ ≤ 1 / 8) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀)
    (hg : gN (n ^ 2) x ≤ g₀)
    (h1 : Real.sin (-(Real.pi / 4) - δ) = β) (h2 : Real.sin (-(Real.pi / 4) - Real.pi / 2 - δ) = -α) :
    |√(2 / Real.pi) * dO n δ p q x - (α * dN (jR 0) (jR 1) n x + β * dN (yR 0) (yR 1) n x)| * √(uN (n ^ 2) x) ≤
      37 / 10 * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi) := by
  have a0 := a_pos
  have a2 := a_sq
  have wj := one_wr (δ := δ) sol_j a0 (by rw [a2]; exact amp_j) asy_j0 asy_j1 hn hp hq he hR hg0 hx hN hu hg
  have wy := one_wr (δ := δ) sol_y a0 (by rw [a2]; exact amp_y) asy_y0 asy_y1 hn hp hq he hR hg0 hx hN hu hg
  have sj := size_d sol_j amp_j hn hx hN (hu.trans hu0) (hg.trans hg0)
  have sy := size_d sol_y amp_y hn hx hN (hu.trans hu0) (hg.trans hg0)
  have W := wr_d wr_jy hx n
  rw [h1] at wj
  rw [h2] at wy
  have u0 := uN_pos hN
  have g0 := gN_nonneg hN
  rw [← a2] at W sj sy
  generalize √(2 / Real.pi) = a at *
  generalize uN ((n : ℝ) ^ 2) x = u at *
  generalize gN ((n : ℝ) ^ 2) x = g at *
  have s0 := Real.sqrt_pos.2 u0
  have s2 := Real.sq_sqrt u0.le
  have B : ∀ D : ℝ, D ^ 2 * u ≤ 36 / 25 * a ^ 2 → |D| ≤ 6 / 5 * a / √u := fun D hD => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, s2, le_div_iff₀ u0]; linarith only [hD]
  have r := of_wr_d (α := α / a) (β := β / a) (E := 381 / 250 * e * (u + g / 3) / a) (by positivity : 0 < a ^ 2) W rfl rfl
    (by convert wj using 1 <;> [congr 2; skip] <;> field_simp) (by convert wy using 1 <;> [congr 2; skip] <;> field_simp) (B _ sj) (B _ sy)
  have m := mul_le_mul_of_nonneg_left r (mul_pos a0 s0).le
  rw [show a * dO n δ p q x - (α * dN (jR 0) (jR 1) n x + β * dN (yR 0) (yR 1) n x) =
    a * (dO n δ p q x - (α / a * dN (jR 0) (jR 1) n x + β / a * dN (yR 0) (yR 1) n x)) by field_simp, abs_mul, abs_of_pos a0,
    mul_right_comm]
  refine m.trans ?_
  have p : 0 ≤ e * (u + g / 3) * a := by positivity
  have e1 : a * √u * (2 * (6 / 5 * a / √u) * (381 / 250 * e * (u + g / 3) / a)) = 2 * (6 / 5) * (381 / 250) * (e * (u + g / 3) * a) := by field_simp
  rw [e1]; linarith only [p]

theorem osc_dj {e u₀ g₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) (hu0 : u₀ ≤ 1 / 8) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀)
    (hg : gN (n ^ 2) x ≤ g₀) :
    |√(2 / Real.pi) * dO n (-(Real.pi / 4)) p q x - dN (jR 0) (jR 1) n x| * √(uN (n ^ 2) x) ≤
      37 / 10 * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi) := by
  have := osc_d (δ := -(Real.pi / 4)) (α := 1) (β := 0) hn hp hq he hR hg0 hu0 hx hN hu hg (by simp)
    (by rw [show -(Real.pi / 4) - Real.pi / 2 - -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two])
  simpa using this

theorem osc_dy {e u₀ g₀ : ℝ} {n : ℕ} (hn : 2 ≤ n) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hg0 : g₀ ≤ 101 / 1000) (hu0 : u₀ ≤ 1 / 8) {x : ℝ} (hx : 0 < x) (hN : (n : ℝ) ^ 2 < x ^ 2) (hu : uN (n ^ 2) x ≤ u₀)
    (hg : gN (n ^ 2) x ≤ g₀) :
    |√(2 / Real.pi) * dO n (-(Real.pi / 4) - Real.pi / 2) p q x - dN (yR 0) (yR 1) n x| * √(uN (n ^ 2) x) ≤
      37 / 10 * e * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi) := by
  have := osc_d (δ := -(Real.pi / 4) - Real.pi / 2) (α := 0) (β := 1) hn hp hq he hR hg0 hu0 hx hN hu hg
    (by rw [show -(Real.pi / 4) - (-(Real.pi / 4) - Real.pi / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]) (by simp)
  simpa using this

end Mathri.Special.BesselN
