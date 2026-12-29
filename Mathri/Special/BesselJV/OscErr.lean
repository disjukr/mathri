/-
The error of the oscillating form for a real order `a ≥ 0` where `u = 1/r ≤ 343/2000` and `g = a²·u³ ≤ 1/5`: if its residual is at most
`e·(u + g)` (`Res`), the form is within `1.768·e·(u + g/3)` of the amplitude `√(2/π)·√u` for `J_a` and `Y_a` (`osc_j`, `osc_y`), and `x·y'`
within `1.803·e·(u + g/3)` of `√(2/π)/√u` (`osc_dj`, `osc_dy`). There `F² ≤ (5/4)·(2/π)·u` for every solution of the amplitude `√(2/π)` (`size`),
so for `J_a² + Y_a²` too. The two Wronskians with the form are the components of one vector, as `cos t·J_a + sin t·Y_a` is a solution.
-/
module

public import Mathri.Special.BesselJV.Osc
public import Mathri.Special.BesselN.OscErr
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Filter Topology

variable {a r φ : ℝ} {F G : ℝ → ℝ}

theorem gN_nn {a x : ℝ} (h : a ^ 2 < x ^ 2) : 0 ≤ gN (a ^ 2) x := mul_nonneg (sq_nonneg a) (pow_nonneg (uN_pos h).le 3)

private theorem size_num {A R c s N F D al f : ℝ} (hR : 2000 / 343 ≤ R) (hN : N ≤ 1 / 5 * R ^ 3) (hc : c ≤ 543 / 1000 * R ^ 2) (c0 : 0 < c)
    (s0 : 0 < s) (s2 : s ^ 2 = R ^ 2 + c) (hal : al * (2 * (R ^ 2 + c)) = R ^ 2 + N) (N0 : 0 ≤ N) (hf : R ^ 2 / (R ^ 2 + c) ≤ f)
    (E : s * ((D + al * F) ^ 2 / (R ^ 2 + c) + f * F ^ 2) ≤ A) : R * F ^ 2 ≤ 5 / 4 * A ∧ D ^ 2 ≤ 13 / 10 * (A * R) := by
  have R0 : 0 < R := by linarith only [hR]
  have hs : s ≤ 12422 / 10000 * R := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [s2]; linarith only [hc, sq_nonneg R]
  have hal1 : al ≤ 1858 / 10000 * R := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (R ^ 2 + c))
    rw [hal]
    have := mul_nonneg (sub_nonneg.2 hR) (sq_nonneg R)
    have p := mul_pos R0 c0
    linarith only [this, hN, p, sq_nonneg R]
  have hal0 : 0 ≤ al := by
    refine nonneg_of_mul_nonneg_left (b := 2 * (R ^ 2 + c)) ?_ (by positivity)
    rw [hal]; positivity
  have F0 := sq_nonneg F
  have E2 : (D + al * F) ^ 2 + R ^ 2 * F ^ 2 ≤ A * s := by
    have e : s * ((D + al * F) ^ 2 / (R ^ 2 + c) + R ^ 2 / (R ^ 2 + c) * F ^ 2) ≤ A := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ s0.le) E
      have := mul_le_mul_of_nonneg_right hf F0
      linarith only [this]
    have e2 : s * ((D + al * F) ^ 2 / (R ^ 2 + c) + R ^ 2 / (R ^ 2 + c) * F ^ 2) = ((D + al * F) ^ 2 + R ^ 2 * F ^ 2) / s := by
      rw [← s2]; field_simp
    rwa [e2, div_le_iff₀ s0] at e
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (D + al * F) ^ 2 + R ^ 2 * F ^ 2).trans E2) s0
  have E3 := E2.trans (mul_le_mul_of_nonneg_left hs A0)
  have AR : 0 ≤ A * R := by positivity
  constructor
  · refine le_of_mul_le_mul_left ?_ R0
    linarith only [E3, AR, sq_nonneg (D + al * F)]
  · have a2 : (al * F) ^ 2 ≤ (1858 / 10000) ^ 2 * (R ^ 2 * F ^ 2) := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hal0 hal1 2) F0
      linarith only [this]
    have k := sq_nonneg (7 / 200 * (D + al * F) + al * F)
    have p : 0 ≤ R ^ 2 * F ^ 2 := by positivity
    linarith only [E3, a2, k, AR, p]

/-- `F² ≤ (5/4)·r²·u`, `(x·F')²·u ≤ 1.3·r²`. -/
theorem size (h : SV a r φ F G) (a0 : 0 ≤ a) {x : ℝ} (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) :
    F x ^ 2 ≤ 5 / 4 * (r ^ 2 * uN (a ^ 2) x) ∧ (a * F x - x * G x) ^ 2 * uN (a ^ 2) x ≤ 13 / 10 * r ^ 2 := by
  have d0 := sub_pos.2 hN
  obtain ⟨R, R0, hR, hu'⟩ : ∃ R : ℝ, 0 < R ∧ R ^ 2 = x ^ 2 - a ^ 2 ∧ uN (a ^ 2) x = 1 / R :=
    ⟨_, Real.sqrt_pos.2 d0, Real.sq_sqrt d0.le, rfl⟩
  have R6 : 2000 / 343 ≤ R := by
    rw [hu', div_le_div_iff₀ R0 (by norm_num)] at hu; linarith only [hu]
  have gr : a ^ 2 ≤ 1 / 5 * R ^ 3 := by
    rw [gN, hu', one_div_pow, mul_one_div, div_le_iff₀ (by positivity)] at hg; exact hg
  obtain ⟨c, hc, c0, c1, c2⟩ := c_ex R6 gr
  have E := en_le h a0 hc hx (lt_of_pow_lt_pow_left₀ 2 hx.le hN).le
  rw [en, ← hR] at E
  have Rc : 0 < R ^ 2 + c := by positivity
  have hf : R ^ 2 / (R ^ 2 + c) ≤ ph (a ^ 2) c (x ^ 2) := by
    have e : ph (a ^ 2) c (x ^ 2) = R ^ 2 / (R ^ 2 + c) + x ^ 2 * (x ^ 2 / 4 + a ^ 2 - c) / (R ^ 2 + c) ^ 3 := by
      rw [ph, ← hR]; field_simp; ring
    have : 0 ≤ x ^ 2 / 4 + a ^ 2 - c := by linarith only [c2, hR]
    rw [e]; exact le_add_of_nonneg_right (by positivity)
  have hal : x ^ 2 / (2 * (R ^ 2 + c)) * (2 * (R ^ 2 + c)) = R ^ 2 + a ^ 2 := by
    rw [div_mul_cancel₀ _ (by positivity)]; linarith only [hR]
  obtain ⟨p, q⟩ := size_num R6 gr c1 c0 (Real.sqrt_pos.2 Rc) (Real.sq_sqrt Rc.le) hal (sq_nonneg a) hf E
  rw [hu', mul_one_div, mul_one_div, mul_div_assoc', le_div_iff₀ R0, div_le_iff₀ R0]
  exact ⟨by linarith only [p], by linarith only [q]⟩

private theorem ang {R S c s E : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (hR : |R| ≤ E) (hS : |S| ≤ E) : (R * c - S * s) ^ 2 ≤ 2 * E ^ 2 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) hR 2
  have b := pow_le_pow_left₀ (abs_nonneg _) hS 2
  rw [sq_abs] at a b
  have : (R * c - S * s) ^ 2 + (R * s + S * c) ^ 2 = R ^ 2 + S ^ 2 := by
    linear_combination (R ^ 2 + S ^ 2) * hc
  linarith only [this, a, b, sq_nonneg (R * s + S * c)]

/-- `w' = F·ρ/x`. -/
private theorem wr_has (h : SV a r φ F G) {x ρ : ℝ} (hx : 0 < x) {y d : ℝ → ℝ} (hy : HasDerivAt y (d x / x) x)
    (hd : HasDerivAt d (((a ^ 2 - x ^ 2) * y x + ρ) / x) x) :
    HasDerivAt (fun x => F x * d x - (a * F x - x * G x) * y x) (F x * ρ / x) x := by
  refine (((h.d0 x hx).mul hd).sub ((h.d1 x hx).mul hy)).congr_deriv ?_
  field_simp; ring

/-- One Wronskian with the form. -/
theorem one_wr {δ e u₀ g₀ : ℝ} (h : SV a r φ F G) (r0 : 0 < r) (a0 : 0 ≤ a) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0)
    (he : 0 ≤ e) (hR : Res e u₀ g₀ p q) (hu0 : u₀ ≤ 343 / 2000) (hg0 : g₀ ≤ 1 / 5) {x : ℝ} (hx : 0 < x) (hN : a ^ 2 < x ^ 2)
    (hu : uN (a ^ 2) x ≤ u₀) (hg : gN (a ^ 2) x ≤ g₀) :
    |(F x * oD a δ p q x - (a * F x - x * G x) * oY a δ p q x) - r * Real.sin (φ - (δ - a * (Real.pi / 2)))| ≤
      15812 / 10000 * r * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) := by
  have hX : ∀ t, x ≤ t → 0 < t ∧ a ^ 2 < t ^ 2 := fun t ht => ⟨hx.trans_le ht, hN.trans_le (pow_le_pow_left₀ hx.le ht 2)⟩
  obtain ⟨y0, y1⟩ := oY_asy a0 δ hp hq
  have L := wr_lim (s := 1) h.a0 h.asy_d (by simpa only [one_mul] using y0) (by simpa only [one_mul] using y1)
  rw [mul_one] at L
  refine from_inf hx hN (fun t ht => wr_has h (hX t ht).1 (oY_has δ p q a0 (hX t ht).1 (hX t ht).2) (oD_has δ p q a0 (hX t ht).1 (hX t ht).2))
    (fun t ht => ?_) L
  obtain ⟨t0, tN⟩ := hX t ht
  have u0 := uN_pos tN
  have g0 := gN_nn tN
  have ul := uN_anti hx hN ht
  have gl : gN (a ^ 2) t ≤ g₀ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0.le ul 3) (by positivity)).trans hg
  obtain ⟨r1, r2⟩ := hR _ _ u0.le (ul.trans hu) g0 gl
  have F2 := (size h a0 t0 tN ((ul.trans hu).trans hu0) (gl.trans hg0)).1
  have T2 := ang (Real.cos_sq_add_sin_sq (thV a δ t)) r1 r2
  have hgu : uN (a ^ 2) t ^ 3 + a ^ 2 * uN (a ^ 2) t ^ 5 = uN (a ^ 2) t ^ 2 * (uN (a ^ 2) t + gN (a ^ 2) t) := by
    rw [gN]; ring
  rw [hgu]
  generalize rs 2 p q (uN (a ^ 2) t) (gN (a ^ 2) t) * Real.cos (thV a δ t) -
    rs (-2) q p (uN (a ^ 2) t) (gN (a ^ 2) t) * Real.sin (thV a δ t) = T at *
  generalize F t = F at *
  generalize gN (a ^ 2) t = g at *
  generalize uN (a ^ 2) t = u at *
  have s2 := Real.sq_sqrt u0.le
  have k : |F * T| ≤ 15812 / 10000 * r * e * √u * (u + g) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have m := mul_le_mul F2 T2 (sq_nonneg _) (by positivity)
    have p : 0 ≤ r ^ 2 * u * (e * (u + g)) ^ 2 := by positivity
    calc (F * T) ^ 2 = F ^ 2 * T ^ 2 := by ring
      _ ≤ _ := m
      _ ≤ (15812 / 10000) ^ 2 * (r ^ 2 * u * (e * (u + g)) ^ 2) := by linarith only [p]
      _ = (15812 / 10000 * r * e * √u * (u + g)) ^ 2 := by
        linear_combination -(15812 / 10000) ^ 2 * r ^ 2 * e ^ 2 * (u + g) ^ 2 * s2
  have e1 : F * (√u * (t ^ 2 * u) * T) / t = t * u * √u * (F * T) := by field_simp
  rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left k (by positivity)).trans (le_of_eq ?_)
  linear_combination 15812 / 10000 * r * e * (u + g) * t * u * s2

/-- `|p·v - q·u| ≤ B·C` from the lengths of `(p, q)`, `(u, v)`. -/
private theorem cs {p q u v B C : ℝ} (B0 : 0 ≤ B) (C0 : 0 ≤ C) (h : p ^ 2 + q ^ 2 ≤ B ^ 2) (k : u ^ 2 + v ^ 2 ≤ C ^ 2) : |q * u - p * v| ≤ B * C := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg B0 C0)
  have := mul_le_mul h k (by positivity) (by positivity)
  linarith only [this, sq_nonneg (p * u + q * v)]

/-- `J_a² + Y_a² ≤ (5/4)·(2/π)·u`, and the derivatives. -/
theorem size_jy (a0 : 0 ≤ a) {x : ℝ} (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ 343 / 2000) (hg : gN (a ^ 2) x ≤ 1 / 5) :
    jV a x ^ 2 + yV a x ^ 2 ≤ (11181 / 10000 * (rA * √(uN (a ^ 2) x))) ^ 2 ∧
      jD a x ^ 2 + yD a x ^ 2 ≤ (11402 / 10000 * (rA / √(uN (a ^ 2) x))) ^ 2 := by
  have u0 := uN_pos hN
  have s0 := Real.sqrt_pos.2 u0
  have s2 := Real.sq_sqrt u0.le
  have r0 := rA_pos
  have k := fun t => size ((sv_j a0).rot (sv_y a0) t) a0 hx hN hu hg
  constructor
  · refine vec fun t => abs_le_of_sq_le_sq ((k t).1.trans ?_) (by positivity)
    rw [mul_pow, mul_pow, s2]
    have : 0 ≤ rA ^ 2 * uN (a ^ 2) x := by positivity
    linarith only [this]
  · refine vec fun t => abs_le_of_sq_le_sq ?_ (by positivity)
    have := (k t).2
    rw [mul_pow, div_pow rA, s2, mul_div_assoc', le_div_iff₀ u0]
    rw [show a * (Real.cos t * jV a x + Real.sin t * yV a x) - x * (Real.cos t * jV (a + 1) x + Real.sin t * yV (a + 1) x) =
      Real.cos t * jD a x + Real.sin t * yD a x by rw [jD, yD]; ring] at this
    linarith only [this, sq_nonneg rA]

private theorem osc_both {δ e u₀ g₀ α β : ℝ} (a0 : 0 ≤ a) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hu0 : u₀ ≤ 343 / 2000) (hg0 : g₀ ≤ 1 / 5) {x : ℝ} (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ u₀)
    (hg : gN (a ^ 2) x ≤ g₀) (h1 : Real.sin (-(Real.pi / 4) - δ) = β) (h2 : Real.cos (-(Real.pi / 4) - δ) = α) :
    |rA * oY a δ p q x - (α * jV a x + β * yV a x)| ≤ 1768 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA * √(uN (a ^ 2) x)) ∧
      |rA * oD a δ p q x - (α * jD a x + β * yD a x)| ≤ 1803 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA / √(uN (a ^ 2) x)) := by
  have r0 := rA_pos
  have u0 := uN_pos hN
  have g0 := gN_nn hN
  have s0 := Real.sqrt_pos.2 u0
  obtain ⟨S, Sd⟩ := size_jy a0 hx hN (hu.trans hu0) (hg.trans hg0)
  have W := wr_jy a0 hx
  rw [← rA_sq] at W
  -- the vector of the two Wronskians
  have V : (jV a x * oD a δ p q x - jD a x * oY a δ p q x - rA * β) ^ 2 + (yV a x * oD a δ p q x - yD a x * oY a δ p q x + rA * α) ^ 2 ≤
      (15812 / 10000 * rA * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3)) ^ 2 := by
    refine vec fun t => ?_
    have := one_wr (δ := δ) ((sv_j a0).rot (sv_y a0) t) r0 a0 hp hq he hR hu0 hg0 hx hN hu hg
    rw [show phA a - t - (δ - a * (Real.pi / 2)) = -(Real.pi / 4) - δ - t by rw [phA]; ring, Real.sin_sub, h1, h2] at this
    refine le_of_eq_of_le ?_ this
    congr 1; rw [jD, yD]; ring
  generalize oD a δ p q x = d at *
  generalize oY a δ p q x = y at *
  generalize jV a x = J at *
  generalize yV a x = Y at *
  generalize jD a x = K at *
  generalize yD a x = L at *
  generalize uN (a ^ 2) x = u at *
  generalize gN (a ^ 2) x = g at *
  generalize rA = r at *
  have p : 0 ≤ e * (u + g / 3) := by positivity
  have q := cs (by positivity) (by positivity) S V
  have q' := cs (by positivity) (by positivity) Sd V
  constructor
  · refine le_of_mul_le_mul_left ?_ r0
    have e1 : r * |r * y - (α * J + β * Y)| = |Y * (J * d - K * y - r * β) - J * (Y * d - L * y + r * α)| := by
      rw [← abs_of_pos r0, ← abs_mul, abs_of_pos r0]; congr 1; linear_combination -y * W
    have t : 0 ≤ e * (u + g / 3) * (r ^ 2 * √u) := by positivity
    rw [e1]; refine q.trans ?_; linarith only [t]
  · refine le_of_mul_le_mul_left ?_ r0
    have e1 : r * |r * d - (α * K + β * L)| = |L * (J * d - K * y - r * β) - K * (Y * d - L * y + r * α)| := by
      rw [← abs_of_pos r0, ← abs_mul, abs_of_pos r0]; congr 1; linear_combination -d * W
    have t : 0 ≤ e * (u + g / 3) * (r ^ 2 / √u) := by positivity
    rw [e1]; refine q'.trans ?_
    have e2 : 11402 / 10000 * (r / √u) * (15812 / 10000 * r * e * (u + g / 3)) = 11402 / 10000 * (15812 / 10000) * (e * (u + g / 3) * (r ^ 2 / √u)) := by
      ring
    have e3 : r * (1803 / 1000 * e * (u + g / 3) * (r / √u)) = 1803 / 1000 * (e * (u + g / 3) * (r ^ 2 / √u)) := by ring
    rw [e2, e3]; linarith only [t]

/-- **The oscillating form of `J_a`**, and of `x·J_a'`. -/
theorem osc_j {e u₀ g₀ : ℝ} (a0 : 0 ≤ a) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hu0 : u₀ ≤ 343 / 2000) (hg0 : g₀ ≤ 1 / 5) {x : ℝ} (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ u₀)
    (hg : gN (a ^ 2) x ≤ g₀) :
    |rA * oY a (-(Real.pi / 4)) p q x - jV a x| ≤ 1768 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA * √(uN (a ^ 2) x)) ∧
      |rA * oD a (-(Real.pi / 4)) p q x - jD a x| ≤ 1803 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA / √(uN (a ^ 2) x)) := by
  simpa using osc_both (δ := -(Real.pi / 4)) (α := 1) (β := 0) a0 hp hq he hR hu0 hg0 hx hN hu hg (by simp) (by simp)

/-- **The oscillating form of `Y_a`**: a quarter turn later. -/
theorem osc_y {e u₀ g₀ : ℝ} (a0 : 0 ≤ a) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) (he : 0 ≤ e)
    (hR : Res e u₀ g₀ p q) (hu0 : u₀ ≤ 343 / 2000) (hg0 : g₀ ≤ 1 / 5) {x : ℝ} (hx : 0 < x) (hN : a ^ 2 < x ^ 2) (hu : uN (a ^ 2) x ≤ u₀)
    (hg : gN (a ^ 2) x ≤ g₀) :
    |rA * oY a (-(Real.pi / 4) - Real.pi / 2) p q x - yV a x| ≤ 1768 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA * √(uN (a ^ 2) x)) ∧
      |rA * oD a (-(Real.pi / 4) - Real.pi / 2) p q x - yD a x| ≤ 1803 / 1000 * e * (uN (a ^ 2) x + gN (a ^ 2) x / 3) * (rA / √(uN (a ^ 2) x)) := by
  simpa using osc_both (δ := -(Real.pi / 4) - Real.pi / 2) (α := 0) (β := 1) a0 hp hq he hR hu0 hg0 hx hN hu hg
    (by rw [show -(Real.pi / 4) - (-(Real.pi / 4) - Real.pi / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two])
    (by rw [show -(Real.pi / 4) - (-(Real.pi / 4) - Real.pi / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two])

end Mathri.Special.BesselJV
