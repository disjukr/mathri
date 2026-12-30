/-
The rest of the series of `betainc_reg` from its 60th term, `S_60`, by `d + (r_61 - r_60)·r_60·d³`, `d = 1/(1 - r_60)`, within `12/10^5` (`srP_near`):
what this leaves of the recurrence of `S_k`, by five intervals of `y`.
-/
module

public import Mathri.Special.BetaincReg.F64.SerReal
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

/-- The start of the series. -/
noncomputable def srP (A B y : ℝ) (k : ℕ) : ℝ :=
  1 / (1 - srr A B y k) + (srr A B y (k + 1) - srr A B y k) * srr A B y k * (1 / (1 - srr A B y k)) ^ 3

/-- What is left, with `s = r - δ`, `t = s - δ·(1 - w)`. -/
private theorem resid {r δ w : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (δ0 : 0 ≤ δ) (δr : δ ≤ r) (w0 : 0 ≤ w) :
    ∃ f, 0 ≤ f ∧ f ≤ w * (1 / (1 - r)) ^ 2 * (1 / (1 - r) - 1) + δ * (1 / (1 - r)) ^ 3 * (3 * (1 / (1 - r)) - 1) ∧
      1 / (1 - r) + (r - δ - r) * r * (1 / (1 - r)) ^ 3 - 1 - r * (1 / (1 - (r - δ)) + (r - δ - δ * (1 - w) - (r - δ)) * (r - δ) * (1 / (1 - (r - δ))) ^ 3) =
        -(r * δ * f) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (1 - r) := ⟨_, rfl⟩
  have p : 0 < 1 - r := by linarith only [r1]
  have d1 : 1 ≤ d := by rw [hd, le_div_iff₀ p]; linarith only [r0]
  have dr : d * (1 - r) = 1 := by rw [hd]; field_simp
  have u0 : 0 < 1 + δ * d := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / (1 + δ * d) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qu : q * (1 + δ * d) = 1 := by rw [hq]; field_simp
  have q1 : q ≤ 1 := by rw [hq, div_le_one u0]; linarith only [mul_nonneg δ0 (by linarith only [d1] : 0 ≤ d)]
  have e : 1 / (1 - (r - δ)) = d * q := by
    rw [div_eq_iff (by linarith only [p, δ0])]
    linear_combination (-1 : ℝ) * qu - q * dr
  have e1 : 1 ≤ d * q := by
    rw [← e, le_div_iff₀ (by linarith only [p, δ0])]; linarith only [δr]
  have e2 : (1 - (r - δ)) * (d * q) = 1 := by rw [← e]; field_simp [(by linarith only [p, δ0] : 1 - (r - δ) ≠ 0)]
  have q2 : 1 - q = δ * d * q := by linarith only [qu]
  have d0 : 0 < d := by linarith only [d1]
  have a0 : 0 ≤ 1 - q := by linarith only [q1]
  have c1 : 0 ≤ d * (1 + q + q ^ 2) - q := by
    have := mul_le_mul d1 (le_refl (1 + q + q ^ 2)) (by positivity) d0.le
    linarith only [this, sq_nonneg q]
  have c2 : d * (1 + q + q ^ 2) - q ≤ 3 * d - 1 := by
    have := mul_nonneg a0 (by linarith only [mul_nonneg d0.le q0.le, d1] : 0 ≤ d * (2 + q) - 1)
    linarith only [this]
  have b1 : 1 - q ≤ δ * d := by rw [q2]; exact mul_le_of_le_one_right (by positivity) q1
  have b2 : q ^ 2 * (d * q - 1) ≤ d - 1 := by
    have h : d * q - 1 ≤ d - 1 := by linarith only [mul_le_of_le_one_right d0.le q1]
    exact (mul_le_of_le_one_left (by linarith only [e1]) (pow_le_one₀ q0.le q1)).trans h
  refine ⟨d ^ 2 * ((1 - q) * (d * (1 + q + q ^ 2) - q)) + w * d ^ 2 * (q ^ 2 * (d * q - 1)), ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg a0 c1)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith only [e1])))
  · rw [← hd]
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul b1 c2 c1 (by positivity)) (by positivity : 0 ≤ d ^ 2)
    have m2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ w * d ^ 2)
    linarith only [m1, m2]
  · rw [e, ← hd]
    have h1 : d - 1 = r * d := by linarith only [dr]
    have h2 : (r - δ) * (d * q) = d * q - 1 := by linarith only [e2]
    have h3 : d - d * q = δ * d ^ 2 * q := by rw [show d - d * q = d * (1 - q) by ring, q2]; ring
    have h4 : (r - δ) * (d * q) ^ 3 = (d * q - 1) * (d * q) ^ 2 := by rw [← h2]; ring
    linear_combination h1 + r * h3 + r * δ * (1 - w) * h4

/-- The numbers of an interval. -/
private theorem piece {r δ w R Δ W : ℝ} (r0 : 0 ≤ r) (δ0 : 0 ≤ δ) (δr : δ ≤ r) (w0 : 0 ≤ w) (hr : r ≤ R) (hδ : δ ≤ Δ) (hw : w ≤ W) (R1 : R < 1)
    (n : R * Δ * (W * (1 / (1 - R)) ^ 2 * (1 / (1 - R) - 1) + Δ * (1 / (1 - R)) ^ 3 * (3 * (1 / (1 - R)) - 1)) ≤ 119 / 1000000) :
    |1 / (1 - r) + (r - δ - r) * r * (1 / (1 - r)) ^ 3 - 1 - r * (1 / (1 - (r - δ)) + (r - δ - δ * (1 - w) - (r - δ)) * (r - δ) * (1 / (1 - (r - δ))) ^ 3)| ≤
      119 / 1000000 := by
  obtain ⟨f, f0, f1, e⟩ := resid r0 (hr.trans_lt R1) δ0 δr w0
  have p : 0 < 1 - R := by linarith only [R1]
  have d1 : 1 ≤ 1 / (1 - r) := by rw [le_div_iff₀ (by linarith only [p, hr])]; linarith only [r0]
  have dD : 1 / (1 - r) ≤ 1 / (1 - R) := one_div_le_one_div_of_le p (by linarith only [hr])
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  generalize 1 / (1 - r) = d at *
  generalize 1 / (1 - R) = D at *
  have d0 : 0 ≤ d := by linarith only [d1]
  have D0 : 0 ≤ D := d0.trans dD
  have W0 := w0.trans hw
  have Δ0 := δ0.trans hδ
  have m1 : w * d ^ 2 * (d - 1) ≤ W * D ^ 2 * (D - 1) :=
    mul_le_mul (mul_le_mul hw (pow_le_pow_left₀ d0 dD 2) (by positivity) W0) (by linarith only [dD]) (by linarith only [d1]) (by positivity)
  have m2 : δ * d ^ 3 * (3 * d - 1) ≤ Δ * D ^ 3 * (3 * D - 1) :=
    mul_le_mul (mul_le_mul hδ (pow_le_pow_left₀ d0 dD 3) (by positivity) Δ0) (by linarith only [dD]) (by linarith only [d1]) (by positivity)
  exact (mul_le_mul (mul_le_mul hr hδ δ0 (r0.trans hr)) (f1.trans (add_le_add m1 m2)) f0 (mul_nonneg (r0.trans hr) Δ0)).trans n

variable {A B y : ℝ}

/-- An interval `[y0, y1]` of `y`, where `B ≥ b`. -/
private theorem inter (hA : 8 ≤ A) (h1 : 1 ≤ B) (h8 : B ≤ 8) (h0 : 0 < y) (h : A * y ≤ B * (1 + 1 / 2 ^ 40) - B * y + y / 2) {k : ℕ} (hk : 60 ≤ k) {y0 y1 b : ℝ}
    (a1 : y0 ≤ y) (a2 : y ≤ y1) (a3 : y0 ≤ 1) (hb : b ≤ B) {R Δ W : ℝ} (n1 : y1 + (8 * (1 + 1 / 2 ^ 40) - 17 / 2 * y0) / 69 ≤ R)
    (n2 : (8 * (1 + 1 / 2 ^ 40) - 17 / 2 * y0) / 69 ≤ Δ * (b + 62)) (n3 : 2 ≤ W * (b + 63)) (W0 : 0 ≤ W) (Δ0 : 0 ≤ Δ) (R1 : R < 1)
    (n : R * Δ * (W * (1 / (1 - R)) ^ 2 * (1 / (1 - R) - 1) + Δ * (1 / (1 - R)) ^ 3 * (3 * (1 / (1 - R)) - 1)) ≤ 119 / 1000000) :
    |srP A B y k - 1 - srr A B y k * srP A B y (k + 1)| ≤ 119 / 1000000 ∧ srr A B y k ≤ R := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = B + 1 + k := ⟨_, rfl⟩
  have k60 : (60 : ℝ) ≤ k := by exact_mod_cast hk
  have m0 : B + 61 ≤ m := by linarith only [hm, k60]
  have m1 : 0 < m := by linarith only [m0, h1]
  obtain ⟨H, hH⟩ : ∃ H, H = (A - 1) * y := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by linarith only [hA]) h0.le
  have H1 : H ≤ B * (1 + 1 / 2 ^ 40) - (B + 1 / 2) * y0 := by
    have := mul_le_mul_of_nonneg_left a1 (by linarith only [h1] : 0 ≤ B + 1 / 2)
    linarith only [hH, h, this]
  have Hm : H / m ≤ (8 * (1 + 1 / 2 ^ 40) - 17 / 2 * y0) / 69 := by
    rw [div_le_div_iff₀ m1 (by norm_num)]
    have t0 : 0 ≤ 8 * (1 + 1 / 2 ^ 40) - 17 / 2 * y0 ∨ 8 * (1 + 1 / 2 ^ 40) - 17 / 2 * y0 < 0 := le_or_gt _ _
    have t1 : 0 ≤ (8 - B) * (61 * (1 + 1 / 2 ^ 40 - y0) + y0 / 2) := mul_nonneg (by linarith only [h8]) (by linarith only [a3])
    rcases t0 with t0 | t0
    · have := mul_le_mul_of_nonneg_left m0 t0
      linarith only [H1, this, t1]
    · exfalso
      have : 0 ≤ (8 - B) * (1 - y0) := mul_nonneg (by linarith only [h8]) (by linarith only [a3])
      linarith only [H1, H0, t0, this, h8]
  have e0 : srr A B y k = y + H / m := by unfold srr; rw [← hm, hH]; field_simp; rw [hm]; ring
  have e1 : srr A B y (k + 1) = y + H / m - H / (m * (m + 1)) := by
    unfold srr; push_cast; rw [show B + 1 + (k + 1 : ℝ) = m + 1 by rw [hm]; ring, hH]; field_simp; rw [hm]; ring
  have e2 : srr A B y (k + 1 + 1) = y + H / m - H / (m * (m + 1)) - H / (m * (m + 1)) * (1 - 2 / (m + 2)) := by
    unfold srr; push_cast; rw [show B + 1 + (k + 1 + 1 : ℝ) = m + 2 by rw [hm]; ring, hH]; field_simp; rw [hm]; ring
  have hR : y + H / m ≤ R := by linarith only [a2, Hm, n1]
  have δ1 : H / (m * (m + 1)) ≤ Δ := by
    rw [← div_div, div_le_iff₀ (by linarith only [m1])]
    exact Hm.trans (n2.trans (mul_le_mul_of_nonneg_left (by linarith only [m0, hb]) Δ0))
  refine ⟨?_, by rw [e0]; exact hR⟩
  unfold srP
  rw [e0, e1, e2]
  refine piece (by positivity) (by positivity) ?_ (by positivity) hR δ1 ?_ R1 n
  · rw [← div_div]
    refine (div_le_self (by positivity) (by linarith only [m1])).trans (by linarith only [h0])
  · rw [div_le_iff₀ (by linarith only [m1])]
    exact n3.trans (mul_le_mul_of_nonneg_left (by linarith only [m0, hb]) W0)

private theorem all (hA : 8 ≤ A) (h1 : 1 ≤ B) (h8 : B ≤ 8) (h0 : 0 < y) (h : 2 * (A + (B - 1) / 2) * y ≤ B * (1 + 1 / 2 ^ 40) * (2 - y)) {k : ℕ} (hk : 60 ≤ k) :
    |srP A B y k - 1 - srr A B y k * srP A B y (k + 1)| ≤ 119 / 1000000 ∧ srr A B y k ≤ 3 / 5 := by
  have By : 0 < B * y := by positivity
  have h' : A * y ≤ B * (1 + 1 / 2 ^ 40) - B * y + y / 2 := by linarith only [h, By]
  have hY : y * (15 + 2 * B) ≤ 2 * B * (1 + 1 / 2 ^ 40) := by
    have := mul_le_mul_of_nonneg_right hA h0.le
    linarith only [this, h, By]
  have y1 : y ≤ 51615 / 100000 := by
    by_contra c
    have := mul_lt_mul_of_pos_right (not_le.1 c) (by linarith only [h1] : 0 < 15 + 2 * B)
    linarith only [this, hY, h8]
  have lb : ∀ {y0 b : ℝ}, y0 ≤ y → 0 ≤ y0 → y0 ≤ 9 / 10 → 2 * b * (1 + 1 / 2 ^ 40 - y0) ≤ 15 * y0 → b ≤ B := fun {y0 b} g1 g2 g4 g3 => by
    have := mul_le_mul_of_nonneg_right g1 (by linarith only [h1] : 0 ≤ 15 + 2 * B)
    refine le_of_mul_le_mul_right ?_ (by linarith only [g4] : 0 < 1 + 1 / 2 ^ 40 - y0)
    linarith only [this, hY, g3]
  rcases le_or_gt y (3 / 10) with c1 | c1
  · obtain ⟨a, b⟩ := inter hA h1 h8 h0 h' hk h0.le c1 (by norm_num) h1 (R := 417 / 1000) (Δ := 185 / 100000) (W := 32 / 1000) (by
      norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a, b.trans (by norm_num)⟩
  rcases le_or_gt y (42 / 100) with c2 | c2
  · obtain ⟨a, b⟩ := inter hA h1 h8 h0 h' hk c1.le c2 (by norm_num) (lb (b := 32 / 10) c1.le (by norm_num) (by norm_num) (by norm_num))
      (R := 500 / 1000) (Δ := 122 / 100000) (W := 303 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a, b.trans (by norm_num)⟩
  rcases le_or_gt y (47 / 100) with c3 | c3
  · obtain ⟨a, b⟩ := inter hA h1 h8 h0 h' hk c2.le c3 (by norm_num) (lb (b := 54 / 10) c2.le (by norm_num) (by norm_num) (by norm_num))
      (R := 5345 / 10000) (Δ := 96 / 100000) (W := 293 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a, b.trans (by norm_num)⟩
  rcases le_or_gt y (1 / 2) with c4 | c4
  · obtain ⟨a, b⟩ := inter hA h1 h8 h0 h' hk c3.le c4 (by norm_num) (lb (b := 66 / 10) c3.le (by norm_num) (by norm_num) (by norm_num))
      (R := 5582 / 10000) (Δ := 847 / 1000000) (W := 288 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a, b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := inter hA h1 h8 h0 h' hk c4.le y1 (by norm_num) (lb (b := 749 / 100) c4.le (by norm_num) (by norm_num) (by norm_num))
      (R := 57053 / 100000) (Δ := 7825 / 10000000) (W := 2838 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a, b.trans (by norm_num)⟩

/-- **The rest of the series.** -/
theorem srP_near (hA : 8 ≤ A) (h1 : 1 ≤ B) (h8 : B ≤ 8) (h0 : 0 < y) (h2 : y < 1) (h : 2 * (A + (B - 1) / 2) * y ≤ B * (1 + 1 / 2 ^ 40) * (2 - y)) :
    |srP A B y 60 - srS A B y 60| ≤ 119 / 1000000 * srS A B y 60 ∧ srr A B y 60 ≤ 3 / 5 := by
  have A0 : 0 < A := by linarith only [hA]
  have B0 : 0 < B := by linarith only [h1]
  have g := fun {k : ℕ} (hk : 60 ≤ k) => all hA h1 h8 h0 h hk
  refine ⟨srS_near (M := 100) A0 B0 h0 h2 (fun k hk => (g hk).1) (fun k hk => ?_) fun k hk => ?_, (g le_rfl).2⟩
  · have r1 := (g hk).2
    have r2 := (g (Nat.le_succ_of_le hk)).2
    have p1 := (srr_pos A0 B0 h0 k).le
    have p2 := (srr_pos A0 B0 h0 (k + 1)).le
    unfold srP
    change srr A B y (k + 1) ≤ _ at r2
    generalize srr A B y k = r at *
    generalize srr A B y (k + 1) = s at *
    have d : 1 / (1 - r) ≤ 5 / 2 := by rw [div_le_iff₀ (by linarith only [r1])]; linarith only [r1]
    have d0 : 0 ≤ 1 / (1 - r) := div_nonneg zero_le_one (by linarith only [r1])
    have m := pow_le_pow_left₀ d0 d 3
    have a : |(s - r) * r| ≤ 1 * 1 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith only [r1, p2], by linarith only [r2, p1]⟩)
        (abs_le.2 ⟨by linarith only [p1], by linarith only [r1]⟩) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg d0, abs_mul, abs_of_nonneg (pow_nonneg d0 3)]
    have := mul_le_mul a m (pow_nonneg d0 3) (by norm_num)
    refine (add_le_add d this).trans (by norm_num)
  · exact (srS_le A0 B0 h0 h2 (ρ := 3 / 5) (by norm_num) fun j hj => (g (hk.trans hj)).2).trans (by norm_num)

end Mathri.Special.BetaincReg.F64
