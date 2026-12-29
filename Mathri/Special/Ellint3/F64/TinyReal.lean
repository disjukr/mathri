/-
`0 < φ ≤ 2^-26`: `sin φ`, `Δ cos φ` and `b²` by powers of `φ`, and the term `X(m/ν)`, which is negligible for `1024 ≤ |ν|`.
-/
module

public import Mathri.Special.Ellint3.F32.Value
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real

variable {ν m φ : ℝ}

/-- `sin φ` and `sin²φ`. -/
theorem tn_sin (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 26) :
    |sin φ - φ * (1 - φ ^ 2 / 6)| ≤ 1 / 2 ^ 82 * φ ∧ |sin φ ^ 2 - φ ^ 2 * (1 - φ ^ 2 / 3)| ≤ 1 / 2 ^ 80 * φ ^ 2 ∧ 0 < sin φ ∧ sin φ ≤ φ ∧ φ ≤ 101 / 100 * sin φ := by
  have b := sin_bound (x := φ) (by rw [abs_of_pos h0]; exact h.trans (by norm_num))
  rw [abs_of_pos h0] at b
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h 2).trans (by norm_num)
  have p3 : φ ^ 4 ≤ 1 / 2 ^ 104 := (pow_le_pow_left₀ h0.le h 4).trans (by norm_num)
  have p4 : φ ^ 5 / 100 ≤ 1 / 2 ^ 82 * φ := by
    have := mul_le_mul_of_nonneg_left p3 h0.le
    norm_num at this ⊢; linarith only [this, h0]
  have q0 := sq_nonneg φ
  have s1 : |sin φ - φ * (1 - φ ^ 2 / 6)| ≤ 1 / 2 ^ 82 * φ := by
    rw [show φ * (1 - φ ^ 2 / 6) = φ - φ ^ 3 / 6 by ring]; exact b.trans p4
  have a := abs_le.1 s1
  have c := mul_le_mul_of_nonneg_left p2 h0.le
  have lo : φ ≤ 101 / 100 * sin φ := by norm_num at a c; linarith only [a.1, c, h0]
  refine ⟨s1, ?_, by linarith only [lo, h0], sin_le h0.le, lo⟩
  rw [show sin φ ^ 2 - φ ^ 2 * (1 - φ ^ 2 / 3) = (sin φ - φ * (1 - φ ^ 2 / 6)) * (sin φ + φ * (1 - φ ^ 2 / 6)) + φ ^ 2 * φ ^ 2 * φ ^ 2 / 36 by ring]
  have d : |sin φ + φ * (1 - φ ^ 2 / 6)| ≤ 2 * φ := by
    have e : φ * (1 - φ ^ 2 / 6) ≤ φ := mul_le_of_le_one_right h0.le (by linarith only [q0])
    have f : 0 ≤ φ * (1 - φ ^ 2 / 6) := mul_nonneg h0.le (by norm_num at p2; linarith only [p2])
    rw [abs_of_nonneg (by linarith only [f, lo, h0])]; linarith only [e, sin_le h0.le]
  have g := mul_le_mul s1 d (abs_nonneg _) (by positivity)
  rw [← abs_mul] at g
  have k : φ ^ 2 * φ ^ 2 * φ ^ 2 ≤ 1 / 2 ^ 104 * φ ^ 2 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul p2 p2 q0 (by positivity)).trans (by norm_num)) q0
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ φ ^ 2 * φ ^ 2 * φ ^ 2 / 36)]
  norm_num at g k ⊢; linarith only [g, k, q0]

theorem tn_in0 (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 26) : In0 m φ := by
  obtain ⟨-, -, s0, s1, -⟩ := tn_sin h0 h
  have c := one_sub_sq_div_two_le_cos (x := φ)
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h 2).trans (by norm_num)
  have c0 : 0 < cos φ := by norm_num at p2; linarith only [c, p2]
  refine ⟨⟨m0, m1, h0.le, h.trans (le_trans (by norm_num) (show (3 : ℝ) / 2 ≤ _ by linarith only [pi_gt_three])), ?_⟩, s0, c0⟩
  have := pow_pos c0 2
  linarith only [this, mul_le_mul_of_nonneg_right m1 (sq_nonneg (sin φ)), sin_sq_add_cos_sq φ]

/-- `Δ cos φ`. -/
theorem tn_E (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 26) :
    |dl m φ * cos φ - (1 - (1 + m) * φ ^ 2 / 2)| ≤ 1 / 2 ^ 101 ∧ 1 - 1 / 2 ^ 51 ≤ dl m φ * cos φ ∧ dl m φ * cos φ ≤ 1 := by
  obtain ⟨-, s2, s0, s1, -⟩ := tn_sin h0 h
  have i := tn_in0 m0 m1 h0 h
  have E0 := mul_pos i.D0 i.C0
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h 2).trans (by norm_num)
  have q0 := sq_nonneg φ
  have sq : (dl m φ * cos φ) ^ 2 = 1 - (1 + m) * sin φ ^ 2 + m * (sin φ ^ 2 * sin φ ^ 2) := by rw [mul_pow, i.hD, i.hC]; ring
  have t := pow_le_pow_left₀ s0.le s1 2
  have t0 := sq_nonneg (sin φ)
  have e1 : dl m φ * cos φ ≤ 1 :=
    (mul_le_mul (Real.sqrt_le_one.2 (by linarith only [mul_nonneg m0 t0])) (cos_le_one φ) i.C0.le zero_le_one).trans (one_mul 1).le
  generalize dl m φ * cos φ = E at *
  have ss : sin φ ^ 2 * sin φ ^ 2 ≤ 1 / 2 ^ 104 := (mul_le_mul (t.trans p2) (t.trans p2) t0 (by positivity)).trans (by norm_num)
  have pp : φ ^ 2 * φ ^ 2 ≤ 1 / 2 ^ 104 := (mul_le_mul p2 p2 q0 (by positivity)).trans (by norm_num)
  have a : |sin φ ^ 2 - φ ^ 2| ≤ 1 / 2 ^ 105 := by
    have b := abs_le.1 s2
    rw [abs_le]; norm_num at b pp p2 ⊢; constructor <;> linarith only [b.1, b.2, pp, p2, t]
  set A := (1 + m) * φ ^ 2 / 2 with hA
  have A0 : 0 ≤ A := by positivity
  have A1 : A ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul (show 1 + m ≤ 2 by linarith only [m1]) p2 q0 zero_le_two
    rw [hA]; linarith only [this]
  have AA : A * A ≤ 1 / 2 ^ 104 := (mul_le_mul A1 A1 A0 (by positivity)).trans (by norm_num)
  have k : |E ^ 2 - (1 - A) ^ 2| ≤ 1 / 2 ^ 102 := by
    have e : E ^ 2 - (1 - A) ^ 2 = -((1 + m) * (sin φ ^ 2 - φ ^ 2)) + m * (sin φ ^ 2 * sin φ ^ 2) - A * A := by rw [sq, hA]; ring
    have u : |(1 + m) * (sin φ ^ 2 - φ ^ 2)| ≤ 2 * (1 / 2 ^ 105) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [m0])]; exact mul_le_mul (by linarith only [m1]) a (abs_nonneg _) zero_le_two
    have v := mul_le_mul m1 ss (mul_nonneg t0 t0) zero_le_one
    have v0 := mul_nonneg m0 (mul_nonneg t0 t0)
    have u := abs_le.1 u
    rw [e, abs_le]; norm_num at u v AA ⊢; constructor <;> linarith only [u.1, u.2, v, v0, AA, mul_nonneg A0 A0]
  have f : |E - (1 - A)| * (E + (1 - A)) ≤ 1 / 2 ^ 102 := by
    have w : 0 ≤ E + (1 - A) := by norm_num at A1; linarith only [A1, E0]
    rw [← abs_of_nonneg w, ← abs_mul]; rwa [show (E - (1 - A)) * (E + (1 - A)) = E ^ 2 - (1 - A) ^ 2 by ring]
  have g : |E - (1 - A)| ≤ 1 / 2 ^ 101 := by
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ E + (1 - A) by norm_num at A1; linarith only [A1, E0]) (abs_nonneg (E - (1 - A)))
    norm_num at this f ⊢; linarith only [this, f]
  refine ⟨g, ?_, e1⟩
  have g := abs_le.1 g
  norm_num at g A1 ⊢; linarith only [g.1, A1]

/-- `X` is negligible. -/
theorem tn_X (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 26) (hν : 1024 ≤ |ν|) :
    |incX (m / ν) m φ| ≤ 1 / 2 ^ 59 * (sin φ / (1 + |ν| * sin φ ^ 2)) := by
  obtain ⟨-, -, s0, s1, s3⟩ := tn_sin h0 h
  have i := tn_in0 m0 m1 h0 h
  have p2 : sin φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ s0.le (s1.trans h) 2).trans (by norm_num)
  have σ0 := sq_nonneg (sin φ)
  have ν0 : 0 < |ν| := lt_of_lt_of_le (by norm_num) hν
  have hN : |m / ν| ≤ 1 / |ν| := by rw [abs_div, abs_of_nonneg m0]; exact div_le_div_of_nonneg_right m1 ν0.le
  have hN1 : |m / ν| ≤ 1 / 1024 := hN.trans (one_div_le_one_div_of_le (by norm_num) hν)
  have b : |incX (m / ν) m φ| ≤ 11 / 10 * (|m / ν| * sin φ ^ 2) * φ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := φ) (C := 11 / 10 * (|m / ν| * sin φ ^ 2))
      (f := fun θ => m / ν * sin θ ^ 2 * ((1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) fun θ ht => by
        rw [Set.uIoc_of_le h0.le] at ht
        have x1 := (sin_le_of ht.1.le ht.2 i.p1).2
        have x0 := sq_nonneg (sin θ)
        have y : abs (m / ν * sin θ ^ 2) ≤ |m / ν| * sin φ ^ 2 := by rw [abs_mul, abs_of_nonneg x0]; exact mul_le_mul_of_nonneg_left x1 (abs_nonneg _)
        have y1 : |m / ν| * sin φ ^ 2 ≤ 1 / 100 := (mul_le_mul hN1 p2 σ0 (by norm_num)).trans (by norm_num)
        have a : 99 / 100 ≤ 1 - m / ν * sin θ ^ 2 := by linarith only [(abs_le.1 y).2, y1]
        have d : 99 / 100 ≤ √(1 - m * sin θ ^ 2) := Real.le_sqrt_of_sq_le (by
          have := mul_le_mul m1 (x1.trans p2) x0 zero_le_one
          norm_num at this ⊢; linarith only [this])
        have k : 10 / 11 ≤ (1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2) := le_trans (by norm_num) (mul_le_mul a d (by norm_num) (by linarith only [a]))
        have k0 : 0 < (1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2) := by linarith only [k]
        have k' : ((1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ ≤ 11 / 10 := by
          rw [inv_le_comm₀ k0 (by norm_num)]; norm_num at k ⊢; exact k
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 k0), mul_comm (11 / 10 : ℝ)]
        exact mul_le_mul y k' (inv_nonneg.2 k0.le) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos h0] at this
    exact this
  refine b.trans ?_
  have q : |m / ν| * sin φ ^ 2 * (1 + |ν| * sin φ ^ 2) ≤ 1 / 2 ^ 61 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN σ0) (by positivity)).trans ?_
    rw [show 1 / |ν| * sin φ ^ 2 * (1 + |ν| * sin φ ^ 2) = sin φ ^ 2 / |ν| + sin φ ^ 2 * sin φ ^ 2 by field_simp]
    have a := div_le_div₀ (by positivity) p2 (by positivity) hν
    have c := mul_le_mul p2 p2 σ0 (by positivity)
    norm_num at a c ⊢; linarith only [a, c]
  have c0 : 0 < 1 + |ν| * sin φ ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ c0]
  have := mul_le_mul q s3 h0.le (by positivity)
  norm_num at this ⊢
  linarith only [this, s0]

/-- `Π` for `|ν|φ² ≤ 2^-42`: `φ·(1 + φ²(ν/3 + m/6))`. -/
theorem tn_poly (m0 : 0 ≤ m) (m1 : m ≤ 1) (h0 : 0 < φ) (h : φ ≤ 1 / 2 ^ 26) (hν : |ν| * φ ^ 2 ≤ 1 / 2 ^ 42) :
    ν * sin φ ^ 2 < 1 ∧ |φ * (1 + φ ^ 2 * (ν / 3 + m / 6)) - incP ν m φ| ≤ 1 / 2 ^ 78 * incP ν m φ := by
  obtain ⟨-, -, s0, s1, -⟩ := tn_sin h0 h
  have i := tn_in0 m0 m1 h0 h
  have p2 : φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h 2).trans (by norm_num)
  have q0 := sq_nonneg φ
  have w : ∀ θ, 0 ≤ θ → θ ≤ φ → |ν| * θ ^ 2 ≤ 1 / 2 ^ 42 := fun θ a b =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 2) (abs_nonneg _)).trans hν
  have hb : ν * sin φ ^ 2 < 1 := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le s1 2) (abs_nonneg ν)
    have b := mul_le_mul_of_nonneg_right (le_abs_self ν) (sq_nonneg (sin φ))
    norm_num at hν; linarith only [a, b, hν]
  refine ⟨hb, ?_⟩
  obtain ⟨e, ii, -⟩ := incP_int i.toAng hb
  -- the integrand
  have g : ∀ θ ∈ Set.Icc 0 φ, |piI ν m θ - (1 + (ν + m / 2) * θ ^ 2)| ≤ 1 / 2 ^ 80 := fun θ ht => by
    obtain ⟨t0, t1⟩ := ht
    have r2 : θ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ t0 t1 2).trans p2
    have r0 := sq_nonneg θ
    have hs : |sin θ ^ 2 - θ ^ 2| ≤ 1 / 2 ^ 50 * θ ^ 2 := by
      rcases t0.eq_or_lt with rfl | t0
      · simp
      · have a := abs_le.1 (tn_sin t0 (t1.trans h)).2.1
        have b := mul_le_mul_of_nonneg_left r2 r0
        rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b, r0, mul_nonneg r0 r0]
    have hνθ := w θ t0 t1
    have a : |ν * sin θ ^ 2 - ν * θ ^ 2| ≤ 1 / 2 ^ 92 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul_of_nonneg_left hs (abs_nonneg ν)
      norm_num at this hνθ ⊢; linarith only [this, hνθ]
    have b : |ν * θ ^ 2| ≤ 1 / 2 ^ 42 := by rw [abs_mul, abs_of_nonneg r0]; exact hνθ
    rw [show piI ν m θ = ((1 - ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹ from rfl]
    set σ := sin θ ^ 2 with hσ
    have σ0 : 0 ≤ σ := sq_nonneg _
    have c : |m * σ - m * θ ^ 2| ≤ 1 / 2 ^ 102 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg m0]
      have := mul_le_mul m1 hs (abs_nonneg _) zero_le_one
      norm_num at this r2 ⊢; linarith only [this, r2]
    have d0 : 0 ≤ m * θ ^ 2 := mul_nonneg m0 r0
    have d1 : m * θ ^ 2 ≤ 1 / 2 ^ 52 := (mul_le_mul m1 r2 r0 zero_le_one).trans (one_mul _).le
    have d2 := mul_nonneg m0 σ0
    generalize hM : m * σ = M at *
    generalize hz : m * θ ^ 2 = z at *
    generalize hy : ν * σ = y at *
    generalize hY : ν * θ ^ 2 = Y at *
    have a := abs_le.1 a; have b := abs_le.1 b; have c := abs_le.1 c
    have M1 : M ≤ 1 / 2 ^ 51 := by norm_num at c d1 ⊢; linarith only [c.2, d1]
    have MM : M * M ≤ 1 / 2 ^ 102 := (mul_le_mul M1 M1 d2 (by positivity)).trans (by norm_num)
    have dlo : 1 - M / 2 - 1 / 2 ^ 101 ≤ √(1 - M) := Real.le_sqrt_of_sq_le (by
      norm_num at M1 MM ⊢; nlinarith only [M1, MM, d2])
    have dhi : √(1 - M) ≤ 1 - M / 2 := by
      rw [Real.sqrt_le_left (by norm_num at M1; linarith only [M1])]; nlinarith only [sq_nonneg M]
    have ya : |y| ≤ 1 / 2 ^ 41 := by rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2]
    have y2 := abs_le.1 ya
    -- `(1 - y)√(1 - M)`
    have D : |(1 - y) * √(1 - M) - (1 - y - M / 2)| ≤ 1 / 2 ^ 91 := by
      have u : |√(1 - M) - (1 - M / 2)| ≤ 1 / 2 ^ 101 := by rw [abs_le]; constructor <;> linarith only [dlo, dhi]
      have v : |1 - y| ≤ 2 := by rw [abs_le]; norm_num at y2; constructor <;> linarith only [y2.1, y2.2]
      have x := mul_le_mul v u (abs_nonneg _) zero_le_two
      rw [← abs_mul] at x
      have x' := mul_le_mul ya M1 d2 (by positivity)
      have x'' : |y * (M / 2)| ≤ 1 / 2 ^ 92 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [d2] : 0 ≤ M / 2)]; norm_num at x' ⊢; linarith only [x']
      rw [show (1 - y) * √(1 - M) - (1 - y - M / 2) = (1 - y) * (√(1 - M) - (1 - M / 2)) + y * (M / 2) by ring]
      refine (abs_add_le _ _).trans ?_; norm_num at x x'' ⊢; linarith only [x, x'']
    have D := abs_le.1 D
    generalize (1 - y) * √(1 - M) = G at *
    have G0 : 1 / 2 ≤ G := by norm_num at D y2 M1 ⊢; linarith only [D.1, y2.2, M1]
    have Gp : 0 < G := by linarith only [G0]
    rw [show 1 + (ν + m / 2) * θ ^ 2 = 1 + (Y + z / 2) by rw [← hY, ← hz]; ring]
    set s := Y + z / 2 with hs'
    have s1 : |s| ≤ 1 / 2 ^ 41 := by rw [hs', abs_le]; norm_num at b d1 ⊢; constructor <;> linarith only [b.1, b.2, d0, d1]
    have r : |G - (1 - s)| ≤ 1 / 2 ^ 90 := by
      clear_value s
      rw [abs_le]; norm_num at D a c ⊢; constructor <;> linarith only [D.1, D.2, a.1, a.2, c.1, c.2, hs'.le, hs'.ge]
    have ssq : s ^ 2 ≤ 1 / 2 ^ 82 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) s1 2).trans (by norm_num)
    rw [show G⁻¹ - (1 + s) = (s ^ 2 - (G - (1 - s)) * (1 + s)) / G by field_simp; ring, abs_div, abs_of_pos Gp, div_le_iff₀ Gp]
    have x : |(G - (1 - s)) * (1 + s)| ≤ 1 / 2 ^ 90 * 2 := by
      rw [abs_mul]; refine mul_le_mul r ?_ (abs_nonneg _) (by positivity)
      have := abs_le.1 s1; rw [abs_le]; norm_num at this; constructor <;> linarith only [this.1, this.2]
    have x := abs_le.1 x
    rw [abs_le]; norm_num at x ssq ⊢; constructor <;> linarith only [x.1, x.2, ssq, sq_nonneg s, G0]
  have I0 : IntervalIntegrable (fun θ : ℝ => 1 + (ν + m / 2) * θ ^ 2) MeasureTheory.volume 0 φ := (by fun_prop : Continuous _).intervalIntegrable _ _
  have J : ∫ θ in (0 : ℝ)..φ, (1 + (ν + m / 2) * θ ^ 2) = φ * (1 + φ ^ 2 * (ν / 3 + m / 6)) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]; simp; ring
  have N := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := φ) (C := 1 / 2 ^ 80) (f := fun θ => piI ν m θ - (1 + (ν + m / 2) * θ ^ 2)) fun θ ht => by
    rw [Set.uIoc_of_le h0.le] at ht; exact g θ ⟨ht.1.le, ht.2⟩
  rw [intervalIntegral.integral_sub ii I0, J, ← e, Real.norm_eq_abs, sub_zero, abs_of_pos h0] at N
  have N := abs_le.1 N
  have z : |φ ^ 2 * (ν / 3 + m / 6)| ≤ 1 / 4 := by
    have a : |φ ^ 2 * ν| ≤ 1 / 2 ^ 42 := by rw [abs_mul, abs_of_nonneg q0, mul_comm]; exact hν
    have b := mul_le_mul p2 m1 m0 (by positivity)
    have a := abs_le.1 a
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b, mul_nonneg q0 m0]
  have z' := mul_le_mul_of_nonneg_left (abs_le.1 z).1 h0.le
  rw [abs_le]; norm_num at N z' ⊢
  constructor <;> linarith only [N.1, N.2, z', h0]

end Mathri.Special.Ellint3.F64
