/-
The step that the program takes, on real numbers. `T` is Taylor's polynomial of `f`, over the slope at 0; `d1` any start with a small residual
`F = T(d1) - u` (checked by the program), `d = d1 - F q` one step of Newton's method on `T`. Then the root of `f` is next to `d`.
-/
module

public import Mathri.Special.BetaincInv.Rem

@[expose] public section

namespace Mathri.Special.BetaincInv

/-- Taylor's polynomial over the slope, from `h`, `r3`, `r4`, `r5`. -/
noncomputable def tay (h c3 c4 c5 d : ℝ) : ℝ := d + h * d ^ 2 / 2 + c3 * d ^ 3 / 6 + c4 * d ^ 4 / 24 + c5 * d ^ 5 / 120

/-- Its divided difference. -/
noncomputable def tds (h c3 c4 c5 d e : ℝ) : ℝ :=
  1 + h * (d + e) / 2 + c3 * (d ^ 2 + d * e + e ^ 2) / 6 + c4 * (d ^ 3 + d ^ 2 * e + d * e ^ 2 + e ^ 3) / 24 +
    c5 * (d ^ 4 + d ^ 3 * e + d ^ 2 * e ^ 2 + d * e ^ 3 + e ^ 4) / 120

theorem tay_sub (h c3 c4 c5 d e : ℝ) : tay h c3 c4 c5 d - tay h c3 c4 c5 e = (d - e) * tds h c3 c4 c5 d e := by unfold tay tds; ring

/-- The bounds of `h`, `r3`, `r4`, `r5` in the scale of the interval. -/
structure Coef (h c3 c4 c5 D p2 p3 p4 p5 : ℝ) : Prop where
  h2 : |h| * D ≤ p2
  h3 : |c3| * D ^ 2 ≤ p3
  h4 : |c4| * D ^ 3 ≤ p4
  h5 : |c5| * D ^ 4 ≤ p5

variable {h c3 c4 c5 D p2 p3 p4 p5 : ℝ}

private theorem part {c D p x : ℝ} {k : ℕ} (hc : |c| * D ^ k ≤ p) {n : ℝ} (n0 : 0 ≤ n) (hx : |x| ≤ n * D ^ k) : |c * x| ≤ n * p := by
  rw [abs_mul]
  calc |c| * |x| ≤ |c| * (n * D ^ k) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = n * (|c| * D ^ k) := by ring
    _ ≤ n * p := mul_le_mul_of_nonneg_left hc n0

/-- The divided difference near 1. -/
theorem tds_near (C : Coef h c3 c4 c5 D p2 p3 p4 p5) {d e : ℝ} (hd : |d| ≤ D) (he : |e| ≤ D) :
    |tds h c3 c4 c5 d e - 1| ≤ p2 + p3 / 2 + p4 / 6 + p5 / 24 := by
  have x1 := part (k := 1) (by simpa using C.h2) (n := 2) (by norm_num) (x := d + e) (by have := add_le' hd he; rw [pow_one]; linarith only [this])
  have d2 := pow_le' hd 2; have e2 := pow_le' he 2; have d3 := pow_le' hd 3; have e3 := pow_le' he 3; have d4 := pow_le' hd 4; have e4 := pow_le' he 4
  have x2 := part (n := 3) C.h3 (by norm_num) (x := d ^ 2 + d * e + e ^ 2) ((add_le' (add_le' d2 (mul_le' hd he)) e2).trans (le_of_eq (by ring)))
  have x3 := part (n := 4) C.h4 (by norm_num) (x := d ^ 3 + d ^ 2 * e + d * e ^ 2 + e ^ 3)
    ((add_le' (add_le' (add_le' d3 (mul_le' d2 he)) (mul_le' hd e2)) e3).trans (le_of_eq (by ring)))
  have x4 := part (n := 5) C.h5 (by norm_num) (x := d ^ 4 + d ^ 3 * e + d ^ 2 * e ^ 2 + d * e ^ 3 + e ^ 4)
    ((add_le' (add_le' (add_le' (add_le' d4 (mul_le' d3 he)) (mul_le' d2 e2)) (mul_le' hd e3)) e4).trans (le_of_eq (by ring)))
  have E : tds h c3 c4 c5 d e - 1 = h * (d + e) / 2 + c3 * (d ^ 2 + d * e + e ^ 2) / 6 + c4 * (d ^ 3 + d ^ 2 * e + d * e ^ 2 + e ^ 3) / 24 +
    c5 * (d ^ 4 + d ^ 3 * e + d ^ 2 * e ^ 2 + d * e ^ 3 + e ^ 4) / 120 := by unfold tds; ring
  rw [E]
  rw [abs_le] at *
  constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2]

/-- **One step of Newton's method on `T`** from `e` to within `τ` of `e - F q`, `q = 1 - w + w^2`, `w = h e + c3 e^2/2`. -/
theorem newton (C : Coef h c3 c4 c5 D p2 p3 p4 p5) {d e u q w φ τ : ℝ} (hd : |d| ≤ D) (he : |e| ≤ D) (hφ : |tay h c3 c4 c5 e - u| ≤ φ)
    (hw : w = h * e + c3 * e ^ 2 / 2) (hq : q = 1 - w + w ^ 2) (hτ : |d - (e - (tay h c3 c4 c5 e - u) * q)| ≤ τ)
    (hm : |d - e| ≤ 1 / 2 ^ 11 * D) (b2 : p2 ≤ 1 / 20) (b3 : p3 ≤ 1 / 200) (b4 : p4 ≤ 1 / 1500) (b5 : p5 ≤ 1 / 8000) :
    |tay h c3 c4 c5 d - u| ≤ 1 / 3400 * φ + 11 / 10 * τ := by
  have D0 := (abs_nonneg _).trans hd
  set F := tay h c3 c4 c5 e - u with hF
  set S := tds h c3 c4 c5 d e with hS
  have φ0 := (abs_nonneg _).trans hφ
  have τ0 := (abs_nonneg _).trans hτ
  have p20 := (mul_nonneg (abs_nonneg _) D0).trans C.h2
  have p30 := (mul_nonneg (abs_nonneg _) (pow_nonneg D0 _)).trans C.h3
  have n1 := (tds_near C hd he).trans (show _ ≤ (1 : ℝ) / 18 by linarith only [b2, b3, b4, b5])
  -- w
  have w1 : |h * e| ≤ p2 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans C.h2
  have w2 := part (n := 1) C.h3 (by norm_num) (x := e ^ 2) (by simpa using pow_le' he 2)
  have hw1 : |w| ≤ 21 / 400 := by
    rw [hw]; rw [abs_le] at *; constructor <;> linarith only [w1.1, w1.2, w2.1, w2.2, b2, b3]
  -- S - 1 - w
  have d2 := pow_le' hd 2; have e2 := pow_le' he 2; have d3 := pow_le' hd 3; have e3 := pow_le' he 3; have d4 := pow_le' hd 4; have e4 := pow_le' he 4
  have x1 := part (k := 1) (by simpa using C.h2) (n := 1 / 2 ^ 11) (by norm_num) (x := d - e) (by rwa [pow_one])
  have x2 := part (n := 3 / 2 ^ 11) C.h3 (by norm_num) (x := (d - e) * (d + 2 * e))
    ((mul_le' hm (add_le' hd (by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left he (by norm_num) : |2 * e| ≤ 2 * D))).trans (le_of_eq (by ring)))
  have x3 := part (n := 4) C.h4 (by norm_num) (x := d ^ 3 + d ^ 2 * e + d * e ^ 2 + e ^ 3)
    ((add_le' (add_le' (add_le' d3 (mul_le' d2 he)) (mul_le' hd e2)) e3).trans (le_of_eq (by ring)))
  have x4 := part (n := 5) C.h5 (by norm_num) (x := d ^ 4 + d ^ 3 * e + d ^ 2 * e ^ 2 + d * e ^ 3 + e ^ 4)
    ((add_le' (add_le' (add_le' (add_le' d4 (mul_le' d3 he)) (mul_le' d2 e2)) (mul_le' hd e3)) e4).trans (le_of_eq (by ring)))
  have hρ : |S - 1 - w| ≤ 131 / 1000000 := by
    have E : S - 1 - w = h * (d - e) / 2 + c3 * ((d - e) * (d + 2 * e)) / 6 + c4 * (d ^ 3 + d ^ 2 * e + d * e ^ 2 + e ^ 3) / 24 +
      c5 * (d ^ 4 + d ^ 3 * e + d ^ 2 * e ^ 2 + d * e ^ 3 + e ^ 4) / 120 := by rw [hS, hw]; unfold tds; ring
    rw [E]
    rw [abs_le] at x1 x2 x3 x4 ⊢
    constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2, b2, b3, b4, b5]
  -- 1 - q S = -w^3 - q (S - 1 - w)
  have w2' := pow_le' hw1 2; have w3 := pow_le' hw1 3
  have hq1 : |q| ≤ 1056 / 1000 := by
    rw [hq]; rw [abs_le] at hw1 w2' ⊢; constructor <;> norm_num at w2' ⊢ <;> linarith only [hw1.1, hw1.2, w2'.1, w2'.2]
  have hqS : |1 - q * S| ≤ 1 / 3400 := by
    have E : 1 - q * S = -(w ^ 3 + q * (S - 1 - w)) := by rw [hq]; ring
    rw [E, abs_neg]; exact (add_le' w3 (mul_le' hq1 hρ)).trans (by norm_num)
  have hS1 : |S| ≤ 11 / 10 := by
    rw [abs_le] at n1 ⊢; constructor <;> linarith only [n1.1, n1.2]
  have E : tay h c3 c4 c5 d - u = (1 - q * S) * F + S * (d - (e - F * q)) := by
    have := tay_sub h c3 c4 c5 d e
    rw [← hS] at this; rw [hF]; linear_combination this
  rw [E]
  exact add_le' (mul_le' hqS hφ) (mul_le' hS1 hτ)

/-- The derivatives at 0 in the scale of the interval. -/
theorem coef_of {g m s A B M δ : ℝ} (D0 : 0 < D) (hd : D ≤ δ) (g0 : 0 < g) (m0 : 0 ≤ m) (hs : |s| ≤ 1) (hA : g * D ≤ A) (hB : |h| * D ≤ B) (hM : m * D ^ 2 ≤ M) :
    Coef h (r3 g h m) (r4 g h m s) (r5 g h m s) D B (B ^ 2 + A * B + M) (A ^ 2 * B + 4 * (A * B ^ 2) + A * M + B ^ 3 + 3 * (B * M) + M * δ)
      (A ^ 3 * B + 11 * (A ^ 2 * B ^ 2) + A ^ 2 * M + 11 * (A * B ^ 3) + 13 * (A * B * M) + A * M * δ + B ^ 4 + 6 * (B ^ 2 * M) + 4 * (B * M * δ) + 3 * M ^ 2 +
        2 * (M * δ ^ 2)) := by
  have a : |g * D| ≤ A := by rwa [abs_of_pos (mul_pos g0 D0)]
  have b : |h * D| ≤ B := by rwa [abs_mul, abs_of_pos D0]
  have c : |m * D ^ 2| ≤ M := by rwa [abs_of_nonneg (mul_nonneg m0 (sq_nonneg D))]
  have e : |s * D| ≤ δ := by
    rw [abs_mul, abs_of_pos D0]; exact (mul_le_of_le_one_left D0.le hs).trans hd
  have e' : |(-(3 * s ^ 2 / 2) + 1 / 2) * D ^ 2| ≤ 2 * δ ^ 2 := by
    have s2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
    have s0 := sq_nonneg s
    exact mul_le' (abs_le.2 ⟨by linarith only [s2], by linarith only [s0]⟩) (pow_le' (by rwa [abs_of_pos D0]) 2)
  have cn : ∀ {x X : ℝ} (n : ℝ), 0 ≤ n → |x| ≤ X → |n * x| ≤ n * X ∧ |-(n * x)| ≤ n * X := fun {x X} n h0 hx => by
    have : |n * x| ≤ n * X := by rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hx h0
    exact ⟨this, by rwa [abs_neg]⟩
  have ng : ∀ {x X : ℝ}, |x| ≤ X → |-x| ≤ X := fun {x X} hx => by rwa [abs_neg]
  have ab : ∀ (x : ℝ) (k : ℕ), |x| * D ^ k = |x * D ^ k| := fun x k => by rw [abs_mul, abs_of_pos (pow_pos D0 k)]
  refine ⟨hB, ?_, ?_, ?_⟩ <;> rw [ab]
  · have E : r3 g h m * D ^ 2 = (h * D) ^ 2 + -(g * D * (h * D)) + -(m * D ^ 2) := by unfold r3; ring
    rw [E]; exact add_le' (add_le' (pow_le' b 2) (ng (mul_le' a b))) (ng c)
  · have E : r4 g h m s * D ^ 3 = (g * D) ^ 2 * (h * D) + -(4 * (g * D * (h * D) ^ 2)) + g * D * (m * D ^ 2) + (h * D) ^ 3 + -(3 * (h * D * (m * D ^ 2))) +
        -(m * D ^ 2 * (s * D)) := by unfold r4; ring
    rw [E]
    exact add_le' (add_le' (add_le' (add_le' (add_le' (mul_le' (pow_le' a 2) b) (cn 4 (by norm_num) (mul_le' a (pow_le' b 2))).2) (mul_le' a c)) (pow_le' b 3))
      (cn 3 (by norm_num) (mul_le' b c)).2) (ng (mul_le' c e))
  · have E : r5 g h m s * D ^ 4 = -((g * D) ^ 3 * (h * D)) + 11 * ((g * D) ^ 2 * (h * D) ^ 2) + -((g * D) ^ 2 * (m * D ^ 2)) + -(11 * (g * D * (h * D) ^ 3)) +
        13 * (g * D * (h * D) * (m * D ^ 2)) + g * D * (m * D ^ 2) * (s * D) + (h * D) ^ 4 + -(6 * ((h * D) ^ 2 * (m * D ^ 2))) +
        -(4 * (h * D * (m * D ^ 2) * (s * D))) + 3 * (m * D ^ 2) ^ 2 + m * D ^ 2 * ((-(3 * s ^ 2 / 2) + 1 / 2) * D ^ 2) := by unfold r5; ring
    rw [E]
    refine (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (ng (mul_le' (pow_le' a 3) b))
      (cn 11 (by norm_num) (mul_le' (pow_le' a 2) (pow_le' b 2))).1) (ng (mul_le' (pow_le' a 2) c))) (cn 11 (by norm_num) (mul_le' a (pow_le' b 3))).2)
      (cn 13 (by norm_num) (mul_le' (mul_le' a b) c)).1) (mul_le' (mul_le' a c) e)) (pow_le' b 4)) (cn 6 (by norm_num) (mul_le' (pow_le' b 2) c)).2)
      (cn 4 (by norm_num) (mul_le' (mul_le' b c) e)).2) (cn 3 (by norm_num) (pow_le' c 2)).1) (mul_le' c e')).trans (le_of_eq ?_)
    ring

/-- What a window gives: `K D` bounds the remainder of Taylor's formula over the slope. -/
structure Win' (δ A B C Q K : ℝ) : Prop where
  ex : ∃ P H M, Win δ A B C P Q H M ∧ (1 + Q) * s6 δ ((1 + Q) * A) H M / 720 ≤ K
  q0 : 0 ≤ Q
  q1 : Q < 1
  b2 : B ≤ 1 / 20
  b3 : B ^ 2 + A * B + C ≤ 1 / 200
  b4 : A ^ 2 * B + 4 * (A * B ^ 2) + A * C + B ^ 3 + 3 * (B * C) + C * δ ≤ 1 / 1500
  b5 : A ^ 3 * B + 11 * (A ^ 2 * B ^ 2) + A ^ 2 * C + 11 * (A * B ^ 3) + 13 * (A * B * C) + A * C * δ + B ^ 4 + 6 * (B ^ 2 * C) + 4 * (B * C * δ) + 3 * C ^ 2 +
        2 * (C * δ ^ 2) ≤ 1 / 8000

/-- For the starts near 1/a and for small steps, and for the far tails. -/
theorem win1 : Win' (9 / 256) (9 / 256) (9 / 224) (81 / 64000) (1 / 20) (1 / 2 ^ 24) := by
  refine ⟨⟨23 / 20, 434 / 10000, 27 / 20000, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · unfold s6; norm_num
  all_goals norm_num

theorem win2 : Win' (3 / 64) (1 / 8) (1 / 80) (1 / 1150) (1 / 40) (1 / 2 ^ 23) := by
  refine ⟨⟨29 / 20, 166 / 10000, 19 / 20000, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · unfold s6; norm_num
  all_goals norm_num

/-- **The step.** From `e` with residual at most `φ`, `d` within `τ` of a Newton step: the root of `f = v` is within `ε` of `d`. -/
theorem step {f g n m s : ℝ → ℝ} {δ A B C Q K : ℝ} (W : Win' δ A B C Q K) (F : Flow f g n m s D) (D0 : 0 < D) (hd : D ≤ δ) (hA : g 0 * D ≤ A)
    (hB : |n 0 - g 0| * D ≤ B) (hC : m 0 * D ^ 2 ≤ C) {v u d e q w φ τ ε : ℝ} (hu : u = (v - f 0) / g 0)
    (hc3 : c3 = r3 (g 0) (n 0 - g 0) (m 0)) (hc4 : c4 = r4 (g 0) (n 0 - g 0) (m 0) (s 0)) (hc5 : c5 = r5 (g 0) (n 0 - g 0) (m 0) (s 0))
    (he : |e| ≤ D) (hφ : |tay (n 0 - g 0) c3 c4 c5 e - u| ≤ φ) (hw : w = (n 0 - g 0) * e + c3 * e ^ 2 / 2) (hq : q = 1 - w + w ^ 2)
    (hτ : |d - (e - (tay (n 0 - g 0) c3 c4 c5 e - u) * q)| ≤ τ) (hm : |d - e| ≤ 1 / 2 ^ 11 * D)
    (hε : (1 / 3400 * φ + 11 / 10 * τ + K * D) / (1 - Q) ≤ ε) (hin : |d| + ε ≤ D) : ∃ t, |t| ≤ D ∧ |t - d| ≤ ε ∧ f t = v := by
  obtain ⟨P, H, M, W1, hK⟩ := W.ex
  have z : |(0 : ℝ)| ≤ D := by simpa using D0.le
  have g0 := F.g0 0 z
  have m0 := F.m0 0 z
  have Q1 : 0 < 1 - Q := by linarith only [W.q1]
  have φ0 := (abs_nonneg _).trans hφ
  have τ0 := (abs_nonneg _).trans hτ
  have co := coef_of (h := n 0 - g 0) (δ := δ) D0 hd g0 m0 (F.s1 0 z) hA hB hC
  rw [← hc3, ← hc4, ← hc5] at co
  have K0 : 0 ≤ K := by
    refine le_trans ?_ hK
    have a := win6 W1 F D0 hd hA hB hC z
    have b := (abs_nonneg _).trans a
    have c : 0 ≤ (1 + Q) * s6 δ ((1 + Q) * A) H M / D ^ 5 := by
      by_contra hc; have := mul_neg_of_pos_of_neg g0 (not_le.1 hc); linarith
    have := mul_nonneg c (pow_pos D0 5).le
    rw [div_mul_cancel₀ _ (pow_pos D0 5).ne'] at this
    exact div_nonneg this (by norm_num)
  have ε0 : 0 ≤ ε := by
    refine le_trans (div_nonneg ?_ Q1.le) hε
    have := mul_nonneg K0 D0.le
    linarith only [this, φ0, τ0]
  have dD : |d| ≤ D := by linarith only [hin, ε0]
  have N := newton co dD he hφ hw hq hτ hm W.b2 W.b3 W.b4 W.b5
  have T := taylor F (fun t ht => win6 W1 F D0 hd hA hB hC ht) dD
  refine root F (G := (1 - Q) * g 0) (fun t ht => ?_) ε0 hin ?_
  · have := (abs_le.1 (win W1 F D0 hd hA hB hC ht).1).1
    linarith only [this]
  have T2 : g 0 * ((1 + Q) * s6 δ ((1 + Q) * A) H M / D ^ 5) / 720 * |d| ^ 6 ≤ g 0 * (K * D) := by
    have p : |d| ^ 6 ≤ D ^ 6 := pow_le_pow_left₀ (abs_nonneg _) dD 6
    have a := (abs_nonneg _).trans (win6 W1 F D0 hd hA hB hC z)
    calc g 0 * ((1 + Q) * s6 δ ((1 + Q) * A) H M / D ^ 5) / 720 * |d| ^ 6 ≤ g 0 * ((1 + Q) * s6 δ ((1 + Q) * A) H M / D ^ 5) / 720 * D ^ 6 :=
          mul_le_mul_of_nonneg_left p (div_nonneg a (by norm_num))
      _ = g 0 * ((1 + Q) * s6 δ ((1 + Q) * A) H M / 720 * D) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK D0.le) g0.le
  have hv : v = f 0 + g 0 * u := by rw [hu]; field_simp; ring
  have hε' : 1 / 3400 * φ + 11 / 10 * τ + K * D ≤ (1 - Q) * ε := by rw [div_le_iff₀ Q1] at hε; linarith only [hε]
  have T' : |f d - f 0 - g 0 * tay (n 0 - g 0) c3 c4 c5 d| ≤ g 0 * (K * D) := by
    rw [hc3, hc4, hc5]; unfold tay; exact T.trans T2
  have E : f d - v = (f d - f 0 - g 0 * tay (n 0 - g 0) c3 c4 c5 d) + g 0 * (tay (n 0 - g 0) c3 c4 c5 d - u) := by rw [hv]; ring
  rw [E]
  refine (add_le' T' (mul_le' (abs_of_pos g0).le N)).trans ?_
  have := mul_le_mul_of_nonneg_left hε' g0.le
  linarith only [this]

end Mathri.Special.BetaincInv
