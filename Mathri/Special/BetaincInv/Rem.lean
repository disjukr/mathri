/-
The remainder of Taylor's formula within the window that the program checks: with `D` the radius of the interval, `g D ≤ A`, `|h| D ≤ B` and `m D^2 ≤ C`
at 0 bound `g`, `h` and `m` on all of `[-D, D]`, and so the sixth derivative.
-/
module

public import Mathri.Special.BetaincInv.Step
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BetaincInv

/-- `r6` with all its terms positive. -/
noncomputable def a6 (g h m : ℝ) : ℝ :=
  g ^ 4 * h + 26 * g ^ 3 * h ^ 2 + g ^ 3 * m + 66 * g ^ 2 * h ^ 3 + 38 * g ^ 2 * h * m + g ^ 2 * m + 26 * g * h ^ 4 + 71 * g * h ^ 2 * m +
    19 * g * h * m + 13 * g * m ^ 2 + 2 * g * m + h ^ 5 + 10 * h ^ 3 * m + 10 * h ^ 2 * m + 15 * h * m ^ 2 + 10 * h * m + 10 * m ^ 2 + 5 * m

/-- One term: `|c s| ≤ C` times a product of bounded factors. -/
theorem term_le {x c X C : ℝ} (h1 : |x| ≤ X) (h2 : |c| ≤ C) : |x * c| ≤ C * X := by
  rw [abs_mul, mul_comm C]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem mul_le' {x y X Y : ℝ} (h1 : |x| ≤ X) (h2 : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem pow_le' {x X : ℝ} (h1 : |x| ≤ X) (k : ℕ) : |x ^ k| ≤ X ^ k := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 k

theorem add_le' {x y X Y : ℝ} (h1 : |x| ≤ X) (h2 : |y| ≤ Y) : |x + y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem r6_le {g h m s G H M : ℝ} (hg : |g| ≤ G) (hh : |h| ≤ H) (hm : |m| ≤ M) (hs : |s| ≤ 1) : |r6 g h m s| ≤ a6 G H M := by
  have k : ∀ c : ℝ, |c| ≤ |c| := fun c => le_refl _
  have s2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
  have s0 := sq_nonneg s
  have hs' := abs_le.1 hs
  have c1 : |3 * s ^ 2 / 2 - 1 / 2| ≤ 2 := abs_le.2 ⟨by linarith only [s0], by linarith only [s2]⟩
  have c2 : |-(15 * s ^ 2 / 2) + 5 / 2| ≤ 10 := abs_le.2 ⟨by linarith only [s2], by linarith only [s0]⟩
  have c3 : |-(3 * s ^ 3) + 2 * s| ≤ 5 := by
    have e : -(3 * s ^ 3) + 2 * s = s * (2 - 3 * s ^ 2) := by ring
    have : |2 - 3 * s ^ 2| ≤ 5 := abs_le.2 ⟨by linarith only [s2], by linarith only [s0]⟩
    rw [e]; simpa using mul_le' hs this
  have n : ∀ c : ℝ, 0 ≤ c → |c| ≤ c ∧ |-c| ≤ c ∧ |c * s| ≤ c ∧ |-c * s| ≤ c := fun c h0 => by
    have a : |c * s| ≤ c := by rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 hs
    refine ⟨(abs_of_nonneg h0).le, by rw [abs_neg, abs_of_nonneg h0], a, ?_⟩
    rw [neg_mul, abs_neg]; exact a
  have g2 := pow_le' hg 2; have g3 := pow_le' hg 3; have g4 := pow_le' hg 4
  have h2 := pow_le' hh 2; have h3 := pow_le' hh 3; have h4 := pow_le' hh 4; have h5 := pow_le' hh 5
  have m2 := pow_le' hm 2
  have e : r6 g h m s = g ^ 4 * h * 1 + g ^ 3 * h ^ 2 * (-26) + g ^ 3 * m * 1 + g ^ 2 * h ^ 3 * 66 + g ^ 2 * h * m * (-38) + g ^ 2 * m * (-1 * s) + g * h ^ 4 * (-26) +
      g * h ^ 2 * m * 71 + g * h * m * (19 * s) + g * m ^ 2 * (-13) + g * m * (3 * s ^ 2 / 2 - 1 / 2) + h ^ 5 * 1 + h ^ 3 * m * (-10) + h ^ 2 * m * (-10 * s) +
      h * m ^ 2 * 15 + h * m * (-(15 * s ^ 2 / 2) + 5 / 2) + m ^ 2 * (10 * s) + m * (-(3 * s ^ 3) + 2 * s) := by unfold r6; ring
  rw [e]
  refine (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le' (add_le'
    (term_le (mul_le' g4 hh) (n 1 (by norm_num)).1) (term_le (mul_le' g3 h2) (n 26 (by norm_num)).2.1)) (term_le (mul_le' g3 hm) (n 1 (by norm_num)).1))
    (term_le (mul_le' g2 h3) (n 66 (by norm_num)).1)) (term_le (mul_le' (mul_le' g2 hh) hm) (n 38 (by norm_num)).2.1))
    (term_le (mul_le' g2 hm) (n 1 (by norm_num)).2.2.2)) (term_le (mul_le' hg h4) (n 26 (by norm_num)).2.1))
    (term_le (mul_le' (mul_le' hg h2) hm) (n 71 (by norm_num)).1)) (term_le (mul_le' (mul_le' hg hh) hm) (n 19 (by norm_num)).2.2.1))
    (term_le (mul_le' hg m2) (n 13 (by norm_num)).2.1)) (term_le (mul_le' hg hm) c1)) (term_le h5 (n 1 (by norm_num)).1))
    (term_le (mul_le' h3 hm) (n 10 (by norm_num)).2.1)) (term_le (mul_le' h2 hm) (n 10 (by norm_num)).2.2.2))
    (term_le (mul_le' hh m2) (n 15 (by norm_num)).1)) (term_le (mul_le' hh hm) c2)) (term_le m2 (n 10 (by norm_num)).2.2.1)) (term_le hm c3)).trans (le_of_eq ?_)
  unfold a6; ring

/-- `a6` in the scale of the interval. -/
noncomputable def s6 (D A B C : ℝ) : ℝ :=
  A ^ 4 * B + 26 * A ^ 3 * B ^ 2 + A ^ 3 * C + 66 * A ^ 2 * B ^ 3 + 38 * A ^ 2 * B * C + A ^ 2 * C * D + 26 * A * B ^ 4 + 71 * A * B ^ 2 * C +
    19 * A * B * C * D + 13 * A * C ^ 2 + 2 * A * C * D ^ 2 + B ^ 5 + 10 * B ^ 3 * C + 10 * B ^ 2 * C * D + 15 * B * C ^ 2 + 10 * B * C * D ^ 2 + 10 * C ^ 2 * D +
    5 * C * D ^ 3

theorem a6_scale (g h m D : ℝ) : a6 g h m * D ^ 5 = s6 D (g * D) (h * D) (m * D ^ 2) := by unfold a6 s6; ring

theorem s6_mono {D A B C D' A' B' C' : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (d : D ≤ D') (a : A ≤ A') (b : B ≤ B') (c : C ≤ C') :
    s6 D A B C ≤ s6 D' A' B' C' := by
  have := hD.trans d; have := hA.trans a; have := hB.trans b; have := hC.trans c
  unfold s6; gcongr

variable {f g n m s : ℝ → ℝ} {D : ℝ}

/-- A window: bounds at 0 (`δ` of `D`, `A`, `B`, `C`), a coarse one of `g` (`P`), and those on the interval: `Q` of `g/g(0)`, `H` of `|h| D`, `M` of `m D^2`. -/
structure Win (δ A B C P Q H M : ℝ) : Prop where
  d1 : δ < 1
  n1 : B + A + C / (1 - δ) < 1
  hP : 1 / (1 - (A + (B + A + C / (1 - δ)) * ((1 + A) / (1 - (B + A + C / (1 - δ))))) ) ≤ P
  p1 : A + (B + A + C / (1 - δ)) * ((1 + A) / (1 - (B + A + C / (1 - δ)))) < 1
  a1 : P * A < 1
  hH : (B + C / (1 - δ)) / (1 - P * A) ≤ H
  hQ : P * H ≤ Q
  hM : C / (1 - δ) ≤ M

/-- **The interval.** `g` moves by at most the part `Q` of `g(0)`. -/
theorem win {δ A B C P Q H M : ℝ} (W : Win δ A B C P Q H M) (F : Flow f g n m s D) (D0 : 0 < D) (hd : D ≤ δ) (hA : g 0 * D ≤ A) (hB : |n 0 - g 0| * D ≤ B)
    (hC : m 0 * D ^ 2 ≤ C) {t : ℝ} (ht : |t| ≤ D) : |g t - g 0| ≤ Q * g 0 ∧ |n t - g t| * D ≤ H ∧ m t * D ^ 2 ≤ M := by
  have z : |(0 : ℝ)| ≤ D := by simpa using D0.le
  have g0 := F.g0 0 z
  have m0 := F.m0 0 z
  have hd1 : D < 1 := lt_of_le_of_lt hd W.d1
  have e1 : 0 < 1 - δ := by linarith only [W.d1]
  have e2 : 0 < 1 - D := by linarith only [hd1]
  have C0 : 0 ≤ C := (mul_nonneg m0 (sq_nonneg D)).trans hC
  have A0 : 0 ≤ A := (mul_pos g0 D0).le.trans hA
  have B0 : 0 ≤ B := (mul_nonneg (abs_nonneg _) D0.le).trans hB
  -- m
  have hm : ∀ x, |x| ≤ D → m x * D ^ 2 ≤ C / (1 - δ) := fun x hx => by
    calc m x * D ^ 2 ≤ m 0 / (1 - D) * D ^ 2 := mul_le_mul_of_nonneg_right (m_le F hd1 hx) (sq_nonneg D)
      _ = m 0 * D ^ 2 / (1 - D) := by ring
      _ ≤ C / (1 - δ) := div_le_div₀ C0 hC e1 (by linarith only [hd])
  have hm0 : m 0 / (1 - D) * D * D ≤ C / (1 - δ) := by
    calc m 0 / (1 - D) * D * D = m 0 * D ^ 2 / (1 - D) := by ring
      _ ≤ C / (1 - δ) := div_le_div₀ C0 hC e1 (by linarith only [hd])
  -- n
  set N := |n 0| + m 0 / (1 - D) * D with hN
  have N0 : 0 ≤ N := add_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg m0 e2.le) D0.le)
  set R := B + A + C / (1 - δ) with hR
  have hND : N * D ≤ R := by
    have : |n 0| ≤ |n 0 - g 0| + g 0 := by
      have := abs_add_le (n 0 - g 0) (g 0); rwa [sub_add_cancel, abs_of_pos g0] at this
    have := mul_le_mul_of_nonneg_right this D0.le
    rw [hN, hR, add_mul]; linarith only [this, hA, hB, hm0]
  have R0 : 0 ≤ R := (mul_nonneg N0 D0.le).trans hND
  have R1 := W.n1
  -- a coarse bound of g
  have gP : ∀ x, |x| ≤ D → g x ≤ P * g 0 := fun x hx => by
    have h := inv_near F (N := N) (fun y hy => n_le F hd1 hy) (lt_of_le_of_lt hND R1) hx
    have gx := F.g0 x hx
    set E := A + R * ((1 + A) / (1 - R)) with hE
    have k : (1 + N * (((g 0)⁻¹ + D) / (1 - N * D))) * D ≤ E * (g 0)⁻¹ := by
      have k1 : (1 + N * (((g 0)⁻¹ + D) / (1 - N * D))) * D = (g 0 * D + N * D * ((1 + g 0 * D) / (1 - N * D))) * (g 0)⁻¹ := by
        have := g0.ne'; field_simp
      rw [k1]
      have : (1 + g 0 * D) / (1 - N * D) ≤ (1 + A) / (1 - R) := div_le_div₀ (by linarith only [A0]) (by linarith only [hA]) (by linarith only [R1]) (by linarith only [hND])
      have q0 : 0 ≤ (1 + g 0 * D) / (1 - N * D) := div_nonneg (by nlinarith only [g0, D0]) (by linarith only [hND, R1])
      exact mul_le_mul_of_nonneg_right (add_le_add hA (mul_le_mul hND this q0 R0)) (inv_pos.2 g0).le
    have l := (abs_le.1 (h.trans k)).1
    have E1 : 0 < 1 - E := by linarith only [W.p1]
    have l2 : (1 - E) * (g 0)⁻¹ ≤ (g x)⁻¹ := by linarith only [l]
    have l3 : g x ≤ 1 / (1 - E) * g 0 := by
      have := inv_anti₀ (mul_pos E1 (inv_pos.2 g0)) l2
      rw [inv_inv, mul_inv, inv_inv] at this
      simpa [one_div] using this
    exact l3.trans (mul_le_mul_of_nonneg_right W.hP g0.le)
  have PA : P * g 0 * D ≤ P * A := by
    have P0 : 0 < P := by
      have := gP 0 z; by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) g0.le
      linarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA P0.le
  -- h
  have hh : ∀ x, |x| ≤ D → |n x - g x| * D ≤ H := fun x hx => by
    have h := mul_le_mul_of_nonneg_right (h_le F hd1 gP (lt_of_le_of_lt PA W.a1) hx) D0.le
    refine h.trans (le_trans ?_ W.hH)
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (add_nonneg B0 (div_nonneg C0 e1.le)) ?_ (by linarith only [W.a1]) (by linarith only [PA])
    rw [add_mul]; exact add_le_add hB hm0
  refine ⟨?_, hh t ht, (hm t ht).trans W.hM⟩
  have mv := move F.hg (C := P * g 0 * (H / D)) (fun x hx => by
    rw [abs_mul, abs_of_pos (F.g0 x hx)]
    exact mul_le_mul (gP x hx) ((le_div_iff₀ D0).2 (hh x hx)) (abs_nonneg _) ((F.g0 x hx).le.trans (gP x hx))) ht
  refine mv.trans ?_
  have : P * g 0 * (H / D) * D = P * H * g 0 := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right W.hQ g0.le

/-- The sixth derivative there. -/
theorem win6 {δ A B C P Q H M : ℝ} (W : Win δ A B C P Q H M) (F : Flow f g n m s D) (D0 : 0 < D) (hd : D ≤ δ) (hA : g 0 * D ≤ A) (hB : |n 0 - g 0| * D ≤ B)
    (hC : m 0 * D ^ 2 ≤ C) {t : ℝ} (ht : |t| ≤ D) :
    |g t * r6 (g t) (n t - g t) (m t) (s t)| ≤ g 0 * ((1 + Q) * s6 δ ((1 + Q) * A) H M / D ^ 5) := by
  obtain ⟨a, b, c⟩ := win W F D0 hd hA hB hC ht
  have g0 := F.g0 0 (by simpa using D0.le)
  have gt := F.g0 t ht
  have a' : g t ≤ (1 + Q) * g 0 := by linarith only [(abs_le.1 a).2]
  have Q0 : 0 ≤ 1 + Q := by
    by_contra hc; have := mul_neg_of_neg_of_pos (not_le.1 hc) g0; linarith
  have h6 := r6_le (abs_of_pos gt).le (le_refl |n t - g t|) (abs_of_nonneg (F.m0 t ht)).le (F.s1 t ht)
  have h7 : a6 (g t) |n t - g t| (m t) ≤ s6 δ ((1 + Q) * A) H M / D ^ 5 := by
    rw [le_div_iff₀ (by positivity), a6_scale]
    refine s6_mono D0.le (mul_pos gt D0).le (mul_nonneg (abs_nonneg _) D0.le) (mul_nonneg (F.m0 t ht) (sq_nonneg D)) hd ?_ b c
    calc g t * D ≤ (1 + Q) * g 0 * D := mul_le_mul_of_nonneg_right a' D0.le
      _ = (1 + Q) * (g 0 * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA Q0
  rw [abs_mul, abs_of_pos gt]
  calc g t * |r6 (g t) (n t - g t) (m t) (s t)| ≤ (1 + Q) * g 0 * (s6 δ ((1 + Q) * A) H M / D ^ 5) :=
        mul_le_mul a' (h6.trans h7) (abs_nonneg _) (mul_nonneg Q0 g0.le)
    _ = _ := by ring

end Mathri.Special.BetaincInv
