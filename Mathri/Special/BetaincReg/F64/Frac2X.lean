/-
The sizes of the numbers of fraction 2 (`f2x_ok`), in reals: `σ` is `1/max(L, √(ab/(a+b)))` nearly.
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2R
public import Mathri.Special.BetaincReg.Unif
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {a b x w l g σ : ℝ} {m : ℕ}

/-- `G² = ab/(a+b)`. -/
theorem uc_sz (a0 : 0 < a) (b0 : 0 < b) : √(1 / uc a b) ^ 2 * (a + b) = a * b ∧ 0 < √(1 / uc a b) := by
  have C := c_pos a0 b0
  refine ⟨?_, Real.sqrt_pos.2 (by positivity)⟩
  rw [Real.sq_sqrt (by positivity)]; unfold uc; field_simp; ring

/-- `L ≥ 2.5·G` or `G < 6` where the uniform form is not taken. -/
theorem f2x_L (H : F2In a b x w) : √(1 / uc a b) ≤ 6 ∨ √(1 / uc a b) ≤ 2 * f2L a b x := by
  have a0 : 0 < a := by linarith [H.a8]
  have b0 : 0 < b := by linarith [H.b8]
  obtain ⟨G2, G0⟩ := uc_sz a0 b0
  have C := c_pos a0 b0
  obtain ⟨G, hG⟩ : ∃ G, G = √(1 / uc a b) := ⟨_, rfl⟩
  have Gu : G ^ 2 * uc a b = 1 := by rw [hG, Real.sq_sqrt (by positivity)]; field_simp
  rw [← hG] at G2 G0 ⊢
  have x0 := H.x0
  have y0 : 0 < 1 - x := by linarith [H.x1]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b * x + a * (1 - x) := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  have hL : f2L a b x = -w * Y := by have := H.hw; rw [← hY] at this; unfold f2L; linarith
  have L0 := H.L0
  -- `Y ≥ G²`
  have YG : G ^ 2 ≤ Y := by
    have : G ^ 2 * (a + b) ≤ Y * (a + b) := by
      rw [G2, hY]; have := mul_nonneg (sq_nonneg (a - b)) (mul_pos x0 y0).le
      unfold f2L at L0
      nlinarith [mul_pos a0 y0, mul_pos b0 x0, mul_pos (mul_pos a0 b0) x0, mul_pos (mul_pos a0 b0) y0, mul_pos (mul_pos b0 b0) x0, mul_pos (mul_pos a0 a0) y0]
    exact le_of_mul_le_mul_right this (by linarith)
  have small : ∀ {p q : ℝ}, 8 ≤ p → p < 32 → 8 ≤ q → G ^ 2 * (p + q) = p * q → G ≤ 6 := fun {p q} h1 h2 h3 e => by
    by_contra! h
    have : 36 * (p + q) < G ^ 2 * (p + q) := mul_lt_mul_of_pos_right (by nlinarith) (by linarith)
    nlinarith
  have w0 := H.w0
  rcases H.h with h | h | h | h
  · exact Or.inl (small H.a8 h H.b8 G2)
  · exact Or.inl (small H.b8 h H.a8 (by linarith))
  · by_cases G6 : G ≤ 6
    · exact Or.inl G6
    · right
      rw [hL]
      have h1 := mul_le_mul (show 37 / 250 ≤ -w by linarith) YG (sq_nonneg G) (by linarith)
      nlinarith
  · right
    rw [hL]
    have h1 : 69 / 5 ≤ 2 * (w * G) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h (sq_nonneg G)
      change 69 / 5 * uc a b * G ^ 2 ≤ _ at this
      nlinarith
    have h2 : 1 ≤ 2 * (-w * G) := by
      by_contra! h
      have : 0 ≤ -w * G := mul_nonneg (by linarith) G0.le
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 G0.le
    have h4 := mul_le_mul_of_nonneg_left YG (by linarith : 0 ≤ -w)
    nlinarith

structure F2X (a b x σ : ℝ) (m : ℕ) : Prop where
  s0 : 1 / 2 ^ 530 ≤ σ
  s1 : σ ≤ 1
  sL : 1 ≤ 8 * (σ * (1 + f2L a b x))
  sU : σ * f2L a b x ≤ 2
  sb : b * x * σ ^ 2 ≤ 2
  A1 : 1 / 2 ^ 600 ≤ b * x * σ ^ 2
  A2 : a ≤ 2 ^ 229 * ((a + b) * x)
  A3 : a ≤ 2 ^ 850 * (b * x * 2 ^ m * σ)
  A4 : 1 / 2 ^ 232 ≤ b * x
  A5 : 1 / 2 ≤ a * σ
  S1 : √(1 / uc a b) ≤ 2 ^ 520
  S2 : √(1 / uc a b) * σ ≤ 2
  xm : 1 / 2 ^ 875 ≤ x * 2 ^ m

/-- `L` and `G` against `a`, `b`. -/
private theorem core1 {L G : ℝ} (a8 : 8 ≤ a) (b8 : 8 ≤ b) (G2 : G ^ 2 * (a + b) = a * b) (G0 : 0 < G) (L0 : 0 ≤ L) (T : L ^ 2 ≤ 2602 * min a (b + L) + 2) :
    G ^ 2 ≤ a ∧ G ^ 2 ≤ b ∧ 2 ≤ G ∧ L ≤ 2 ^ 13 * G := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have Ga : G ^ 2 ≤ a := by
    refine le_of_mul_le_mul_right (a := a + b) ?_ (by linarith)
    rw [G2]; nlinarith only [a0, b0]
  have Gb : G ^ 2 ≤ b := by
    refine le_of_mul_le_mul_right (a := a + b) ?_ (by linarith)
    rw [G2]; nlinarith only [a0, b0]
  have Gm : min a b ≤ 2 * G ^ 2 := by
    refine le_of_mul_le_mul_right (a := a + b) ?_ (by linarith)
    rw [show 2 * G ^ 2 * (a + b) = 2 * (G ^ 2 * (a + b)) by ring, G2]
    rcases le_total a b with h | h
    · rw [min_eq_left h]; nlinarith only [h, a0]
    · rw [min_eq_right h]; nlinarith only [h, b0]
  have m8 : 8 ≤ min a b := le_min a8 b8
  have G4 : 2 ≤ G := by
    by_contra! h
    nlinarith only [m8, h, G0, Gm]
  refine ⟨Ga, Gb, G4, abs_le_of_sq_le_sq' (a := L) (b := 2 ^ 13 * G) ?_ (by positivity) |>.2⟩
  have m1 := min_le_left a (b + L)
  have m2 := min_le_right a (b + L)
  rcases le_total a b with h | h
  · rw [min_eq_left h] at Gm; nlinarith only [T, m1, Gm, a8]
  · rw [min_eq_right h] at Gm
    have : L ^ 2 ≤ 2 ^ 24 * b := by
      rcases le_total L 6000 with t | t
      · nlinarith only [t, L0, b8]
      · nlinarith only [t, T, m2, b8]
    nlinarith only [this, Gm]

/-- `σ` against them. -/
private theorem core2 {L G q : ℝ} (L0 : 0 ≤ L) (La : L ≤ a) (a8 : 8 ≤ a) (a1 : a ≤ 2 ^ 1024) (Ga : G ^ 2 ≤ a) (G4 : 2 ≤ G) (LG : L ≤ 2 ^ 13 * G) (gl : G ≤ 6 ∨ G ≤ 2 * L)
    (hl : |l - L| ≤ 1 / 2 ^ 40 * L + 1 / 2 ^ 40) (hg : |g - G| ≤ 1 / 2 ^ 40 * G) (hσ : |σ * max l g - 1| ≤ 1 / 2 ^ 40) (q0 : 0 < q) (bx : q ≤ G ^ 2)
    (bx2 : G ^ 2 ≤ 2 ^ 228 * q) (bx3 : 2 ^ 20 < a → G ^ 2 ≤ 2 * q) (hm : m = 0 ∧ a ≤ 2 ^ 600 ∨ m = 200) :
    1 / 2 ^ 530 ≤ σ ∧ σ ≤ 1 ∧ 1 ≤ 8 * (σ * (1 + L)) ∧ σ * L ≤ 2 ∧ q * σ ^ 2 ≤ 2 ∧ 1 / 2 ^ 600 ≤ q * σ ^ 2 ∧ a ≤ 2 ^ 850 * (q * 2 ^ m * σ) ∧ 1 / 2 ^ 232 ≤ q ∧
      1 / 2 ≤ a * σ ∧ G ≤ 2 ^ 520 ∧ G * σ ≤ 2 := by
  have G0 : 0 < G := by linarith only [G4]
  obtain ⟨M, hM⟩ : ∃ M, M = max l g := ⟨_, rfl⟩
  rw [← hM] at hσ
  have hl' := abs_le.1 hl
  have hg' := abs_le.1 hg
  have hσ' := abs_le.1 hσ
  have M1 : 99 / 100 * G ≤ M := by rw [hM]; refine le_trans ?_ (le_max_right _ _); norm_num at hg' ⊢; linarith only [hg'.1, G0]
  have M2 : 99 / 100 * L - 1 / 100 ≤ M := by rw [hM]; refine le_trans ?_ (le_max_left _ _); norm_num at hl' ⊢; linarith only [hl'.1, L0]
  have M3 : M ≤ 101 / 100 * max L G + 1 / 100 := by
    have h1 := le_max_left L G
    have h2 := le_max_right L G
    rw [hM]; refine max_le ?_ ?_ <;> norm_num at hl' hg' ⊢ <;> linarith only [hl'.2, hg'.2, h1, h2, L0, G0]
  have M0 : 0 < M := by linarith only [M1, G0]
  have σp : 0 < σ := by
    have : 0 < σ * M := by norm_num at hσ'; linarith only [hσ'.1]
    exact (mul_pos_iff_of_pos_right M0).1 this
  have c1 : 99 / 100 ≤ σ * M := by norm_num at hσ' ⊢; linarith only [hσ'.1]
  have c2 : σ * M ≤ 101 / 100 := by norm_num at hσ' ⊢; linarith only [hσ'.2]
  clear hl hg hσ hl' hg' hσ' hM
  have M4 : M ≤ 2 ^ 14 * G := by
    refine M3.trans ?_
    have : max L G ≤ 2 ^ 13 * G := max_le LG (by linarith only [G0])
    linarith only [this, G4]
  have GG : G ≤ 2 ^ 512 := abs_le_of_sq_le_sq' (a := G) (b := 2 ^ 512) (Ga.trans (a1.trans (by norm_num))) (by positivity) |>.2
  have k4 := mul_le_mul_of_nonneg_left G4 σp.le
  have σG : 1 / 2 ^ 15 ≤ σ * G := by
    have := mul_le_mul_of_nonneg_left M4 σp.le
    norm_num at this ⊢; linarith only [this, c1]
  have σG2 : σ * G ≤ 104 / 100 := by
    have := mul_le_mul_of_nonneg_left M1 σp.le
    linarith only [this, c2]
  have σL : σ * L ≤ 2 := by
    have := mul_le_mul_of_nonneg_left M2 σp.le
    linarith only [this, k4, σG2, c2]
  have q1 : 1 / 2 ^ 30 ≤ (σ * G) ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) σG 2)
  have G22 : 4 ≤ G ^ 2 := by nlinarith only [G4]
  have p228 : (0 : ℝ) < 2 ^ 228 := by positivity
  refine ⟨?_, by linarith only [k4, σG2], ?_, σL, ?_, ?_, ?_, ?_, ?_, GG.trans (by norm_num), by linarith only [σG2]⟩
  · by_contra! h
    have := mul_lt_mul'' h (lt_of_le_of_lt GG (by norm_num : (2 : ℝ) ^ 512 < 2 ^ 513)) σp.le G0.le
    have := σG.trans_lt this
    norm_num at this
  · have k5 := mul_nonneg σp.le L0
    rcases le_total L G with h | h
    · rw [max_eq_right h] at M3
      have k := mul_le_mul_of_nonneg_left M3 σp.le
      rcases gl with g6 | g6 <;> have := mul_le_mul_of_nonneg_left g6 σp.le <;> linarith only [k, this, c1, k5, σp]
    · rw [max_eq_left h] at M3
      have k := mul_le_mul_of_nonneg_left M3 σp.le
      linarith only [k, k5, c1, σp]
  · have h1 := mul_le_mul_of_nonneg_right bx (sq_nonneg σ)
    have h3 := mul_nonneg σp.le G0.le
    nlinarith only [h1, h3, σG2]
  · have h1 := mul_le_mul_of_nonneg_right bx2 (sq_nonneg σ)
    rw [show G ^ 2 * σ ^ 2 = (σ * G) ^ 2 by ring, show (2 : ℝ) ^ 228 * q * σ ^ 2 = 2 ^ 228 * (q * σ ^ 2) by ring] at h1
    have h2 := q1.trans h1
    generalize q * σ ^ 2 = z at h2 ⊢
    by_contra! h
    have := h2.trans_lt (mul_lt_mul_of_pos_left h p228)
    norm_num at this
  · have m1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have qσ : 0 < q * σ := mul_pos q0 σp
    rw [show q * 2 ^ m * σ = 2 ^ m * (q * σ) by ring]
    rcases le_or_gt a (2 ^ 20) with h | h
    · -- `σ ≥ 2^-15/G`, `G ≤ 2^10`
      have g10 : G ≤ 2 ^ 10 := abs_le_of_sq_le_sq' (a := G) (b := 2 ^ 10) (Ga.trans (h.trans (by norm_num))) (by positivity) |>.2
      have h1 := mul_le_mul_of_nonneg_right bx2 σp.le
      have h2 : 1 / 2 ^ 14 ≤ G ^ 2 * σ := by
        have := mul_le_mul_of_nonneg_left σG G0.le
        norm_num at this ⊢; nlinarith only [this, G4]
      rw [show (2 : ℝ) ^ 228 * q * σ = 2 ^ 228 * (q * σ) by ring] at h1
      have h3 := mul_le_mul_of_nonneg_right m1 qσ.le
      have h4 := h2.trans h1
      generalize q * σ = z at *
      have h5 : (2 : ℝ) ^ 20 ≤ 2 ^ 850 * z := by
        by_contra! h
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 ^ 622)
        rw [show (2 : ℝ) ^ 622 * (2 ^ 228 * z) = 2 ^ 850 * z by ring] at this
        have := this.trans_lt h
        norm_num at this
      rw [one_mul] at h3
      exact h.trans (h5.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    · have h1 := mul_le_mul_of_nonneg_right (bx3 h) σp.le
      have h2 : 1 / 2 ^ 16 ≤ q * σ := by
        have := mul_le_mul_of_nonneg_left σG G0.le
        norm_num at this ⊢; nlinarith only [this, G4, h1]
      generalize q * σ = z at *
      rcases hm with ⟨rfl, hm⟩ | rfl
      · rw [pow_zero, one_mul]
        exact hm.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h2 (by positivity)))
      · rw [← mul_assoc]
        exact a1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h2 (by positivity)))
  · by_contra! h
    have := G22.trans_lt (bx2.trans_lt (mul_lt_mul_of_pos_left h p228))
    norm_num at this
  · have h1 : M ≤ 102 / 100 * a := by
      have : max L G ≤ a := max_le La (by nlinarith only [Ga, G4])
      linarith only [this, M3, a8]
    have := mul_le_mul_of_nonneg_left h1 σp.le
    linarith only [this, c1]

theorem f2x_ok (H : F2In a b x w) (a1 : a ≤ 2 ^ 1024) (hm : m = 0 ∧ a ≤ 2 ^ 600 ∧ b ≤ 2 ^ 600 ∨ m = 200) (xl : 1 / 2 ^ 1074 ≤ x)
    (T : f2L a b x ^ 2 ≤ 2602 * min a (b + f2L a b x) + 2) (u0 : a ≤ 2 ^ 228 * ((a + b) * x)) (u1 : 2 ^ 20 < a → a ≤ 2 * ((a + b) * x))
    (hl : |l - f2L a b x| ≤ 1 / 2 ^ 40 * f2L a b x + 1 / 2 ^ 40) (hg : |g - √(1 / uc a b)| ≤ 1 / 2 ^ 40 * √(1 / uc a b)) (hσ : |σ * max l g - 1| ≤ 1 / 2 ^ 40) :
    F2X a b x σ m := by
  have a8 := H.a8
  have b8 := H.b8
  have a0 : 0 < a := by linarith only [a8]
  have b0 : 0 < b := by linarith only [b8]
  have r0 := add_pos a0 b0
  obtain ⟨G2, G0⟩ := uc_sz a0 b0
  have L0 := H.L0
  have x0 := H.x0
  have rx := mul_pos r0 x0
  have La : f2L a b x ≤ a := by unfold f2L; linarith only [rx]
  have q0 : 0 < b * x := mul_pos b0 x0
  have bx : b * x ≤ √(1 / uc a b) ^ 2 := by
    refine le_of_mul_le_mul_right (a := a + b) ?_ r0
    rw [G2]; unfold f2L at L0; have := mul_nonneg b0.le L0; linarith only [this]
  have bxs : ∀ k : ℝ, a ≤ k * ((a + b) * x) → √(1 / uc a b) ^ 2 ≤ k * (b * x) := fun k h => by
    refine le_of_mul_le_mul_right (a := a + b) ?_ r0
    rw [G2]; have := mul_le_mul_of_nonneg_left h b0.le; linarith only [this]
  obtain ⟨Ga, Gb, G4, LG⟩ := core1 a8 b8 G2 G0 L0 T
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := core2 L0 La a8 a1 Ga G4 LG (f2x_L H) hl hg hσ q0 bx (bxs _ u0) (fun h => bxs _ (u1 h)) (m := m)
    (hm.imp (fun h => ⟨h.1, h.2.1⟩) id)
  refine ⟨h1, h2, h3, h4, h5, h6, u0.trans (mul_le_mul_of_nonneg_right (by norm_num) rx.le), h7, h8, h9, h10, h11, ?_⟩
  rcases hm with ⟨rfl, ha, hb⟩ | rfl
  · rw [pow_zero, mul_one]
    by_contra! h
    have h1 := mul_lt_mul'' (lt_of_le_of_lt (add_le_add ha hb) (by norm_num : (2 : ℝ) ^ 600 + 2 ^ 600 < 2 ^ 602)) h r0.le x0.le
    have := a8.trans_lt (u0.trans_lt (mul_lt_mul_of_pos_left h1 (by positivity)))
    norm_num at this
  · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right xl (by positivity))

end Mathri.Special.BetaincReg.F64
