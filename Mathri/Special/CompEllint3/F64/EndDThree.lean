/-
`cjD` in doubles (`Mathri.Special.CompEllint3.F64.EndD`): the sum of its three terms, within `6.1ρ·2^-53 + 2^-64`.
-/
module

public import Mathri.Special.CompEllint3.F64.EndD
import Mathri.Special.CompEllint3.F64.EndDReal
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {P A ε ρ γ x y : ℝ} {a₁ b₁ P₁ E : Binary64}

/-- `|h|`, `|2/(1 + γ)|` and `|ε'|`. -/
theorem endD_sizes (r : Rat x y γ) (he : |ε| ≤ ρ) : |(((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))| ≤ 106 / 100 ∧
    0 < 2 / (1 + γ) ∧ 2 / (1 + γ) ≤ 1017 / 1000 ∧ |ε * (1 / 4) * (1 - γ)| ≤ 83 / 10000 * ρ := by
  have r0 := (abs_nonneg _).trans he
  have G0 : 0 < 1 + γ := by linarith only [r.g0]
  have q0 := sq_nonneg ((x - y) / 2)
  have q1 : ((x - y) / 2) ^ 2 ≤ 225 / 10 ^ 10 := by
    have := pow_le_pow_left₀ (by linarith only [r.d0] : 0 ≤ (x - y) / 2) (by linarith only [r.d1] : (x - y) / 2 ≤ 3 / 20000) 2
    norm_num at this ⊢; linarith only [this]
  have z0 : 983 / 1000 ≤ (x + y) / 2 := by linarith only [r.x0, r.y0]
  have z1 : (x + y) / 2 ≤ 1017 / 1000 := by linarith only [r.x1, r.y1]
  have j0 : 0 < 2 / (1 + γ) := by positivity
  have j1 : 2 / (1 + γ) ≤ 1017 / 1000 := by rw [div_le_iff₀ G0]; linarith only [r.g0]
  have h0 : |(((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))| ≤ 106 / 100 := by
    have a := pow_le_pow_left₀ (by linarith only [z0] : 0 ≤ (x + y) / 2) z1 2
    have a' := pow_le_pow_left₀ (by norm_num) z0 2
    norm_num at a a'
    rw [abs_mul, abs_of_pos j0]
    exact (mul_le_mul (abs_le.2 ⟨by linarith only [a', q1], by linarith only [a, q0]⟩ : _ ≤ (1035 / 1000 : ℝ)) j1 j0.le (by norm_num)).trans (by norm_num)
  have ε1 : |ε * (1 / 4) * (1 - γ)| ≤ 83 / 10000 * ρ := by
    have := mul_le_mul he (abs_le.2 ⟨by linarith only [r.g1], by linarith only [r.g0]⟩ : |1 - γ| ≤ 33 / 1000) (abs_nonneg _) r0
    rw [show ε * (1 / 4) * (1 - γ) = ε * (1 - γ) / 4 by ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [this, r0]
  exact ⟨h0, j0, j1, ε1⟩

/-- The last numerator. -/
theorem endD_num (b : Bool) (S : Scl P A) (r : Rat x y γ) {F J H : Binary64} {h : ℝ} (r1 : ρ ≤ 7 / 100) (he : |ε| ≤ ρ)
    (hF : Nd F (P * A) (ε * (1 / 4) * (1 - γ)) (34 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 68)) (hJ : Nd J (1 / P) (2 / (1 + γ)) (1 / 2 ^ 49))
    (hH : Nd H P h (1 / 2 ^ 47)) (h0 : |h| ≤ 106 / 100) (f0 : |-h * (2 / (1 + γ)) + 1| ≤ 31 / 100000) :
    Nd (F * d64 0x3fd0000000000000 * pFm b (-H) J (d64 0x3ff0000000000000)) (P * A)
        (ε * (1 / 4) * (1 - γ) * (1 / 4) * (-h * (2 / (1 + γ)) + 1)) (55 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 80) ∧
      |ε * (1 / 4) * (1 - γ) * (1 / 4) * (-h * (2 / (1 + γ)) + 1)| ≤ 7 / 10 ^ 7 * ρ := by
  have P0 := S.P0
  have r0 := (abs_nonneg _).trans he
  obtain ⟨-, j0, j1, ε1⟩ := endD_sizes r he
  have t := hH.neg.fm b hJ nd_one (A := 106 / 100) (B := 1017 / 1000) (C := 31 / 100000) (w := 1) (d := 1 / 2 ^ 46) (e := 2 / 2 ^ 46) (by rw [abs_neg]; exact h0)
    (by rw [abs_of_pos j0]; exact j1) f0 (by field_simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have F4 := hF.mul nd_quarter (A := 83 / 10000 * ρ) (B := 1 / 4) (w := P * A) (e := ρ / 2 ^ 53 + 1 / 2 ^ 69) ε1 (by norm_num) (by ring) S.x1.1 S.x1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  have ε2 : |ε * (1 / 4) * (1 - γ) * (1 / 4)| ≤ 21 / 10000 * ρ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [ε1, r0]
  have e := F4.mul t (A := 21 / 10000 * ρ) (B := 31 / 100000) (w := P * A) (e := 55 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 80) ε2 f0 (by ring) S.x1.1 S.x1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  refine ⟨e, ?_⟩
  rw [abs_mul]; exact (mul_le_mul ε2 f0 (abs_nonneg _) (by positivity)).trans (by linarith only [r0])

/-- The last denominator. -/
theorem endD_den (b : Bool) (S : Scl P A) (r : Rat x y γ) {i₁ X Y R H : Binary64} {h : ℝ} (hi : Nd i₁ (1 / P) 1 (227 / 100 / 2 ^ 53))
    (hX : Nd X P ((x + y) / 2) (1 / 2 ^ 50)) (hY : Nd Y (P * P) (((x - y) / 2) ^ 2) (1 / 2 ^ 61)) (hR : Nd R P ((1 + γ) / 2) (9 / 2 ^ 53))
    (hH : Nd H P h (1 / 2 ^ 47)) (h0 : |h| ≤ 106 / 100) (k1 : 38 / 10 ≤ 2 * ((x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h))) :
    Nd (pFm b Y (i₁ * d64 0xbfd0000000000000) X + d64 0x3fe0000000000000 * (R + H)) P
      ((x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h)) (1 / 2 ^ 45) := by
  have P0 := S.P0
  have G0 : 0 < 1 + γ := by linarith only [r.g0]
  have q0 := sq_nonneg ((x - y) / 2)
  have q1 : ((x - y) / 2) ^ 2 ≤ 225 / 10 ^ 10 := by
    have := pow_le_pow_left₀ (by linarith only [r.d0] : 0 ≤ (x - y) / 2) (by linarith only [r.d1] : (x - y) / 2 ≤ 3 / 20000) 2
    norm_num at this ⊢; linarith only [this]
  have z0 : 983 / 1000 ≤ (x + y) / 2 := by linarith only [r.x0, r.y0]
  have z1 : (x + y) / 2 ≤ 1017 / 1000 := by linarith only [r.x1, r.y1]
  have i4 := hi.mul nd_mquarter (A := 1) (B := 1 / 4) (w := 1 / P) (e := 1 / 2 ^ 52) (by norm_num) (by norm_num) (by ring) S.i1.1 S.i1.2 (by norm_num) (by norm_num)
  have a4 := hY.fm b i4 hX (A := 225 / 10 ^ 10) (B := 1 / 4) (C := 102 / 100) (w := P) (d := 1 / 2 ^ 60) (e := 1 / 2 ^ 49) (abs_le.2 ⟨by linarith only [q0], q1⟩) (by norm_num)
    (abs_le.2 ⟨by linarith only [z0, q1], by linarith only [z1, q0]⟩) (by field_simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0' := abs_le.1 h0
  have p4 := nd_half.mul (hR.add hH (A := 21 / 10) (e := 1 / 2 ^ 46) (abs_le.2 ⟨by linarith only [h0'.1, r.g0], by linarith only [h0'.2, r.g1]⟩) (by norm_num) (by norm_num))
    (A := 1 / 2) (B := 21 / 10) (w := P) (e := 1 / 2 ^ 46) (by norm_num) (abs_le.2 ⟨by linarith only [h0'.1, r.g0], by linarith only [h0'.2, r.g1]⟩) (one_mul P)
    S.p1.1 S.p1.2 (by norm_num) (by norm_num)
  have den := a4.add p4 (A := 21 / 10) (e := 1 / 2 ^ 45) (abs_le.2 ⟨by linarith only [k1], by linarith only [z1, q0, h0'.2, r.g1]⟩) (by norm_num) (by norm_num)
  rw [add_comm (((x - y) / 2) ^ 2 * (1 * (-1 / 4))) ((x + y) / 2)] at den
  exact den

/-- The last term. -/
theorem endD_last (b : Bool) (S : Scl P A) (r : Rat x y γ) {i₁ F X Y R J H : Binary64} (r1 : ρ ≤ 7 / 100) (he : |ε| ≤ ρ)
    (hi : Nd i₁ (1 / P) 1 (227 / 100 / 2 ^ 53)) (hF : Nd F (P * A) (ε * (1 / 4) * (1 - γ)) (34 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 68))
    (hX : Nd X P ((x + y) / 2) (1 / 2 ^ 50)) (hY : Nd Y (P * P) (((x - y) / 2) ^ 2) (1 / 2 ^ 61)) (hR : Nd R P ((1 + γ) / 2) (9 / 2 ^ 53))
    (hJ : Nd J (1 / P) (2 / (1 + γ)) (1 / 2 ^ 49)) (hH : Nd H P ((((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))) (1 / 2 ^ 47))
    {θ : ℝ} (hθ : |θ| ≤ 1 / 2 ^ 42) :
    Nd (F * d64 0x3fd0000000000000 * pFm b (-H) J (d64 0x3ff0000000000000) /
        (pFm b Y (i₁ * d64 0xbfd0000000000000) X + d64 0x3fe0000000000000 * (R + H))) A
      (ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - (x + y) / 2 * √γ * (2 / (1 + γ)) * (2 / (1 + γ))) /
          (((x + y) / 2 + √γ) / 2 + ((1 + γ) / 2 + (x + y) / 2 * √γ * (2 / (1 + γ))) / 2) * (1 + θ)) (51 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 78) ∧
    |ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - (x + y) / 2 * √γ * (2 / (1 + γ)) * (2 / (1 + γ))) /
          (((x + y) / 2 + √γ) / 2 + ((1 + γ) / 2 + (x + y) / 2 * √γ * (2 / (1 + γ))) / 2) * (1 + θ)| ≤ ρ / 10 ^ 5 := by
  have r0 := (abs_nonneg _).trans he
  obtain ⟨f0, k1, near⟩ := endD_real r he hθ
  obtain ⟨h0, -⟩ := endD_sizes r he
  generalize (((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ)) = h at *
  obtain ⟨e, ε3⟩ := endD_num b S r r1 he hF hJ hH h0 f0
  have den := endD_den b S r hi hX hY hR hH h0 k1
  have k1' : 19 / 10 ≤ (x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h) := by linarith only [k1]
  have Q := e.div den (D := 19 / 10) (Q := ρ / 10 ^ 6) (q := 3 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 80) (w := A) (e := 3 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 79 + ρ / 2 ^ 70) k1' (by norm_num)
    (by rw [abs_div, abs_of_pos (by linarith only [k1'] : 0 < (x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h)), div_le_iff₀ (by linarith only [k1'])]
        have := mul_le_mul_of_nonneg_left k1' r0
        linarith only [this, ε3, r0]) (mul_comm _ _) S.a1.1 S.a1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  have Q' := Q.to (Y := _) (e := 51 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 78) (by
    refine (add_le_add_right near _).trans ?_; norm_num; linarith only [r0])
  refine ⟨Q', ?_⟩
  generalize ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - (x + y) / 2 * √γ * (2 / (1 + γ)) * (2 / (1 + γ))) /
          (((x + y) / 2 + √γ) / 2 + ((1 + γ) / 2 + (x + y) / 2 * √γ * (2 / (1 + γ))) / 2) * (1 + θ) = T at *
  have a := near
  rw [abs_sub_comm] at a
  have b := abs_sub_abs_le_abs_sub T (ε * (1 / 4) * (1 - γ) * (1 / 4) * (-h * (2 / (1 + γ)) + 1) / ((x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h)))
  have c : |ε * (1 / 4) * (1 - γ) * (1 / 4) * (-h * (2 / (1 + γ)) + 1) / ((x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h))| ≤ ρ / 10 ^ 6 := by
    rw [abs_div, abs_of_pos (by linarith only [k1'] : 0 < (x + y) / 2 + ((x - y) / 2) ^ 2 * (1 * (-1 / 4)) + 1 / 2 * ((1 + γ) / 2 + h)), div_le_iff₀ (by linarith only [k1'])]
    have := mul_le_mul_of_nonneg_left k1' r0
    linarith only [this, ε3, r0]
  have a' := a.trans ((by norm_num; linarith only [r0]) : 2 / 10 / 2 ^ 53 * ρ ≤ ρ / 10 ^ 6)
  linarith only [a', b, c, r0]

/-- The three terms. -/
theorem endD_three (b : Bool) (S : Scl P A) (r : Rat x y γ) {i₁ F X Y R J H : Binary64} (r1 : ρ ≤ 7 / 100) (he : |ε| ≤ ρ)
    (hE : Nd E (P * A) ε (201 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 64)) (hi : Nd i₁ (1 / P) 1 (227 / 100 / 2 ^ 53))
    (hF : Nd F (P * A) (ε * (1 / 4) * (1 - γ)) (34 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 68)) (hX : Nd X P ((x + y) / 2) (1 / 2 ^ 50))
    (hY : Nd Y (P * P) (((x - y) / 2) ^ 2) (1 / 2 ^ 61)) (hR : Nd R P ((1 + γ) / 2) (9 / 2 ^ 53))
    (hJ : Nd J (1 / P) (2 / (1 + γ)) (1 / 2 ^ 49)) (hH : Nd H P ((((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))) (1 / 2 ^ 47))
    {θ : ℝ} (hθ : |θ| ≤ 1 / 2 ^ 42) :
    Nd (pFm b (d64 0x3fe0000000000000 * E) i₁ (pFm b (d64 0x3fe0000000000000 * F) J
      (F * d64 0x3fd0000000000000 * pFm b (-H) J (d64 0x3ff0000000000000) /
        (pFm b Y (i₁ * d64 0xbfd0000000000000) X + d64 0x3fe0000000000000 * (R + H))))) A
      (ε / 2 + (ε * (1 / 4) * (1 - γ) * (1 / (1 + γ)) +
        ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - (x + y) / 2 * √γ * (2 / (1 + γ)) * (2 / (1 + γ))) /
          (((x + y) / 2 + √γ) / 2 + ((1 + γ) / 2 + (x + y) / 2 * √γ * (2 / (1 + γ))) / 2) * (1 + θ))) (61 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 64) := by
  have P0 := S.P0
  have r0 := (abs_nonneg _).trans he
  obtain ⟨-, j0, j1, ε1⟩ := endD_sizes r he
  obtain ⟨Q', T1⟩ := endD_last b S r r1 he hi hF hX hY hR hJ hH hθ
  have G0 : 0 < 1 + γ := by linarith only [r.g0]
  have two : 2 / (1 + γ) * (1 / 2) = 1 / (1 + γ) := by field_simp
  have E2 := nd_half.mul hE (A := 1 / 2) (B := ρ) (w := P * A) (e := 151 / 100 * ρ / 2 ^ 53 + 51 / 100 / 2 ^ 64) (by norm_num) he (one_mul _) S.x1.1 S.x1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  have F2 := nd_half.mul hF (A := 1 / 2) (B := 83 / 10000 * ρ) (w := P * A) (e := 171 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 68) (by norm_num) ε1 (one_mul _) S.x1.1 S.x1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  generalize ε * (1 / 4) * (1 - γ) * (1 / 4) * (1 - (x + y) / 2 * √γ * (2 / (1 + γ)) * (2 / (1 + γ))) /
          (((x + y) / 2 + √γ) / 2 + ((1 + γ) / 2 + (x + y) / 2 * √γ * (2 / (1 + γ))) / 2) * (1 + θ) = T at *
  have T1' := abs_le.1 T1
  have X2 : |1 / 2 * (ε * (1 / 4) * (1 - γ)) * (2 / (1 + γ))| ≤ 43 / 10000 * ρ := by
    rw [abs_mul, abs_mul, abs_of_pos j0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := mul_le_mul ε1 j1 j0.le (by positivity)
    linarith only [this, r0]
  have X2' := abs_le.1 X2
  have s1 := F2.fm b hJ Q' (A := 42 / 10000 * ρ) (B := 1017 / 1000) (C := 45 / 10000 * ρ) (w := A) (d := 185 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 67) (e := 24 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 66)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [ε1, r0]) (by rw [abs_of_pos j0]; exact j1)
    (abs_le.2 ⟨by linarith only [X2'.1, T1'.1, r0], by linarith only [X2'.2, T1'.2, r0]⟩) (by field_simp)
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  have he' := abs_le.1 he
  have s2 := E2.fm b hi s1 (A := ρ / 2) (B := 1) (C := 51 / 100 * ρ) (w := A) (d := 315 / 100 * ρ / 2 ^ 53 + 52 / 100 / 2 ^ 64) (e := 61 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 64)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [he]) (by norm_num)
    (abs_le.2 ⟨by linarith only [X2'.1, T1'.1, r0, he'.1], by linarith only [X2'.2, T1'.2, r0, he'.2]⟩) (by field_simp)
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  rw [show ε / 2 + (ε * (1 / 4) * (1 - γ) * (1 / (1 + γ)) + T) = 1 / 2 * ε * 1 + (1 / 2 * (ε * (1 / 4) * (1 - γ)) * (2 / (1 + γ)) + T) by rw [← two]; ring]
  exact s2

end Mathri.Special.CompEllint3.F64
