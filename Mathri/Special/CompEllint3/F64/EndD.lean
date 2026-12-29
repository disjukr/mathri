/-
`cjD` of `Mathri.Special.CompEllint3.F64.Step` in reals: with `P` and `A` taken as 1, `g = γ`, `a = x`, `b = y`, `xy = γ` and the
defect `ε`, the value is

    ε/2 + (ε'/2)/p + e/(a'' + p''),   ε' = ε (1 - γ)/4,   p = (1 + γ)/2,   e = ε' (1 - g'/p)/4,

within `6.1ρ·2^-53 + 2^-64`, `|ε| ≤ ρ` (`endD_three` in `EndDThree`).
-/
module

public import Mathri.Special.CompEllint3.F64.EndE
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {P A ε ρ γ x y : ℝ} {a₁ b₁ P₁ E : Binary64}

theorem nd_one : Nd (d64 0x3ff0000000000000) 1 1 0 := by
  obtain ⟨f, v⟩ := dq_one_ok
  exact ⟨f, by norm_num, by norm_num, by rw [v]; norm_num⟩

theorem nd_half : Nd (d64 0x3fe0000000000000) 1 (1 / 2) 0 := by
  obtain ⟨f, v⟩ := dq_half_ok
  exact ⟨f, by norm_num, by norm_num, by rw [v]; norm_num⟩

theorem nd_quarter : Nd (d64 0x3fd0000000000000) 1 (1 / 4) 0 := by
  have := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  exact ⟨this.1, by norm_num, by norm_num, by rw [this.2]; norm_num⟩

theorem nd_mquarter : Nd (d64 0xbfd0000000000000) 1 (-1 / 4) 0 := by
  have := of_decodes (w := 0xbfd0000000000000) (q := -1 / 4) (by decide +kernel)
  exact ⟨this.1, by norm_num, by norm_num, by rw [this.2]; norm_num⟩

/-- What the scales satisfy. -/
structure Scl (P A : ℝ) : Prop where
  P0 : 0 < P
  A0 : 0 < A
  p1 : 1 / 2 ^ 200 ≤ P ∧ P ≤ 2 ^ 200
  p2 : 1 / 2 ^ 200 ≤ P * P ∧ P * P ≤ 2 ^ 200
  i1 : 1 / 2 ^ 200 ≤ 1 / P ∧ 1 / P ≤ 2 ^ 200
  x1 : 1 / 2 ^ 200 ≤ P * A ∧ P * A ≤ 2 ^ 200
  a1 : 1 / 2 ^ 200 ≤ A ∧ A ≤ 2 ^ 200

theorem scl_of (hP : Mid 40 P) (hA : Mid 40 A) : Scl P A := by
  have P0 := hP.pos
  have A0 := hA.pos
  have m : ∀ {x y : ℝ}, Mid 40 x → Mid 40 y → 1 / 2 ^ 200 ≤ x * y ∧ x * y ≤ 2 ^ 200 := fun hx hy =>
    ⟨le_trans (by norm_num) (mul_le_mul hx.1 hy.1 (by positivity) hx.pos.le), (mul_le_mul hx.2 hy.2 hy.pos.le (by positivity)).trans (by norm_num)⟩
  refine ⟨P0, A0, ⟨le_trans (by norm_num) hP.1, hP.2.trans (by norm_num)⟩, m hP hP, ⟨?_, ?_⟩, m hP hA, ⟨le_trans (by norm_num) hA.1, hA.2.trans (by norm_num)⟩⟩
  · exact one_div_le_one_div_of_le P0 (hP.2.trans (by norm_num))
  · rw [div_le_iff₀ P0]; linarith only [hP.1, (by norm_num : (1 : ℝ) = 2 ^ 40 * (1 / 2 ^ 40)), (by norm_num : (2 : ℝ) ^ 40 ≤ 2 ^ 200), mul_le_mul (by norm_num : (2 : ℝ) ^ 40 ≤ 2 ^ 200) hP.1 (by positivity) (by positivity)]

/-- What the ratios satisfy. -/
structure Rat (x y γ : ℝ) : Prop where
  g0 : 968 / 1000 ≤ γ
  g1 : γ ≤ 1033 / 1000
  x0 : 983 / 1000 ≤ x
  x1 : x ≤ 1017 / 1000
  y0 : 983 / 1000 ≤ y
  y1 : y ≤ 1017 / 1000
  xy : x * y = γ
  d0 : 0 ≤ x - y
  d1 : x - y ≤ 3 / 10000

/-- `1/P`, `g` and `ε'`. -/
theorem endD_one (b : Bool) (S : Scl P A) (r : Rat x y γ) (hP : Nd P₁ P 1 (126 / 100 / 2 ^ 53)) (ha : Nd a₁ P x (129 / 100 / 2 ^ 53))
    (hb : Nd b₁ P y (357 / 100 / 2 ^ 53)) (hE : Nd E (P * A) ε (201 / 100 * ρ / 2 ^ 53 + 1 / 2 ^ 64)) (he : |ε| ≤ ρ) (r1 : ρ ≤ 7 / 100) :
    Nd (d64 0x3ff0000000000000 / P₁) (1 / P) 1 (227 / 100 / 2 ^ 53) ∧
    Nd (a₁ * b₁ * (d64 0x3ff0000000000000 / P₁)) P γ (94 / 10 / 2 ^ 53) ∧
    Nd (E * d64 0x3fd0000000000000 * pFm b (-(a₁ * b₁ * (d64 0x3ff0000000000000 / P₁))) (d64 0x3ff0000000000000 / P₁) (d64 0x3ff0000000000000))
      (P * A) (ε * (1 / 4) * (1 - γ)) (34 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 68) := by
  have P0 := S.P0
  have r0 := (abs_nonneg _).trans he
  have g := abs_le.2 (⟨by linarith only [r.g0], r.g1⟩ : -(1033 / 1000 : ℝ) ≤ γ ∧ γ ≤ 1033 / 1000)
  have i := (nd_one.div hP (D := 1) (Q := 1) (q := 1265 / 1000 / 2 ^ 53) (w := 1 / P) (e := 227 / 100 / 2 ^ 53) le_rfl (by norm_num) (by norm_num) (by field_simp)
    S.i1.1 S.i1.2 (by norm_num) (by norm_num) (by norm_num)).to (Y := 1) (e := 227 / 100 / 2 ^ 53) (by norm_num)
  have m := ha.mul hb (A := 1017 / 1000) (B := 1017 / 1000) (e := 598 / 100 / 2 ^ 53) (abs_le.2 ⟨by linarith only [r.x0], r.x1⟩)
    (abs_le.2 ⟨by linarith only [r.y0], r.y1⟩) rfl S.p2.1 S.p2.2 (by norm_num) (by norm_num)
  rw [r.xy] at m
  have G := m.mul i (A := 1033 / 1000) (B := 1) (w := P) (e := 94 / 10 / 2 ^ 53) g (by norm_num) (by field_simp) S.p1.1 S.p1.2 (by norm_num) (by norm_num)
  rw [mul_one] at G
  have d : |-γ * 1 + 1| ≤ 33 / 1000 := abs_le.2 ⟨by linarith only [r.g1], by linarith only [r.g0]⟩
  have t := G.neg.fm b i nd_one (A := 1033 / 1000) (B := 1) (C := 33 / 1000) (d := 1285 / 100 / 2 ^ 53) (e := 129 / 10 / 2 ^ 53) (by rw [abs_neg]; exact g)
    (by norm_num) d (by field_simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E4 := hE.mul nd_quarter (A := ρ) (B := 1 / 4) (w := P * A) (e := 76 / 100 * ρ / 2 ^ 53 + 26 / 100 / 2 ^ 64) he (by norm_num) (by ring) S.x1.1 S.x1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  have f := E4.mul t (A := ρ / 4) (B := 33 / 1000) (w := P * A) (e := 34 / 10 * ρ / 2 ^ 53 + 1 / 2 ^ 68) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [he]) d (by ring) S.x1.1 S.x1.2
    (by norm_num; linarith only [r0, r1]) (by norm_num; linarith only [r0, r1])
  refine ⟨i, G, ?_⟩
  rw [show ε * (1 / 4) * (1 - γ) = ε * (1 / 4) * (-γ * 1 + 1) by ring]
  exact f

variable {i₁ g₁ F : Binary64} {f : ℝ}

/-- The state after a step, in doubles: `p`, `a'`, `(a - b)/2`, `1/p`, `g'`. -/
theorem endD_two (b : Bool) (S : Scl P A) (r : Rat x y γ) (hP : Nd P₁ P 1 (126 / 100 / 2 ^ 53)) (ha : Nd a₁ P x (129 / 100 / 2 ^ 53))
    (hb : Nd b₁ P y (357 / 100 / 2 ^ 53)) (hg : Nd g₁ P γ (94 / 10 / 2 ^ 53)) :
    let X := d64 0x3fe0000000000000 * (a₁ + b₁)
    let y' := d64 0x3fe0000000000000 * (a₁ - b₁)
    let R := d64 0x3fe0000000000000 * (P₁ + g₁)
    Nd X P ((x + y) / 2) (1 / 2 ^ 50) ∧ Nd (y' * y') (P * P) (((x - y) / 2) ^ 2) (1 / 2 ^ 61) ∧ Nd R P ((1 + γ) / 2) (9 / 2 ^ 53) ∧
    Nd (d64 0x3ff0000000000000 / R) (1 / P) (2 / (1 + γ)) (1 / 2 ^ 49) ∧
    Nd (pFm b X X (-(d64 0x3fe0000000000000 * (y' * y'))) * (d64 0x3ff0000000000000 / R)) P
      ((((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2) * (2 / (1 + γ))) (1 / 2 ^ 47) := by
  intro X y' R
  have P0 := S.P0
  have half : ∀ {z : Binary64} {Z B e : ℝ} {e' : ℝ}, Nd z P Z e → |Z| ≤ B → (e / 2 + 1 / 2 ^ 53 * (B + e) + 1 / 2 ^ 200 ≤ e') → B + e ≤ 2 ^ 100 → 0 ≤ e →
      Nd (d64 0x3fe0000000000000 * z) P (Z / 2) e' := fun {z Z B e e'} h hB he hb e0 => by
    have B0 := (abs_nonneg _).trans hB
    have := nd_half.mul h (A := 1 / 2) (B := B) (w := P) (e := e') (by norm_num) hB (one_mul P) S.p1.1 S.p1.2 (by linarith only [he, B0, e0]) (by linarith only [hb, B0, e0])
    rw [one_div_mul_eq_div] at this; exact this
  have q0 : ((x - y) / 2) ^ 2 ≤ 1 / 40000000 := by
    have := pow_le_pow_left₀ (by linarith only [r.d0] : 0 ≤ (x - y) / 2) (by linarith only [r.d1] : (x - y) / 2 ≤ 3 / 20000) 2
    norm_num at this ⊢; linarith only [this]
  have q1 := sq_nonneg ((x - y) / 2)
  have ne : ∀ n : ℕ, (0 : ℝ) ≤ 1 / 2 ^ n := fun n => by positivity
  have X1 := half (ha.add hb (A := 2034 / 1000) (e := 1 / 2 ^ 50) (abs_le.2 ⟨by linarith only [r.x0, r.y0], by linarith only [r.x1, r.y1]⟩) (by norm_num) (by norm_num))
    (B := 2034 / 1000) (e' := 1 / 2 ^ 50) (abs_le.2 ⟨by linarith only [r.x0, r.y0], by linarith only [r.x1, r.y1]⟩) (by norm_num) (by norm_num) (ne 50)
  have Y1 := half (ha.sub hb (A := 3 / 10000) (e := 1 / 2 ^ 50) (abs_le.2 ⟨by linarith only [r.d0], r.d1⟩) (by norm_num) (by norm_num))
    (B := 3 / 10000) (e' := 1 / 2 ^ 50) (abs_le.2 ⟨by linarith only [r.d0], r.d1⟩) (by norm_num) (by norm_num) (ne 50)
  have Y2 := Y1.mul Y1 (A := 3 / 20000) (B := 3 / 20000) (w := P * P) (e := 1 / 2 ^ 61) (abs_le.2 ⟨by linarith only [r.d0], by linarith only [r.d1]⟩)
    (abs_le.2 ⟨by linarith only [r.d0], by linarith only [r.d1]⟩) rfl S.p2.1 S.p2.2 (by norm_num) (by norm_num)
  rw [← sq ((x - y) / 2)] at Y2
  have R1 := half (hP.add hg (A := 2033 / 1000) (e := 13 / 2 ^ 53) (abs_le.2 ⟨by linarith only [r.g0], by linarith only [r.g1]⟩) (by norm_num) (by norm_num))
    (B := 2033 / 1000) (e' := 9 / 2 ^ 53) (abs_le.2 ⟨by linarith only [r.g0], by linarith only [r.g1]⟩) (by norm_num) (by norm_num) (by norm_num)
  have J := nd_one.div R1 (D := 984 / 1000) (Q := 1017 / 1000) (q := 94 / 10 / 2 ^ 53) (w := 1 / P) (e := 1 / 2 ^ 49) (by linarith only [r.g0]) (by norm_num)
    (by rw [abs_of_pos (by have := r.g0; positivity), div_le_iff₀ (by linarith only [r.g0])]; linarith only [r.g0]) (by field_simp) S.i1.1 S.i1.2 (by norm_num) (by norm_num) (by norm_num)
  rw [one_div_div] at J
  have m0 : ((x + y) / 2) ^ 2 ≤ 1035 / 1000 := by
    have := pow_le_pow_left₀ (by linarith only [r.x0, r.y0] : 0 ≤ (x + y) / 2) (by linarith only [r.x1, r.y1] : (x + y) / 2 ≤ 1017 / 1000) 2
    norm_num at this ⊢; linarith only [this]
  have m1 : 966 / 1000 ≤ ((x + y) / 2) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (by linarith only [r.x0, r.y0] : 983 / 1000 ≤ (x + y) / 2) 2
    norm_num at this ⊢; linarith only [this]
  have hY := nd_half.mul Y2 (A := 1 / 2) (B := 1 / 40000000) (w := P * P) (e := 1 / 2 ^ 60) (by norm_num) (abs_le.2 ⟨by linarith only [q1], q0⟩) (one_mul _) S.p2.1 S.p2.2 (by norm_num) (by norm_num)
  have H := X1.fm b X1 hY.neg (A := 1017 / 1000) (B := 1017 / 1000) (C := 1036 / 1000) (w := P * P) (d := 34 / 10 / 2 ^ 50) (e := 1 / 2 ^ 48) (abs_le.2 ⟨by linarith only [r.x0, r.y0], by linarith only [r.x1, r.y1]⟩)
    (abs_le.2 ⟨by linarith only [r.x0, r.y0], by linarith only [r.x1, r.y1]⟩) (abs_le.2 ⟨by linarith only [m1, q0], by linarith only [m0, q1]⟩) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := H.mul J (A := 1036 / 1000) (B := 1017 / 1000) (w := P) (e := 1 / 2 ^ 47) (abs_le.2 ⟨by linarith only [m1, q0], by linarith only [m0, q1]⟩)
    (by rw [abs_of_pos (by have := r.g0; positivity), div_le_iff₀ (by linarith only [r.g0])]; linarith only [r.g0]) (by field_simp) S.p1.1 S.p1.2 (by norm_num) (by norm_num)
  refine ⟨X1, Y2, R1, J, ?_⟩
  rw [show ((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 / 2 = (x + y) / 2 * ((x + y) / 2) + -(1 / 2 * ((x - y) / 2) ^ 2) by ring]
  exact h

end Mathri.Special.CompEllint3.F64
