/-
The function `Z` of `Mathri.Special.BesselN.Lang` as a polynomial `σ·k(σ)` with integer coefficients over `2^P` (`zf`), and its check on an interval
of `σ` (`zCell`): `|Z| < 1`, `Z' > 0`, `S²·k/(1 - Z)` is near 1, so that `n²·S²·2Z/(1 - Z)` is near `2n²σ`, and `ψ` is near a polynomial (`zCell_ok`).
-/
module

public import Mathri.Special.BesselN.Tay
public import Mathri.Special.BesselN.Lang
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv)

theorem zf_has (P : ℕ) (p : List ℤ) (σ : ℝ) : HasDerivAt (zf P p) (zf P (deriv p) σ) σ := by
  have e : ∀ (b : ℝ) (p : List ℤ), ev1 b p = Mathri.Poly.ev p b := fun b p => by
    induction p with
    | nil => rfl
    | cons c p ih => rw [ev1, Mathri.Poly.ev, ih]
  have := (Mathri.Poly.hasDerivAt_ev p σ).div_const (2 ^ P)
  rw [← e] at this
  exact this.congr_of_eventuallyEq (.of_forall fun x => by rw [zf, e])

theorem zf_zero (P : ℕ) (k : List ℤ) (σ : ℝ) : zf P (0 :: k) σ = σ * zf P k σ := by rw [zf, ev1, zf]; push_cast; ring

/-- What the check gives at `σ`: `h` a polynomial near `ψ`. -/
structure ZOK (P : ℕ) (k : List ℤ) (ε δ : ℝ) (h σ : ℝ) : Prop where
  z : |zf P (0 :: k) σ| < 1
  z₁ : 0 < zf P (deriv (0 :: k)) σ
  eq : |sL (zf P (0 :: k) σ) (zf P (deriv (0 :: k)) σ) ^ 2 * (2 * zf P (0 :: k) σ / (1 - zf P (0 :: k) σ)) - 2 * σ| ≤ ε * (2 * |σ|)
  ps : |psL (zf P (0 :: k) σ) (zf P (deriv (0 :: k)) σ) (zf P (deriv (deriv (0 :: k))) σ) (zf P (deriv (deriv (deriv (0 :: k)))) σ) - h| ≤ δ

/-- The check on `2^P·σ ∈ [s₀, s₀ + s₁]`: `h` in `(200σ + 129)/262`, `a ≤ Z'`, `|Z| ≤ b < 1`, `w ≤ (1 - Z)(1 - Z²)²`, all over `2^P`, and the errors `2^-e`, `2^-d`. -/
def zCell (P N : ℕ) (k h : List ℤ) (s₀ s₁ : ℤ) (a b w d₁ d₂ e d : ℕ) : Bool :=
  (Ta.ev P N ⟨[s₀, s₁], 0⟩ (0 :: k)).frc fun Z => (Ta.ev P N ⟨[s₀, s₁], 0⟩ (deriv (0 :: k))).frc fun Z₁ =>
  (Ta.ev P N ⟨[s₀, s₁], 0⟩ (deriv (deriv (0 :: k)))).frc fun Z₂ => (Ta.ev P N ⟨[s₀, s₁], 0⟩ (deriv (deriv (deriv (0 :: k))))).frc fun Z₃ =>
  (Ta.ev P N ⟨[s₀, s₁], 0⟩ k).frc fun K => (Ta.ev P N (Ta.mul P N (Ta.con P 1 262) (((⟨[s₀, s₁], 0⟩ : Ta).smul 200).add (Ta.con P 129 1))) h).frc fun H =>
  ((Ta.con P 1 1).sub Z).frc fun u => (Ta.mul P N Z Z).frc fun q => ((Ta.con P 1 1).sub q).frc fun o => (Ta.mul P N Z₁ Z₁).frc fun A =>
  (Ta.mul P N o o).frc fun oo => (Ta.mul P N u oo).frc fun W => (Ta.mul P N Z A).frc fun ZA =>
  ((Ta.mul P N Z₂ o).add (ZA.smul 2)).frc fun N₁ => ((Ta.mul P N Z₃ Z₁).sub (Ta.mul P N Z₂ Z₂)).frc fun D =>
  ((Ta.mul P N (A.add (Ta.mul P N Z Z₂)) o).add ((Ta.mul P N q A).smul 2)).frc fun M =>
  (Ta.mul P N A oo).frc fun V =>
    decide (b < 2 ^ P ∧ 0 < a ∧ 0 < w ∧ d₁ * 2 ^ e ≤ w ∧ d₂ * 2 ^ d * 2 ^ (5 * P) ≤ 4 * (a * (2 ^ P * 2 ^ P - b * b)) ^ 2) &&
    Z.leOK b && Z₁.geOK a && W.geOK w && ((Ta.mul P N A K).sub W).leOK d₁ &&
    (((Ta.mul P N V H).smul 4).sub ((Ta.mul P N N₁ N₁).sub (((Ta.mul P N D oo).add ((Ta.mul P N M A).smul 2)).smul 2))).leOK d₂

theorem zCell_ok {P N : ℕ} {k h : List ℤ} {s₀ s₁ : ℤ} {a b w d₁ d₂ e d : ℕ} (H : zCell P N k h s₀ s₁ a b w d₁ d₂ e d = true) {y : ℝ} (h0 : 0 ≤ y)
    (h1 : y ≤ 1) {σ : ℝ} (hσ : σ = (s₀ + s₁ * y) / 2 ^ P) :
    ZOK P k (1 / 2 ^ e) (1 / 2 ^ d) (zf P h ((200 * σ + 129) / 262)) σ := by
  simp only [zCell, Ta.frc_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨b1, a0, w0, e1, e2⟩, hb⟩, ha⟩, hw⟩, hd1⟩, hd2⟩ := H
  have s := TIn.pt P s₀ s₁ y
  rw [← hσ] at s
  have Z := s.ev N h0 h1 (0 :: k)
  have Z₁ := s.ev N h0 h1 (deriv (0 :: k))
  have Z₂ := s.ev N h0 h1 (deriv (deriv (0 :: k)))
  have Z₃ := s.ev N h0 h1 (deriv (deriv (deriv (0 :: k))))
  have K := s.ev N h0 h1 k
  have o1 := TIn.con P 1 one_pos y
  have x := (TIn.con P 1 (b := 262) (by norm_num) y).mul N h0 h1 ((s.smul 200).add (TIn.con P 129 one_pos y))
  rw [show ((1 : ℤ) : ℝ) / (262 : ℕ) * (((200 : ℤ) : ℝ) * σ + ((129 : ℤ) : ℝ) / (1 : ℕ)) = (200 * σ + 129) / 262 by push_cast; ring] at x
  have F := x.ev N h0 h1 h
  change TIn P _ y (zf P (0 :: k) σ) at Z
  change TIn P _ y (zf P (deriv (0 :: k)) σ) at Z₁
  change TIn P _ y (zf P (deriv (deriv (0 :: k))) σ) at Z₂
  change TIn P _ y (zf P (deriv (deriv (deriv (0 :: k)))) σ) at Z₃
  change TIn P _ y (zf P k σ) at K
  change TIn P _ y (zf P h _) at F
  have zk := zf_zero P k σ
  suffices X : |zf P (0 :: k) σ| < 1 ∧ 0 < zf P (deriv (0 :: k)) σ ∧
      |sL (zf P (0 :: k) σ) (zf P (deriv (0 :: k)) σ) ^ 2 * (2 * zf P (0 :: k) σ / (1 - zf P (0 :: k) σ)) - 2 * σ| ≤ 1 / 2 ^ e * (2 * |σ|) ∧
      |psL (zf P (0 :: k) σ) (zf P (deriv (0 :: k)) σ) (zf P (deriv (deriv (0 :: k))) σ) (zf P (deriv (deriv (deriv (0 :: k)))) σ) -
        zf P h ((200 * σ + 129) / 262)| ≤ 1 / 2 ^ d from ⟨X.1, X.2.1, X.2.2.1, X.2.2.2⟩
  generalize zf P (0 :: k) σ = z at *
  generalize zf P (deriv (0 :: k)) σ = z₁ at *
  generalize zf P (deriv (deriv (0 :: k))) σ = z₂ at *
  generalize zf P (deriv (deriv (deriv (0 :: k)))) σ = z₃ at *
  generalize hf : zf P h ((200 * σ + 129) / 262) = f at *
  generalize zf P k σ = κ at *
  have q := Z.mul N h0 h1 Z
  have o := o1.sub q
  have u := o1.sub Z
  have A := Z₁.mul N h0 h1 Z₁
  have oo := o.mul N h0 h1 o
  have W := u.mul N h0 h1 oo
  have ZA := Z.mul N h0 h1 A
  have N₁ := (Z₂.mul N h0 h1 o).add (ZA.smul 2)
  have D := (Z₃.mul N h0 h1 Z₁).sub (Z₂.mul N h0 h1 Z₂)
  have M := ((A.add (Z.mul N h0 h1 Z₂)).mul N h0 h1 o).add ((q.mul N h0 h1 A).smul 2)
  have V := A.mul N h0 h1 oo
  have c1 := Z.le h0 h1 hb
  have c2 := Z₁.ge h0 h1 ha
  have c3 := W.ge h0 h1 hw
  have c4 := ((A.mul N h0 h1 K).sub W).le h0 h1 hd1
  have c5 := (((V.mul N h0 h1 F).smul 4).sub ((N₁.mul N h0 h1 N₁).sub (((D.mul N h0 h1 oo).add ((M.mul N h0 h1 A).smul 2)).smul 2))).le h0 h1 hd2
  push_cast at c1 c2 c3 c4 c5
  rw [div_one] at c3 c4 c5
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have b1' : (b : ℝ) < 2 ^ P := by exact_mod_cast b1
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have z1 : |z| < 1 := c1.trans_lt ((div_lt_one k0).2 b1')
  have zp : 0 < z₁ := (by positivity : (0 : ℝ) < a / 2 ^ P).trans_le c2
  obtain ⟨g1, g2⟩ := abs_lt.1 z1
  have oz : 0 < 1 - z := by linarith only [g2]
  have ou : 0 < 1 - z ^ 2 := by have := (sq_lt_one_iff_abs_lt_one z).2 z1; linarith only [this]
  have W0 : (w : ℝ) / 2 ^ P ≤ (1 - z) * (1 - z ^ 2) ^ 2 := by refine c3.trans (le_of_eq ?_); ring
  have Wp : 0 < (1 - z) * (1 - z ^ 2) ^ 2 := by positivity
  refine ⟨z1, zp, ?_, ?_⟩
  · have e1' : (d₁ : ℝ) * 2 ^ e ≤ w := by exact_mod_cast e1
    rw [show sL z z₁ ^ 2 * (2 * z / (1 - z)) - 2 * σ = (z₁ * z₁ * κ - (1 - z) * ((1 - z * z) * (1 - z * z))) / ((1 - z) * (1 - z ^ 2) ^ 2) * (2 * σ) by
      rw [sL, show 1 - z * z = 1 - z ^ 2 by ring]
      have o1 := oz.ne'
      have o2 := ou.ne'
      generalize 1 - z ^ 2 = o at *
      generalize 1 - z = m at *
      rw [zk]; field_simp, abs_mul, abs_div, abs_of_pos Wp, abs_mul 2 σ, abs_two]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ Wp]
    refine c4.trans (le_trans ?_ (mul_le_mul_of_nonneg_left W0 (by positivity)))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ k0.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact e1'
  · set G := 4 * (z₁ * (1 - z ^ 2)) ^ 2 with hG
    have Gp : 0 < G := by positivity
    have ob : (2 ^ P * 2 ^ P - b * b : ℝ) / (2 ^ P * 2 ^ P) ≤ 1 - z ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg z) c1
      rw [abs_mul_abs_self, div_mul_div_comm] at this
      rw [sub_div, div_self (by positivity)]; linarith only [this]
    have pb : (0 : ℝ) ≤ 2 ^ P * 2 ^ P - b * b := by
      have := mul_self_le_mul_self (Nat.cast_nonneg b) b1'.le; linarith only [this]
    have e2' : (d₂ : ℝ) * 2 ^ d * 2 ^ (5 * P) ≤ 4 * (a * (2 ^ P * 2 ^ P - b * b)) ^ 2 := by
      have hbb : b * b ≤ 2 ^ P * 2 ^ P := Nat.mul_le_mul b1.le b1.le
      have := (Nat.cast_le (α := ℝ)).2 e2
      push_cast [Nat.cast_sub hbb] at this
      exact this
    have Gl : 4 * (a / 2 ^ P * ((2 ^ P * 2 ^ P - b * b) / (2 ^ P * 2 ^ P))) ^ 2 ≤ G :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul c2 ob (by positivity) zp.le) 2) (by norm_num)
    have id : psL z z₁ z₂ z₃ - f = -(4 * (z₁ * z₁ * ((1 - z * z) * (1 - z * z)) * f) -
        ((z₂ * (1 - z * z) + 2 * (z * (z₁ * z₁))) * (z₂ * (1 - z * z) + 2 * (z * (z₁ * z₁))) -
          2 * ((z₃ * z₁ - z₂ * z₂) * ((1 - z * z) * (1 - z * z)) + 2 * (((z₁ * z₁ + z * z₂) * (1 - z * z) + 2 * (z * z * (z₁ * z₁))) * (z₁ * z₁))))) / G := by
      rw [hG, psL, lL, mL]; field_simp; ring
    rw [id, abs_div, abs_neg, abs_of_pos Gp, div_le_iff₀ Gp]
    refine c5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left Gl (by positivity)))
    rw [show (1 : ℝ) / 2 ^ d * (4 * (a / 2 ^ P * ((2 ^ P * 2 ^ P - b * b) / (2 ^ P * 2 ^ P))) ^ 2) =
      4 * (a * (2 ^ P * 2 ^ P - b * b)) ^ 2 / (2 ^ d * 2 ^ (5 * P)) / 2 ^ P by
        rw [show 5 * P = P + P + P + P + P by ring, pow_add, pow_add, pow_add, pow_add]; field_simp]
    refine div_le_div_of_nonneg_right ?_ k0.le
    rw [le_div_iff₀ (by positivity), ← mul_assoc]; exact e2'

theorem zCell_at {P N : ℕ} {k h : List ℤ} {s₀ s₁ : ℤ} {a b w d₁ d₂ e d : ℕ} (H : zCell P N k h s₀ s₁ a b w d₁ d₂ e d = true) (hs : 0 < s₁) {σ : ℝ}
    (h0 : (s₀ : ℝ) / 2 ^ P ≤ σ) (h1 : σ ≤ ((s₀ + s₁ : ℤ) : ℝ) / 2 ^ P) :
    ZOK P k (1 / 2 ^ e) (1 / 2 ^ d) (zf P h ((200 * σ + 129) / 262)) σ := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have s0 : (0 : ℝ) < s₁ := by exact_mod_cast hs
  rw [div_le_iff₀ k0] at h0
  rw [le_div_iff₀ k0] at h1
  push_cast at h1
  refine zCell_ok H (y := (σ * 2 ^ P - s₀) / s₁) (div_nonneg (by linarith only [h0]) s0.le) ((div_le_one s0).2 (by linarith only [h1])) ?_
  field_simp; ring

end Mathri.Special.BesselN
