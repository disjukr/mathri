/-
The error of the form near `x = n` against the size of its own value: `|Q| + 8|Q'|`, bounded below on each interval of the chain by `αQ + 8βQ'` with
signs `α`, `β` that are fixed on a piece of it (`Pc.rel`, `rel_ok`).
-/
module

public import Mathri.Special.BesselN.F64.TransChain
public import Mathri.Special.BesselN.TransTaE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransRel

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransChain
open Mathri.Poly (deriv)

/-- `m/2^100 ≤ αQ + 8βQ'` on `8[s₀, s₀ + s₁]/2^100`, `|α|, |β| ≤ 1`. -/
def loB (a d : List ℤ) (m : ℕ) (s₀ s₁ : ℤ) (c : ℤ × ℤ) : Bool :=
  decide (c.1 ^ 2 ≤ 1) && decide (c.2 ^ 2 ≤ 1) &&
    Mathri.Poly.forceZ s₀ fun s₀ => Mathri.Poly.forceZ s₁ fun s₁ =>
      Mathri.Poly.force (Mathri.Poly.add (Mathri.Poly.smul c.1 a) (Mathri.Poly.smul c.2 d)) fun p =>
        Ta.evK 100 7 ⟨[s₀, s₁], 0⟩ p fun S => (Ta.add ⟨[-m], 0⟩ S).nnOK

/-- `loB` on the pieces of width `s₁` from `s₀` on. -/
def loAll (a d : List ℤ) (m : ℕ) (s₁ : ℤ) : ℤ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | s₀, c :: L => loB a d m s₀ s₁ c && loAll a d m s₁ (s₀ + s₁) L

/-- On `p`, `|Q| + 8|Q'| ≥ m/2^100`, and the bound of the error is at most `ρ/2^53` of that. -/
def rel (a : List ℤ) (ρ : ℚ) (p : Pc) (m : ℕ) (L : List (ℤ × ℤ)) : Bool :=
  decide (0 < p.s₁) && decide (p.s₁ ≤ L.length * (p.s₁ / L.length + 1)) && decide (p.s * 2 ^ 200 ≤ (ρ * p.μ * m * 2 ^ 9) ^ 2) &&
    Mathri.Poly.force (deriv a) fun d => loAll a d m (p.s₁ / L.length + 1) p.s₀ L

private theorem unit_mul {c : ℤ} (h : c ^ 2 ≤ 1) (x : ℝ) : c * x ≤ |x| := by
  have : |(c : ℝ)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact_mod_cast h
  calc c * x ≤ |c * x| := le_abs_self _
    _ = |(c : ℝ)| * |x| := abs_mul _ _
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ = |x| := one_mul _

theorem loB_ok {a : List ℤ} {m : ℕ} {s₀ s₁ : ℤ} {c : ℤ × ℤ} (H : loB a (deriv a) m s₀ s₁ c = true) (hs : 0 < s₁) {t : ℝ} (t0 : 8 * s₀ / 2 ^ 100 ≤ t)
    (t1 : t ≤ 8 * (s₀ + s₁) / 2 ^ 100) : m / 2 ^ 100 ≤ |aQ 100 a t| + 8 * |aQ₁ 100 a t| := by
  have k0 : (0 : ℝ) < 2 ^ 100 := by positivity
  have s0 : (0 : ℝ) < s₁ := by exact_mod_cast hs
  rw [loB, Mathri.Poly.forceZ_eq, Mathri.Poly.forceZ_eq, Mathri.Poly.force_eq, Ta.evK_eq] at H
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨h1, h2⟩, H⟩ := H
  rw [div_le_iff₀ k0] at t0
  rw [le_div_iff₀ k0] at t1
  have q : t / 8 = (s₀ + s₁ * ((t * 2 ^ 100 / 8 - s₀) / s₁)) / 2 ^ 100 := by field_simp; ring
  have h := TIn.pt 100 s₀ s₁ ((t * 2 ^ 100 / 8 - s₀) / s₁)
  have y0 : 0 ≤ (t * 2 ^ 100 / 8 - s₀) / s₁ := div_nonneg (by linarith only [t0]) s0.le
  have y1 : (t * 2 ^ 100 / 8 - s₀) / s₁ ≤ 1 := (div_le_one s0).2 (by linarith only [t1])
  rw [← q] at h
  have M : TIn 100 ⟨[-(m : ℤ)], 0⟩ ((t * 2 ^ 100 / 8 - s₀) / s₁) (-(m / 2 ^ 100)) := by
    rw [TIn]; simp only [ev1]
    rw [mul_neg, mul_div_cancel₀ _ k0.ne']; simp
  have N := (M.add (h.ev 7 y0 y1 (Mathri.Poly.add (Mathri.Poly.smul c.1 a) (Mathri.Poly.smul c.2 (deriv a))))).nn y0 y1 H
  have e : zf 100 (Mathri.Poly.add (Mathri.Poly.smul c.1 a) (Mathri.Poly.smul c.2 (deriv a))) (t / 8) = c.1 * aQ 100 a t + c.2 * (8 * aQ₁ 100 a t) := by
    rw [zf, adL_ev, smL_ev, smL_ev, aQ, aQ₁, zf, zf]; ring
  rw [← zf, e] at N
  have u1 := unit_mul h1 (aQ 100 a t)
  have u2 := unit_mul h2 (8 * aQ₁ 100 a t)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at u2
  linarith only [N, u1, u2]

theorem loAll_ok {a : List ℤ} {m : ℕ} {s₁ : ℤ} (hs : 0 < s₁) {t : ℝ} : ∀ (L : List (ℤ × ℤ)) (s₀ : ℤ), loAll a (deriv a) m s₁ s₀ L = true → L ≠ [] →
    8 * s₀ / 2 ^ 100 ≤ t → t ≤ 8 * (s₀ + L.length * s₁) / 2 ^ 100 → m / 2 ^ 100 ≤ |aQ 100 a t| + 8 * |aQ₁ 100 a t|
  | [], _, _, h, _, _ => absurd rfl h
  | c :: L, s₀, H, _, t0, t1 => by
    rw [loAll, Bool.and_eq_true] at H
    rcases le_total t (8 * (s₀ + s₁) / 2 ^ 100) with k | k
    · exact loB_ok H.1 hs t0 k
    · cases L with
      | nil => exact loB_ok H.1 hs t0 (t1.trans (le_of_eq (by simp)))
      | cons c' L =>
        refine loAll_ok hs (c' :: L) (s₀ + s₁) H.2 (List.cons_ne_nil _ _) (by push_cast; exact k) (t1.trans (le_of_eq ?_))
        rw [List.length_cons (a := c)]; push_cast; ring

theorem rel_ok {a : List ℤ} {ρ : ℚ} {p : Pc} {m : ℕ} {L : List (ℤ × ℤ)} (H : rel a ρ p m L = true) (K : p.ok = true) (ρ0 : 0 ≤ ρ) {E V : ℝ → ℝ} {t : ℝ}
    (t0 : p.l ≤ t) (t1 : t ≤ p.h) (S : TSt E V p.μ (p.s / 2 ^ 124) t) :
    |E t| ≤ ρ / 2 ^ 53 * (|aQ 100 a t| + 8 * |aQ₁ 100 a t|) ∧ |V t| ≤ 4 * (ρ / 2 ^ 53 * (|aQ 100 a t| + 8 * |aQ₁ 100 a t|)) := by
  rw [rel, Mathri.Poly.force_eq] at H
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
  have μ0 := ok_μ K
  have μ4 : (p.μ : ℝ) ≤ 4 := by
    have K := K
    simp only [Pc.ok, Bool.and_eq_true, decide_eq_true_eq] at K
    have := (Rat.cast_le (K := ℝ)).2 (show p.μ ≤ 4 by tauto)
    exact_mod_cast this
  simp only [Pc.ok, Bool.and_eq_true, decide_eq_true_eq] at K
  have c14 := (Rat.cast_le (K := ℝ)).2 K.1.1.2
  have c15 := (Rat.cast_le (K := ℝ)).2 K.1.2
  push_cast at c14 c15
  have L0 : L ≠ [] := by
    rintro rfl
    rw [List.length_nil, Nat.cast_zero, zero_mul] at h2
    exact absurd h1 (not_lt.2 h2)
  have w : 0 < p.s₁ / (L.length : ℤ) + 1 := by have := Int.ediv_nonneg h1.le (Int.natCast_nonneg L.length); omega
  have h2 := (Int.cast_le (R := ℝ)).2 h2
  push_cast at h2
  have lo := loAll_ok w L p.s₀ h4 L0 (c14.trans t0) ((t1.trans c15).trans (div_le_div_of_nonneg_right (by push_cast; linarith only [h2]) (by positivity)))
  have ρ0 := (Rat.cast_le (K := ℝ)).2 ρ0
  have h3 := (Rat.cast_le (K := ℝ)).2 h3
  push_cast at ρ0 h3
  have b0 : 0 ≤ (ρ : ℝ) / 2 ^ 53 * (m / 2 ^ 100) := by positivity
  have lo := mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ ρ / 2 ^ 53 by positivity)
  have r : (p.s : ℝ) / 2 ^ 124 ≤ (p.μ * (ρ / 2 ^ 53 * (m / 2 ^ 100))) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 200)
    field_simp
  constructor
  · refine le_trans (abs_le_of_sq_le_sq ?_ b0) lo
    have := ((le_add_of_nonneg_right (sq_nonneg _)).trans S : (p.μ * E t) ^ 2 ≤ p.s / 2 ^ 124).trans r
    rw [mul_pow, mul_pow] at this
    exact le_of_mul_le_mul_left this (by positivity)
  · refine le_trans (abs_le_of_sq_le_sq (((le_add_of_nonneg_left (sq_nonneg _)).trans S).trans r) (by positivity)) ?_
    exact mul_le_mul μ4 lo b0 (by norm_num)

/-- `rel` on a list of intervals. -/
def relAll (a : List ℤ) (ρ : ℚ) : List Pc → List (ℕ × List (ℤ × ℤ)) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: T, c :: R => rel a ρ p c.1 c.2 && relAll a ρ T R

theorem relAll_mem {a : List ℤ} {ρ : ℚ} : ∀ {T : List Pc} {R : List (ℕ × List (ℤ × ℤ))}, relAll a ρ T R = true → ∀ p ∈ T, ∃ m L, rel a ρ p m L = true
  | [], _, _, p, h => absurd h List.not_mem_nil
  | _ :: _, [], H, _, _ => Bool.noConfusion H
  | q :: T, c :: R, H, p, h => by
    rw [relAll, Bool.and_eq_true] at H
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨c.1, c.2, H.1⟩
    · exact relAll_mem H.2 p h

end Mathri.Special.BesselN.F64.TransRel
