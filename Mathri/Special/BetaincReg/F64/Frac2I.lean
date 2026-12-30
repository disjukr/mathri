/-
The 22 steps of the fraction for two parameters of at least 8 in doubles (`f2D_ok`): `T_4` within `39 u` before the last coefficient, in the form that the
four steps in pairs take.
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2H
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {a b x w s σ : ℝ}

/-- Eleven steps, from `n` to `n - 10`. -/
def f2D11 (β : Bool) (c : F2C) (n : ℕ) (p q : Binary64) : Binary64 × Binary64 :=
  let S := (List.range 11).foldl (fun S i => f2S β c (dK (n - i)) S) ⟨p, q, dK 1 / pFm β (dK (2 * n - 1)) c.e c.as⟩
  (S.p, S.q)

/-- The bound of the error after `i` steps. -/
noncomputable def f2E (i : ℕ) : ℝ := if i ≤ 19 then 38 else if i = 20 then 352 / 10 else 36

/-- The sizes and the error carried on. -/
private theorem next (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {S : F2V} {i : ℕ} (hi : i ≤ 21) (fk : Fin64 k) (vk : val k = (26 - i : ℕ)) {E E' : ℝ}
    (E0 : 0 ≤ E) (hE : E ≤ 100) (hE' : E' ≤ 100) (hS : F2St a b x s σ E i S)
    (hb : 123 / 10 * (σ * bt a b x (25 - i : ℕ) * f2U a b x σ i) + (193 / 10 + E) * |σ ^ 2 * al a b x (26 - i : ℕ)| +
          28 / 100 * (σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ))) + 101 / 100 * (f2U a b x σ (i + 1) * f2U a b x σ i) ≤
        E' * (f2U a b x σ (i + 1) * f2U a b x σ i)) : F2St a b x s σ E' (i + 1) (f2S β c k S) := by
  obtain ⟨f1, e1, f2, e2, e3⟩ := f2S_spec β h hi fk vk E0 hE hS
  obtain ⟨u0, u1, u2, -⟩ := f2sz h hi
  have p0 : 0 < val S.p := lt_of_lt_of_le (by positivity) hS.p0
  have hp : |val (f2S β c k S).p - f2U a b x σ (i + 1) * val S.p| ≤ E' / 2 ^ 53 * (f2U a b x σ (i + 1) * val S.p) := by
    refine le_of_mul_le_mul_right (e3.trans ?_) u0
    have := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 / 2 ^ 53 * val S.p by positivity)
    exact this.trans (le_of_eq (by ring))
  have P : 0 < f2U a b x σ (i + 1) * val S.p := mul_pos (by linarith) p0
  have q := mul_le_mul_of_nonneg_right hE' P.le
  have hp' := hp
  rw [show E' / 2 ^ 53 * (f2U a b x σ (i + 1) * val S.p) = 1 / 2 ^ 53 * (E' * (f2U a b x σ (i + 1) * val S.p)) by ring] at hp'
  obtain ⟨l1, l2⟩ := abs_le.1 hp'
  have L := mul_le_mul_of_nonneg_right u1 p0.le
  have M := mul_le_mul_of_nonneg_right u2 p0.le
  refine ⟨f1, by rw [e1]; exact hS.fp, f2, e2, by rw [e1]; exact hS.p0, by rw [e1]; exact hS.p1, ?_, ?_, by rw [e1]; exact hp⟩
  · have : (1 : ℝ) / 2 ^ (6 * (i + 1 + 1)) = 1 / 64 * (1 / 2 ^ (6 * (i + 1))) := by rw [show 6 * (i + 1 + 1) = 6 * (i + 1) + 6 by ring, pow_add]; ring
    have := hS.p0
    norm_num at l1 q ⊢; norm_num at *; linarith
  · have : (2 : ℝ) ^ (10 * (i + 1 + 1)) = 1024 * 2 ^ (10 * (i + 1)) := by rw [show 10 * (i + 1 + 1) = 10 * (i + 1) + 10 by ring, pow_add]; ring
    have := hS.p1
    norm_num at l2 q ⊢; norm_num at *; linarith

/-- A step up to the sixth coefficient. -/
theorem f2S_ok (β : Bool) (h : F2D c a b x w s σ) {k : Binary64} {S : F2V} {i : ℕ} (hi : i ≤ 20) (fk : Fin64 k) (vk : val k = (26 - i : ℕ))
    (hS : F2St a b x s σ (f2E i) i S) : F2St a b x s σ (f2E (i + 1)) (i + 1) (f2S β c k S) := by
  have b1 : ∀ j, 0 ≤ f2E j ∧ f2E j ≤ 100 := fun j => by unfold f2E; split_ifs <;> constructor <;> norm_num
  refine next β h (by omega) fk vk (b1 i).1 (b1 i).2 (b1 _).2 hS ?_
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := f2sz h (i := i) (by omega)
  have σ2 : 0 < σ ^ 2 := pow_pos h.sp.2 2
  have K : |σ ^ 2 * al a b x (26 - i : ℕ)| ≤ (if i ≤ 18 then 9 / 17 else if i = 19 then 35 / 74 else 12 / 23) * (f2U a b x σ (i + 1) * f2U a b x σ i) := by
    have := mul_le_mul_of_nonneg_left (f2k_le h.H hi) σ2.le
    rw [abs_mul, abs_of_pos σ2]
    refine this.trans (le_of_eq ?_)
    unfold f2U; ring
  have TT := mul_pos (show 0 < f2U a b x σ (i + 1) by linarith) u0
  have BT : σ * bt a b x (25 - i : ℕ) * f2U a b x σ i = f2U a b x σ (i + 1) * f2U a b x σ i - σ ^ 2 * al a b x (26 - i : ℕ) := by linarith
  rw [BT]
  generalize f2U a b x σ (i + 1) * f2U a b x σ i = T at *
  generalize σ * bt a b x (25 - i : ℕ) * (σ * bt a b x (26 - i : ℕ)) = C at *
  generalize σ ^ 2 * al a b x (26 - i : ℕ) = A at *
  rcases u5 with ⟨A0, c1, c2⟩ | ⟨i18, A0, k1, c1⟩
  · rw [abs_of_nonneg A0] at K ⊢
    unfold f2E
    rcases (show i ≤ 18 ∨ i = 19 ∨ i = 20 by omega) with j | j | j
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [ite_eq_left j] at K
      linarith
    · subst j
      have := c2 le_rfl
      norm_num at K ⊢
      linarith
    · subst j
      have := c2 (by norm_num)
      norm_num at K ⊢
      linarith
  · rw [abs_of_nonpos A0] at k1 ⊢
    unfold f2E
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    linarith

end Mathri.Special.BetaincReg.F64
