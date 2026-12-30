/-
The series `I_y(B, A) = T·S_0`, `T = y^B·(1-y)^A/(B·B(B, A))`, `S_k = Σ_i Π_{j < i} r_(k+j)`, `r_k = (A+B+k)·y/(B+1+k)`: `S_k = 1 + r_k·S_(k+1)`
(`srS_step`), its rest by an approximate solution of the recurrence (`srS_near`), and `1 - I_y(B, A) ≥ T·W` from the recurrence in `B` (`srW_le`).
-/
module

public import Mathri.Special.BetaincReg.Cmp
import Mathri.Special.BetaincReg.Loss
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Finset

variable {A B y : ℝ}

noncomputable def srr (A B y : ℝ) (k : ℕ) : ℝ := (A + B + k) * y / (B + 1 + k)
noncomputable def srS (A B y : ℝ) (k : ℕ) : ℝ := ∑' i, ∏ j ∈ range i, srr A B y (k + j)
noncomputable def srT (A B y : ℝ) : ℝ := dn B A y / B

private theorem srr_shift (A B y : ℝ) (k j : ℕ) : srr A B y (k + j) = y * (B + k + A + j) / (B + k + 1 + j) := by
  unfold srr; push_cast; congr 1 <;> ring

private theorem srr_shift' (A B y : ℝ) (k i : ℕ) : ∏ j ∈ range i, srr A B y (k + j) = betaincTerm (B + k) A y i := by
  unfold betaincTerm; exact prod_congr rfl fun j _ => srr_shift A B y k j

theorem srS_sum (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) (k : ℕ) : HasSum (fun i => ∏ j ∈ range i, srr A B y (k + j)) (srS A B y k) := by
  have h := hasSum_betaincTerm (a := B + k) (b := A) (by positivity) hA h0 h1
  have : Summable (fun i => ∏ j ∈ range i, srr A B y (k + j)) := by simp only [srr_shift']; exact h.summable
  exact this.hasSum

theorem srr_pos (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (k : ℕ) : 0 < srr A B y k := by unfold srr; positivity

theorem srS_step (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) (k : ℕ) : srS A B y k = 1 + srr A B y k * srS A B y (k + 1) := by
  have h := (srS_sum hA hB h0 h1 k).summable
  unfold srS
  rw [h.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [range_zero, prod_empty]
  congr 1
  refine tsum_congr fun i => ?_
  rw [prod_range_succ', mul_comm, add_zero]
  congr 1
  exact prod_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by ring]

theorem srS_one (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) (k : ℕ) : 1 ≤ srS A B y k := by
  have h := le_hasSum (srS_sum hA hB h0 h1 k) 0 fun i _ => prod_nonneg fun j _ => (srr_pos hA hB h0 _).le
  simpa using h

/-- A geometric series above. -/
theorem srS_le (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) {k : ℕ} {ρ : ℝ} (hρ : ρ < 1) (h : ∀ j, k ≤ j → srr A B y j ≤ ρ) :
    srS A B y k ≤ 1 / (1 - ρ) := by
  have ρ0 : 0 ≤ ρ := (srr_pos hA hB h0 k).le.trans (h k le_rfl)
  have g := hasSum_geometric_of_lt_one ρ0 hρ
  rw [one_div]
  refine hasSum_le (fun i => ?_) (srS_sum hA hB h0 h1 k) g
  calc ∏ j ∈ range i, srr A B y (k + j) ≤ ∏ _j ∈ range i, ρ := by
        gcongr with j
        · exact fun j _ => (srr_pos hA hB h0 _).le
        · exact h _ (Nat.le_add_right _ _)
    _ = ρ ^ i := by rw [prod_const, card_range]

/-- What solves the recurrence nearly is near the rest of the series. -/
theorem srS_near (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) {K : ℕ} {P : ℕ → ℝ} {ε M : ℝ} (hP : ∀ k, K ≤ k → |P k - 1 - srr A B y k * P (k + 1)| ≤ ε)
    (hM : ∀ k, K ≤ k → |P k| ≤ M) (hS : ∀ k, K ≤ k → srS A B y k ≤ M) : |P K - srS A B y K| ≤ ε * srS A B y K := by
  have s := srS_sum hA hB h0 h1 K
  have t0 := s.summable.tendsto_atTop_zero
  have pos : ∀ i, 0 ≤ ∏ j ∈ range i, srr A B y (K + j) := fun i => prod_nonneg fun j _ => (srr_pos hA hB h0 _).le
  have key : ∀ n, |P K - srS A B y K| ≤ ε * ∑ i ∈ range n, ∏ j ∈ range i, srr A B y (K + j) +
      (∏ j ∈ range n, srr A B y (K + j)) * |P (K + n) - srS A B y (K + n)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      rw [sum_range_succ, prod_range_succ, mul_add, add_assoc]
      refine add_le_add_right ?_ _
      have e : P (K + n) - srS A B y (K + n) = (P (K + n) - 1 - srr A B y (K + n) * P (K + n + 1)) +
          srr A B y (K + n) * (P (K + n + 1) - srS A B y (K + n + 1)) := by
        rw [srS_step hA hB h0 h1 (K + n)]; ring
      have a := abs_add_le (P (K + n) - 1 - srr A B y (K + n) * P (K + n + 1)) (srr A B y (K + n) * (P (K + n + 1) - srS A B y (K + n + 1)))
      rw [← e, abs_mul, abs_of_pos (srr_pos hA hB h0 _)] at a
      have b := mul_le_mul_of_nonneg_left (a.trans (add_le_add_left (hP (K + n) (Nat.le_add_right _ _)) _)) (pos n)
      rw [show K + (n + 1) = K + n + 1 by ring]
      linarith only [b]
  have M0 : ∀ n, |P (K + n) - srS A B y (K + n)| ≤ 2 * M := fun n => by
    have a := hM (K + n) (Nat.le_add_right _ _)
    have b := hS (K + n) (Nat.le_add_right _ _)
    have c := abs_sub (P (K + n)) (srS A B y (K + n))
    rw [abs_of_nonneg (zero_le_one.trans (srS_one hA hB h0 h1 _))] at c
    linarith only [a, b, c]
  have l := (s.tendsto_sum_nat.const_mul ε).add (t0.mul_const (2 * M))
  rw [zero_mul, add_zero] at l
  exact ge_of_tendsto' l fun n => (key n).trans (add_le_add_right (mul_le_mul_of_nonneg_left (M0 n) (pos n)) _)

/-! ## The function -/

theorem srT_pos (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) : 0 < srT A B y := div_pos (dn_pos hB hA h0 h1) hB

theorem inc_eq (hA : 0 < A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) : betainc B A y = srT A B y * srS A B y 0 := by
  have h := hasSum_betaincTerm (a := B) (b := A) hB hA h0 h1
  have e : srS A B y 0 = _ := (srS_sum hA hB h0 h1 0).unique (by simp only [srr_shift', Nat.cast_zero, add_zero]; exact h)
  have w : 0 < y ^ B * (1 - y) ^ A := mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos (by linarith only [h1]) _)
  have b := ProbabilityTheory.beta_pos hB hA
  rw [e, srT, dn, betainc]
  field_simp

/-- The factor in front from `Γ`. -/
theorem srT_eq (hA : 0 < A) (hB : 0 < B) (y : ℝ) : srT A B y = y ^ B * (1 - y) ^ A * Real.Gamma (A + B) / (Real.Gamma A * Real.Gamma (1 + B)) := by
  have g1 := Real.Gamma_pos_of_pos hA
  have g2 := Real.Gamma_pos_of_pos hB
  have g3 := Real.Gamma_pos_of_pos (add_pos hA hB)
  rw [srT, dn, ProbabilityTheory.beta, add_comm 1 B, Real.Gamma_add_one hB.ne', add_comm B A]
  field_simp

/-- The recurrence in `B`. -/
theorem co_step (hA : 0 < A) (hB : 1 < B) (h0 : 0 < y) (h1 : y < 1) :
    1 - betainc B A y = srT A B y * (B / ((A + B - 1) * y)) + (1 - betainc (B - 1) A y) ∧ srT A (B - 1) y = srT A B y * (B / ((A + B - 1) * y)) := by
  have B0 : 0 < B := by linarith only [hB]
  have B1 : 0 < B - 1 := by linarith only [hB]
  have AB : 0 < A + B - 1 := by linarith only [hA, hB]
  have g1 := Real.Gamma_pos_of_pos hA
  have g2 := Real.Gamma_pos_of_pos B0
  have g3 := Real.Gamma_pos_of_pos AB
  have AB' := AB.ne'
  have e1 : srT A (B - 1) y = srT A B y * (B / ((A + B - 1) * y)) := by
    rw [srT_eq hA B1, srT_eq hA B0, show A + (B - 1) = A + B - 1 by ring, show 1 + (B - 1) = B by ring, show A + B = A + B - 1 + 1 by ring,
      Real.Gamma_add_one AB.ne', add_comm 1 B, Real.Gamma_add_one B0.ne', Real.rpow_sub_one h0.ne']
    generalize A + B - 1 = C at *
    rw [add_sub_cancel_right]
    field_simp
  refine ⟨?_, e1⟩
  have s : srS A (B - 1) y 1 = srS A B y 0 := by
    unfold srS
    refine tsum_congr fun i => prod_congr rfl fun j _ => ?_
    unfold srr; push_cast; congr 1 <;> ring
  rw [inc_eq hA B1 h0 h1, srS_step hA B1 h0 h1 0, s, inc_eq hA B0 h0 h1, e1, srr]
  push_cast
  have : (A + (B - 1) + 0) * y / (B - 1 + 1 + 0) = (A + B - 1) * y / B := by congr 1 <;> ring
  rw [this]
  field_simp
  ring

/-- What `1 - I` is at least, over `T`. -/
noncomputable def srW (A y : ℝ) : ℕ → ℝ → ℝ
  | 0, B => B / (A * y)
  | m + 1, B => B / ((A + B - 1) * y) * (1 + srW A y m (B - 1))

theorem srW_le (hA : 0 < A) (h0 : 0 < y) (h1 : y < 1) : ∀ (m : ℕ) (B : ℝ), m + 1 ≤ B → srT A B y * srW A y m B ≤ 1 - betainc B A y
  | 0, B, hB => by
    have hB : 1 ≤ B := by simpa using hB
    have B0 : 0 < B := by linarith only [hB]
    refine le_of_eq_of_le ?_ (co_low hB hA h0 h1)
    rw [srW, srT]; field_simp
  | m + 1, B, hB => by
    push_cast at hB
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    obtain ⟨e1, e2⟩ := co_step (B := B) hA (by linarith only [hB, m0]) h0 h1
    have i := srW_le hA h0 h1 m (B - 1) (by linarith only [hB])
    rw [e2] at i
    rw [e1, srW]
    linarith only [i]

end Mathri.Special.BetaincReg.F64
