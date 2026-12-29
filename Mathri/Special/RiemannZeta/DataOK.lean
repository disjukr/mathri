/-
How the kernel checks the data of the Euler–Maclaurin formula: the logarithms by FloatLib's enclosures
(`logOK_spec`), the `B_j/j!` against FloatLib's table of Bernoulli numbers (`betaOK_spec`).
-/
module

public import Mathri.Special.RiemannZeta.Cell
public import FloatLib.Numerics.Enclosure.Special.Bernoulli
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

@[expose] public section

namespace Mathri.Special.RiemannZeta

open FloatLib.Numerics
open scoped Nat

/-- The word `L` of `log n`: `0 ≤ 2^K·log n - L ≤ 1`. -/
def logOK1 (K n : ℕ) (L : ℤ) : Bool :=
  let I := Enclosure.BinaryGrid.log n (K + 20) (K + 20)
  decide ((L : ℚ) ≤ 2 ^ K * I.lo) && decide (2 ^ K * I.hi ≤ L + 1) && decide (I.hi ≤ 3)

def logOK (E : EmData) (M : ℕ) : Bool :=
  (List.range M).all fun i => logOK1 E.bits (i + 1) (E.logs.getD (i + 1) 0)

/-- `a/b = B_i/i!` for `(a, b)` along the list, with `f = (i - 1)!`. -/
def betaGo : List (ℤ × ℕ) → List ℚ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | _ :: _, [], _, _ => false
  | (a, b) :: l, q :: t, i, f => decide (0 < b) && decide (a * (f * i * q.den : ℕ) = q.num * b) &&
      betaGo l t (i + 1) (f * i)

def betaOK (E : EmData) : Bool := betaGo E.betas ((bernoulliTable (E.betas.length + 2)).drop 2) 2 1

theorem betaGo_spec : ∀ (l : List (ℤ × ℕ)) (t : List ℚ) (i : ℕ), betaGo l t (i + 1) i ! = true →
    ∀ j < l.length, 0 < (l.getD j (0, 1)).2 ∧
      ((l.getD j (0, 1)).1 : ℝ) / (l.getD j (0, 1)).2 = ((t.getD j 0 : ℚ) : ℝ) / (i + 1 + j)!
  | [], _, _, _, j, hj => by simp at hj
  | _ :: _, [], _, h, _, _ => by simp [betaGo] at h
  | (a, b) :: l, q :: t, i, h, j, hj => by
    simp only [betaGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e : i ! * (i + 1) = (i + 1)! := by rw [Nat.factorial_succ, mul_comm]
    rcases j with _ | j
    · refine ⟨by simpa using h1, ?_⟩
      simp only [List.getD_cons_zero, add_zero]
      have hb : (b : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
      have hf : (((i + 1)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
      have hqd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      rw [e] at h2
      have h2' : (a : ℝ) * ((i + 1)! * q.den) = q.num * b := by exact_mod_cast h2
      rw [hq, div_div, div_eq_div_iff hb (mul_ne_zero hqd hf)]; linarith only [h2']
    · rw [e] at h3
      have := betaGo_spec l t (i + 1) h3 j (by simpa using hj)
      simpa [show i + 1 + (j + 1) = i + 1 + 1 + j by ring] using this

theorem EmData.ok_of {E : EmData} {M : ℕ} (h1 : logOK E M = true) (h2 : betaOK E = true) : E.Ok M where
  log n hn hM := by
    have h := List.all_eq_true.1 h1 (n - 1) (List.mem_range.2 (by omega))
    rw [Nat.sub_add_cancel hn] at h
    simp only [logOK1, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨a1, a2⟩, -⟩ := h
    have hc := Enclosure.BinaryGrid.contains_log (n : ℚ) (E.bits + 20) (E.bits + 20) (by exact_mod_cast hn)
    have b1 : ((E.logs.getD n 0 : ℤ) : ℝ) ≤ 2 ^ E.bits * ((Enclosure.BinaryGrid.log n (E.bits + 20) (E.bits + 20)).lo : ℚ) := by
      exact_mod_cast a1
    have b2 : (2 : ℝ) ^ E.bits * ((Enclosure.BinaryGrid.log n (E.bits + 20) (E.bits + 20)).hi : ℚ) ≤ (E.logs.getD n 0 : ℤ) + 1 := by
      exact_mod_cast a2
    have hp : (0 : ℝ) ≤ 2 ^ E.bits := by positivity
    have c1 := mul_le_mul_of_nonneg_left hc.1 hp
    have c2 := mul_le_mul_of_nonneg_left hc.2 hp
    push_cast at c1 c2
    exact ⟨by linarith only [b1, c1], by linarith only [b2, c2]⟩
  log_le n hn hM := by
    have h := List.all_eq_true.1 h1 (n - 1) (List.mem_range.2 (by omega))
    rw [Nat.sub_add_cancel hn] at h
    simp only [logOK1, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc := (Enclosure.BinaryGrid.contains_log (n : ℚ) (E.bits + 20) (E.bits + 20) (by exact_mod_cast hn)).2
    push_cast at hc
    have a3 : (((Enclosure.BinaryGrid.log n (E.bits + 20) (E.bits + 20)).hi : ℚ) : ℝ) ≤ 3 := by exact_mod_cast h.2
    exact hc.trans a3
  beta j hj := by
    have h := betaGo_spec E.betas _ 1 h2 j hj
    refine ⟨h.1, h.2.trans ?_⟩
    have e : ((bernoulliTable (E.betas.length + 2)).drop 2).getD j 0 = bernoulli (j + 2) := by
      have h3 := getD_bernoulliTable (n := E.betas.length + 2) (j := j + 2) (by omega)
      rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), ← h3]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm 2 j]
    rw [e, show 1 + 1 + j = j + 2 by ring]

end Mathri.Special.RiemannZeta
