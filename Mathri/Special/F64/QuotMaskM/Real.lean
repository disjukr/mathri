/-
The quotient of `Mathri.Special.F64.qmF` on reals: the error of `qh + t`, and what errors in the
numerator and the denominator do to a quotient.
-/
module

public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.F64

/-- The error of `qh + t`, on reals: `a = N - qh·D + e1 - qh·e2`. -/
theorem qm_real {N e1 D e2 qh t : ℝ} (hD : D ≠ 0) (hN : N ≠ 0)
    (he1 : |e1| ≤ |N| / 2 ^ 45) (he2 : |e2| ≤ |D| / 2 ^ 45)
    (hq : |qh * D - N| ≤ |N| / 2 ^ 23)
    (ht : |t - (N + e1 - qh * (D + e2)) / D| ≤ |N / D| / 2 ^ 68) :
    |qh + t - (N + e1) / (D + e2)| ≤ |(N + e1) / (D + e2)| / 2 ^ 62 ∧
      |t| ≤ |qh| / 4 ∧ |(N + e1) / (D + e2)| / 2 ≤ |qh| ∧ |qh| ≤ 2 * |(N + e1) / (D + e2)| ∧
      |N / D| / 2 ≤ |(N + e1) / (D + e2)| ∧ |(N + e1) / (D + e2)| ≤ 2 * |N / D| := by
  have aD : 0 < |D| := abs_pos.2 hD
  have aN : 0 < |N| := abs_pos.2 hN
  have hDe : D + e2 ≠ 0 := by
    intro h
    have : e2 = -D := by linarith only [h]
    rw [this, abs_neg] at he2
    linarith only [he2, aD]
  set V := (N + e1) / (D + e2) with hV
  set W := N / D with hW
  have aW : 0 < |W| := abs_pos.2 (div_ne_zero hN hD)
  set α := e1 / N with hα
  set β := e2 / D with hβ
  set γ := (qh * D - N) / N with hγ
  have bα : |α| ≤ 1 / 2 ^ 45 := by
    rw [hα, abs_div, div_le_iff₀ aN]; linarith only [he1]
  have bβ : |β| ≤ 1 / 2 ^ 45 := by
    rw [hβ, abs_div, div_le_iff₀ aD]; linarith only [he2]
  have bγ : |γ| ≤ 1 / 2 ^ 23 := by
    rw [hγ, abs_div, div_le_iff₀ aN]; linarith only [hq]
  have h1β : 1 + β ≠ 0 := by
    intro h
    have : β = -1 := by linarith only [h]
    rw [this, abs_neg, abs_one] at bβ
    norm_num at bβ
  have eV : V = W * ((1 + α) / (1 + β)) := by
    rw [hV, hW, hα, hβ]; field_simp
  have eq : qh = W * (1 + γ) := by
    rw [hW, hγ]; field_simp; ring
  have er : (N + e1 - qh * (D + e2)) / D = W * (1 + α - (1 + γ) * (1 + β)) := by
    rw [eq, hW, hα, hβ]; field_simp
  have r1 : |(1 + α) / (1 + β) - 1| ≤ 1 / 2 ^ 43 := by
    have e : (1 + α) / (1 + β) - 1 = (α - β) / (1 + β) := by field_simp; ring
    have d : 1 / 2 ≤ |1 + β| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (-β)
      rw [abs_one, abs_neg, sub_neg_eq_add] at this
      have h2 : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 := by norm_num
      linarith only [this, bβ, h2]
    rw [e, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) d)]
    have := abs_sub α β
    have h3 := mul_le_mul_of_nonneg_left d (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 43)
    have h4 : (1 : ℝ) / 2 ^ 45 + 1 / 2 ^ 45 = 1 / 2 ^ 43 * (1 / 2) := by norm_num
    linarith only [this, bα, bβ, h3, h4]
  set ρ := (1 + α) / (1 + β) with hρ
  have bρ : |ρ| ≤ 2 ∧ 1 / 2 + 1 / 2 ^ 10 ≤ |ρ| := by
    have a := abs_le.1 r1
    have h2 : (1 : ℝ) / 2 ^ 43 ≤ 1 / 4 := by norm_num
    have p : 0 < ρ := by linarith only [a.1, h2]
    rw [abs_of_pos p]
    exact ⟨by linarith only [a.2, h2], by
      have h3 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 4 := by norm_num
      linarith only [a.1, h2, h3]⟩
  have Vlo : |W| / 2 ≤ |V| := by
    rw [eV, abs_mul]
    have := mul_le_mul_of_nonneg_left bρ.2 aW.le
    have h2 : 0 ≤ |W| * (1 / 2 ^ 10) := by positivity
    linarith only [this, h2]
  have Vhi : |V| ≤ 2 * |W| := by
    rw [eV, abs_mul]
    have := mul_le_mul_of_nonneg_left bρ.1 aW.le
    linarith only [this]
  have bg : |1 + γ| ≤ 1 + 1 / 2 ^ 23 ∧ 1 - 1 / 2 ^ 23 ≤ |1 + γ| := by
    have a := abs_le.1 bγ
    have h2 : (1 : ℝ) / 2 ^ 23 ≤ 1 / 4 := by norm_num
    rw [abs_of_pos (by linarith only [a.1, h2] : 0 < 1 + γ)]
    exact ⟨by linarith only [a.2], by linarith only [a.1]⟩
  have qlo : (1 - 1 / 2 ^ 23) * |W| ≤ |qh| := by
    rw [eq, abs_mul, mul_comm |W|]
    exact mul_le_mul_of_nonneg_right bg.2 aW.le
  have qhi : |qh| ≤ (1 + 1 / 2 ^ 23) * |W| := by
    rw [eq, abs_mul, mul_comm _ |W|]
    exact mul_le_mul_of_nonneg_left bg.1 aW.le
  have br : |1 + α - (1 + γ) * (1 + β)| ≤ 1 / 2 ^ 22 := by
    have e : 1 + α - (1 + γ) * (1 + β) = α - β - γ - γ * β := by ring
    have h1 := abs_sub (α - β - γ) (γ * β)
    have h2 := abs_sub (α - β) γ
    have h3 := abs_sub α β
    have h4 : |γ * β| ≤ 1 / 2 ^ 23 * (1 / 2 ^ 45) := by
      rw [abs_mul]; exact mul_le_mul bγ bβ (abs_nonneg _) (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 45 + 1 / 2 ^ 45 + 1 / 2 ^ 23 + 1 / 2 ^ 23 * (1 / 2 ^ 45) ≤ 1 / 2 ^ 22 := by
      norm_num
    rw [e]
    linarith only [h1, h2, h3, h4, h5, bα, bβ, bγ]
  have bt : |t| ≤ |W| / 2 ^ 21 := by
    have h1 := abs_sub_abs_le_abs_sub t ((N + e1 - qh * (D + e2)) / D)
    have h2 : |(N + e1 - qh * (D + e2)) / D| ≤ |W| * (1 / 2 ^ 22) := by
      rw [er, abs_mul]; exact mul_le_mul_of_nonneg_left br aW.le
    have h3 : |W| / 2 ^ 68 + |W| * (1 / 2 ^ 22) ≤ |W| / 2 ^ 21 := by
      have : (1 : ℝ) / 2 ^ 68 + 1 / 2 ^ 22 ≤ 1 / 2 ^ 21 := by norm_num
      have := mul_le_mul_of_nonneg_left this aW.le
      linarith only [this]
    linarith only [h1, h2, h3, ht]
  refine ⟨?_, ?_, ?_, ?_, Vlo, Vhi⟩
  · -- `qh + r = (N + e1 - qh·e2)/D`
    have e : qh + t - V = (t - (N + e1 - qh * (D + e2)) / D) + β * (V - qh) := by
      rw [hβ, hV]; field_simp; ring
    have h1 : |V - qh| ≤ |W| / 2 ^ 21 := by
      have e2' : V - qh = W * (ρ - (1 + γ)) := by rw [eV, eq]; ring
      have h2 : |ρ - (1 + γ)| ≤ 1 / 2 ^ 21 := by
        have h3 := abs_sub (ρ - 1) γ
        have e3 : ρ - (1 + γ) = ρ - 1 - γ := by ring
        have h4 : (1 : ℝ) / 2 ^ 43 + 1 / 2 ^ 23 ≤ 1 / 2 ^ 21 := by norm_num
        rw [e3]; linarith only [h3, r1, bγ, h4]
      rw [e2', abs_mul]
      exact (mul_le_mul_of_nonneg_left h2 aW.le).trans (le_of_eq (by ring))
    have h2 : |β * (V - qh)| ≤ 1 / 2 ^ 45 * (|W| / 2 ^ 21) := by
      rw [abs_mul]; exact mul_le_mul bβ h1 (abs_nonneg _) (by norm_num)
    have h3 := abs_add_le (t - (N + e1 - qh * (D + e2)) / D) (β * (V - qh))
    rw [e]
    have h4 : |W| / 2 ^ 68 + 1 / 2 ^ 45 * (|W| / 2 ^ 21) ≤ |W| / 2 / 2 ^ 62 := by
      have : (1 : ℝ) / 2 ^ 68 + 1 / 2 ^ 45 * (1 / 2 ^ 21) ≤ 1 / 2 / 2 ^ 62 := by norm_num
      have := mul_le_mul_of_nonneg_left this aW.le
      linarith only [this]
    have h5 : |W| / 2 / 2 ^ 62 ≤ |V| / 2 ^ 62 := by
      exact div_le_div_of_nonneg_right Vlo (by positivity)
    linarith only [h3, h2, ht, h4, h5]
  · have h1 : |W| / 2 ^ 21 ≤ (1 - 1 / 2 ^ 23) * |W| / 4 := by
      have : (1 : ℝ) / 2 ^ 21 ≤ (1 - 1 / 2 ^ 23) / 4 := by norm_num
      have := mul_le_mul_of_nonneg_left this aW.le
      linarith only [this]
    linarith only [bt, h1, qlo]
  · have h1 : (|W| * 2) / 2 ≤ (1 + 1 / 2 ^ 23) * |W| := by
      have : (1 : ℝ) ≤ 1 + 1 / 2 ^ 23 := by norm_num
      have := mul_le_mul_of_nonneg_right this aW.le
      linarith only [this]
    have a := abs_le.1 r1
    have h2 : |V| ≤ (1 + 1 / 2 ^ 43) * |W| := by
      rw [eV, abs_mul, mul_comm _ |W|]
      refine mul_le_mul_of_nonneg_left ?_ aW.le
      have h3 : (1 : ℝ) / 2 ^ 43 ≤ 1 := by norm_num
      rw [abs_of_nonneg (by linarith only [a.1, h3])]
      linarith only [a.2]
    have h4 : (1 + 1 / 2 ^ 43) * |W| / 2 ≤ (1 - 1 / 2 ^ 23) * |W| := by
      have : (1 + 1 / 2 ^ 43 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 23 := by norm_num
      have := mul_le_mul_of_nonneg_right this aW.le
      linarith only [this]
    linarith only [h2, h4, qlo]
  · have h1 : (1 + 1 / 2 ^ 23) * |W| ≤ 2 * ((1 - 1 / 2 ^ 43) * |W|) := by
      have : (1 + 1 / 2 ^ 23 : ℝ) ≤ 2 * (1 - 1 / 2 ^ 43) := by norm_num
      have := mul_le_mul_of_nonneg_right this aW.le
      linarith only [this]
    have a := abs_le.1 r1
    have h2 : (1 - 1 / 2 ^ 43) * |W| ≤ |V| := by
      rw [eV, abs_mul, mul_comm _ |W|]
      refine mul_le_mul_of_nonneg_left ?_ aW.le
      have h3 : (1 : ℝ) / 2 ^ 43 ≤ 1 := by norm_num
      rw [abs_of_nonneg (by linarith only [a.1, h3])]
      linarith only [a.1]
    linarith only [qhi, h1, h2]

/-- A quotient of two approximations. -/
theorem qm_quo {a b A B : ℝ} (hB : B ≠ 0) (ha : |a - A| ≤ |A| / 2 ^ 59) (hb : |b - B| ≤ |B| / 2 ^ 59) :
    |a / b - A / B| ≤ |A / B| / 2 ^ 57 := by
  have aB : 0 < |B| := abs_pos.2 hB
  have blo : |B| / 2 ≤ |b| := by
    have := abs_sub_abs_le_abs_sub B b
    rw [abs_sub_comm B] at this
    have h2 : |B| / 2 ^ 59 ≤ |B| / 2 := div_le_div_of_nonneg_left aB.le (by norm_num) (by norm_num)
    linarith only [this, hb, h2]
  have ab : 0 < |b| := lt_of_lt_of_le (by positivity) blo
  have hb0 : b ≠ 0 := abs_pos.1 ab
  have e : a / b - A / B = ((a - A) * B - A * (b - B)) / (b * B) := by field_simp; ring
  have h1 : |(a - A) * B - A * (b - B)| ≤ 2 * (|A| * |B|) / 2 ^ 59 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul_of_nonneg_right ha aB.le
    have h3 := mul_le_mul_of_nonneg_left hb (abs_nonneg A)
    have e2 : |A| / 2 ^ 59 * |B| + |A| * (|B| / 2 ^ 59) = 2 * (|A| * |B|) / 2 ^ 59 := by ring
    linarith only [h2, h3, e2]
  rw [e, abs_div, abs_mul, abs_div, div_le_iff₀ (mul_pos ab aB)]
  refine h1.trans ?_
  have h4 := mul_le_mul_of_nonneg_left blo (by positivity : (0 : ℝ) ≤ |A| / 2 ^ 57)
  have e3 : |A| / |B| / 2 ^ 57 * (|b| * |B|) = |A| / 2 ^ 57 * |b| := by field_simp
  have e4 : |A| / 2 ^ 57 * (|B| / 2) = |A| * |B| / 2 ^ 58 := by ring
  have e5 : 2 * (|A| * |B|) / 2 ^ 59 = |A| * |B| / 2 ^ 58 := by ring
  linarith only [h4, e3, e4, e5]

end Mathri.Special.F64
