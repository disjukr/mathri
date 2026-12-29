/-
The parameters `N = m/ν` (`|ν| > k`) and `N = ν` (elsewhere) of the binary64 `ellint_3`: the inequalities that its pairs need.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

set_option exponentiation.threshold 2000

/-- `k`, `ν`, and the numbers `m`, `ν'` used for `k²` and `ν`. -/
structure PRl (κ ν m ν' : ℝ) : Prop where
  k0 : 1 / 2 ^ 40 ≤ κ
  n0 : 1 / 2 ^ 80 ≤ |ν|
  n1 : |ν| ≤ 2 ^ 251
  k1 : (κ = 1 ∧ m = 1 - 1 / 2 ^ 201) ∨ (κ ≤ 1 - 1 / 2 ^ 53 ∧ m = κ ^ 2)
  v1 : (ν = 1 ∧ ν' = 1 - 1 / 2 ^ 200) ∨ ((ν ≤ 1 - 1 / 2 ^ 53 ∨ 1 + 1 / 2 ^ 52 ≤ ν) ∧ ν' = ν)
  v2 : |ν| < 1 → |ν| ≤ 1 - 1 / 2 ^ 53

variable {κ ν m ν' : ℝ}

theorem PRl.m_lo (h : PRl κ ν m ν') : 1 / 2 ^ 80 ≤ m := by
  rcases h.k1 with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e]; norm_num
  · rw [e]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) h.k0 2)

theorem PRl.m_hi (h : PRl κ ν m ν') : m ≤ 1 - 1 / 2 ^ 201 := by
  rcases h.k1 with ⟨-, e⟩ | ⟨a, e⟩
  · exact e.le
  · have := pow_le_pow_left₀ (le_trans (by positivity) h.k0) a 2
    rw [e]; norm_num at this ⊢; linarith only [this]

theorem PRl.v_lo (h : PRl κ ν m ν') : 1 / 2 ^ 81 ≤ |ν'| := by
  rcases h.v1 with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e, abs_of_pos (by norm_num)]; norm_num
  · rw [e]; exact le_trans (by norm_num) h.n0

theorem PRl.k_hi (h : PRl κ ν m ν') : κ ≤ 1 := by rcases h.k1 with ⟨e, -⟩ | ⟨e, -⟩ <;> [exact e.le; exact e.trans (by norm_num)]

/-- `N = ν`. -/
theorem PRl.near (h : PRl κ ν m ν') (h1 : -κ < ν) (h2 : ν ≤ κ) :
    ν' ≠ 0 ∧ ν' < 1 ∧ -1 ≤ ν' ∧ ν' ^ 2 ≤ m ∧ |ν'| ≤ 1 ∧ (ν ≠ 1 → 1 / 2 ^ 53 ≤ 1 - ν') := by
  have k0 := h.k0
  have k00 : 0 < κ := lt_of_lt_of_le (by positivity) k0
  have a := h.v_lo
  have k1 := h.k_hi
  have b : ν' < 1 ∧ -1 ≤ ν' ∧ (ν ≠ 1 → 1 / 2 ^ 53 ≤ 1 - ν') := by
    rcases h.v1 with ⟨e', e⟩ | ⟨g, e⟩
    · rw [e]; exact ⟨by norm_num, by norm_num, fun h => absurd e' h⟩
    · rw [e]
      rcases g with g | g
      · exact ⟨by linarith only [g, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)], by linarith only [h1, k1], fun _ => by linarith only [g]⟩
      · exfalso; linarith only [g, h2, k1, (by positivity : (0 : ℝ) < 1 / 2 ^ 52)]
  refine ⟨fun z => by rw [z, abs_zero] at a; exact absurd a (by norm_num), b.1, b.2.1, ?_, abs_le.2 ⟨b.2.1, b.1.le⟩, b.2.2⟩
  rcases h.v1 with ⟨e', e⟩ | ⟨g, e⟩
  · rcases h.k1 with ⟨-, f⟩ | ⟨f, -⟩
    · rw [e, f]; norm_num
    · exfalso; rw [e'] at h2; linarith only [f, h2, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
  · rw [e]
    rcases h.k1 with ⟨c, f⟩ | ⟨-, f⟩
    · have q : |ν| < 1 := by
        rw [abs_lt]; refine ⟨by linarith only [h1, c], ?_⟩
        rcases g with g | g
        · linarith only [g, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
        · linarith only [g, h2, k1, (by positivity : (0 : ℝ) < 1 / 2 ^ 52)]
      have := pow_le_pow_left₀ (abs_nonneg ν) (h.v2 q) 2
      rw [f, ← sq_abs]; norm_num at this ⊢; linarith only [this]
    · rw [f, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨h1.le, h2⟩) 2

/-- `m ≤ ν'²` and `1 - m/ν'` away from 0. -/
theorem PRl.far_sq (h : PRl κ ν m ν') (h1 : ν ≤ -κ ∨ κ < ν) : m ≤ ν' ^ 2 ∧ 1 / 2 ^ 53 ≤ 1 - m / ν' ∧ (2 ≤ |ν'| → 1 / 2 ≤ 1 - m / ν') := by
  have k0 := h.k0
  have k00 : 0 < κ := lt_of_lt_of_le (by positivity) k0
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) h.m_lo
  have m1 := h.m_hi
  have neg : ν' < 0 → 1 ≤ 1 - m / ν' := fun z => by linarith only [div_neg_of_pos_of_neg m0 z]
  have e53 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have e52 : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  have big : 2 ≤ |ν'| → 1 / 2 ≤ 1 - m / ν' := fun g => by
    rcases le_or_gt 0 ν' with p | p
    · rw [abs_of_nonneg p] at g
      have : m / ν' ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith only [g])]; linarith only [g, m1, (by positivity : (0 : ℝ) < 1 / 2 ^ 201)]
      linarith only [this]
    · linarith only [neg p]
  rcases h.k1 with ⟨c, f⟩ | ⟨c, f⟩
  · -- `k = 1`
    rcases h.v1 with ⟨e', -⟩ | ⟨g, e⟩
    · exfalso; rcases h1 with h1 | h1 <;> linarith only [e', h1, c]
    rw [e] at neg big ⊢
    rw [c] at h1
    rcases h1 with h1 | h1
    · have := pow_le_pow_left₀ (by norm_num) (show (1 : ℝ) ≤ -ν by linarith only [h1]) 2
      exact ⟨by rw [neg_sq, one_pow] at this; linarith only [this, m1, (by positivity : (0 : ℝ) < 1 / 2 ^ 201)],
        by have := neg (by linarith only [h1]); norm_num at this ⊢; linarith only [this], big⟩
    · have g : 1 + 1 / 2 ^ 52 ≤ ν := by
        rcases g with g | g
        · linarith only [g, h1, e53]
        · exact g
      have := pow_le_pow_left₀ (by norm_num) h1.le 2
      refine ⟨by rw [one_pow] at this; linarith only [this, m1, (by positivity : (0 : ℝ) < 1 / 2 ^ 201)], ?_, big⟩
      have : m / ν ≤ 1 - 1 / 2 ^ 53 := by
        rw [div_le_iff₀ (by linarith only [h1])]
        have := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num)
        norm_num at this m1 ⊢; linarith only [this, m1]
      linarith only [this]
  · have a : ν' ≤ -κ ∨ κ ≤ ν' := by
      rcases h.v1 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · right; norm_num at c ⊢; linarith only [c]
      · exact h1.imp_right le_of_lt
    rcases a with a | a
    · have := pow_le_pow_left₀ k00.le (show κ ≤ -ν' by linarith only [a]) 2
      rw [neg_sq] at this
      exact ⟨by rw [f]; exact this, by have := neg (by linarith only [a, k00]); norm_num at this ⊢; linarith only [this], big⟩
    · refine ⟨by rw [f]; exact pow_le_pow_left₀ k00.le a 2, ?_, big⟩
      have : m / ν' ≤ κ := by rw [div_le_iff₀ (by linarith only [a, k00]), f, sq]; exact mul_le_mul_of_nonneg_left a k00.le
      linarith only [this, c]

/-- `N = m/ν`. -/
theorem PRl.far (h : PRl κ ν m ν') (h1 : ν ≤ -κ ∨ κ < ν) :
    ν' ≠ 0 ∧ m / ν' ≠ 0 ∧ m / ν' < 1 ∧ -1 ≤ m / ν' ∧ (m / ν') ^ 2 ≤ m ∧ 1 / 2 ^ 331 ≤ |m / ν'| ∧ |m / ν'| ≤ 1 ∧ 1 / 2 ^ 53 ≤ 1 - m / ν' ∧
      1 / 2 ^ 414 ≤ |m / ν' * (1 - m / ν') * (m / ν' - m)| ∧ m / ν' - m = m / ν' * (1 - ν') := by
  have a := h.v_lo
  have m0 := h.m_lo
  have mp : 0 < m := lt_of_lt_of_le (by positivity) m0
  have m1 := h.m_hi
  have n0 : ν' ≠ 0 := fun z => by rw [z, abs_zero] at a; exact absurd a (by norm_num)
  have ap := abs_pos.2 n0
  obtain ⟨sq1, g1, g2⟩ := h.far_sq h1
  have hi : |ν'| ≤ 2 ^ 251 := by
    rcases h.v1 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [abs_of_pos (by norm_num)]; norm_num
    · exact h.n1
  have Nsq : (m / ν') ^ 2 ≤ m := by
    rw [div_pow, div_le_iff₀ (by positivity), sq]; exact mul_le_mul_of_nonneg_left sq1 mp.le
  have N1 : |m / ν'| ≤ 1 := by
    rw [← sq_abs] at Nsq
    have m1' : m ≤ 1 := m1.trans (by norm_num)
    exact (sq_le_one_iff₀ (abs_nonneg _)).1 (Nsq.trans m1')
  have aN : |m / ν'| = m / |ν'| := by rw [abs_div, abs_of_pos mp]
  have Nl : 1 / 2 ^ 331 ≤ |m / ν'| := by
    rw [aN, le_div_iff₀ ap]
    have := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 1 / 2 ^ 331 by positivity)
    exact this.trans (le_trans (by norm_num) m0)
  have eD : m / ν' - m = m / ν' * (1 - ν') := by field_simp
  refine ⟨n0, div_ne_zero mp.ne' n0, by linarith only [g1, (by positivity : (0 : ℝ) < 1 / 2 ^ 53)], (abs_le.1 N1).1, Nsq, Nl, N1, g1, ?_, eD⟩
  have g0 : 0 < 1 - m / ν' := lt_of_lt_of_le (by positivity) g1
  rw [eD, abs_mul, abs_mul, abs_mul, abs_of_pos g0, show |m / ν'| * (1 - m / ν') * (|m / ν'| * |1 - ν'|) = |m / ν'| * |m / ν'| * |1 - ν'| * (1 - m / ν') by ring]
  rcases le_or_gt 2 |ν'| with t | t
  · have q : |ν'| / 2 ≤ |1 - ν'| := by
      have := abs_sub_abs_le_abs_sub ν' 1
      rw [abs_one, abs_sub_comm] at this; linarith only [this, t]
    have r : m * m / (2 * |ν'|) ≤ |m / ν'| * |m / ν'| * |1 - ν'| := by
      have := mul_le_mul_of_nonneg_left q (show 0 ≤ |m / ν'| * |m / ν'| by positivity)
      refine le_trans (le_of_eq ?_) this
      rw [aN]; field_simp
    have r2 : 1 / 2 ^ 412 ≤ m * m / (2 * |ν'|) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul m0 m0 (by positivity) mp.le
      have := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 1 / 2 ^ 412 * 2 by positivity)
      norm_num at *; linarith
    have := mul_le_mul (r2.trans r) (g2 t) (by norm_num) (by positivity)
    exact le_trans (by norm_num) this
  · rcases h.v1 with ⟨-, e⟩ | ⟨g, e⟩
    · have v1 : |ν'| ≤ 1 := by rw [e, abs_of_pos (by norm_num)]; norm_num
      have n : 1 / 2 ^ 80 ≤ |m / ν'| := by
        rw [aN, le_div_iff₀ ap]
        have := mul_le_mul_of_nonneg_left v1 (show (0 : ℝ) ≤ 1 / 2 ^ 80 by positivity)
        linarith only [this, m0]
      have w : 1 / 2 ^ 200 ≤ |1 - ν'| := by rw [e, abs_of_pos (by norm_num)]; norm_num
      have := mul_le_mul (mul_le_mul (mul_le_mul n n (by positivity) (abs_nonneg _)) w (by positivity) (by positivity)) g1 (by positivity) (by positivity)
      exact le_trans (by norm_num) this
    · have n : 1 / 2 ^ 81 ≤ |m / ν'| := by
        rw [aN, le_div_iff₀ ap]
        have := mul_le_mul_of_nonneg_left t.le (show (0 : ℝ) ≤ 1 / 2 ^ 81 by positivity)
        norm_num at this m0 ⊢; linarith only [this, m0]
      have w : 1 / 2 ^ 53 ≤ |1 - ν'| := by
        rw [e]
        rcases g with g | g
        · exact le_trans (by linarith only [g]) (le_abs_self _)
        · refine le_trans ?_ (neg_le_abs _); norm_num at g ⊢; linarith only [g]
      have := mul_le_mul (mul_le_mul (mul_le_mul n n (by positivity) (abs_nonneg _)) w (by positivity) (by positivity)) g1 (by positivity) (by positivity)
      exact le_trans (by norm_num) this

end Mathri.Special.Ellint3.F64
