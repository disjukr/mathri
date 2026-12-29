/-
`Budget` (`Mathri.Special.GammaInc.Tem`) for the cells of Temme's form: `a ≤ A` with any `A ≤ 16` (`budget_mid`, `budget_far`) and `a ≥ 16`
(`large_mid`, `large_far`), each for `x ≤ 3.01a` and from there to `4a`.
-/
module

public import Mathri.Special.GammaInc.Tem
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Set FloatLib.Numerics

private theorem mono0 {g g' : ℝ → ℝ} {l : ℝ} (hl : 1 ≤ l) (hd : ∀ y, 1 ≤ y → HasDerivAt g (g' y) y) (h1 : g 1 = 0) (hp : ∀ y, 1 ≤ y → 0 ≤ g' y) : 0 ≤ g l := by
  have m : MonotoneOn g (Icc 1 l) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 l) (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy).1).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y (interior_subset hy).1).deriv]; exact hp y (interior_subset hy).1
  have := m ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
  rwa [h1] at this

private theorem sq_der (y : ℝ) : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (y - 1)) y := by
  refine (((hasDerivAt_id y).sub_const 1).pow 2).congr_deriv ?_; simp

/-- `3(l - 1)²/(4l + 2) ≤ φ(l)`. -/
theorem phi_ge {l : ℝ} (hl : 1 ≤ l) : 3 * (l - 1) ^ 2 / (4 * l + 2) ≤ phi l := by
  have p1 : phi 1 = 0 := by unfold phi; rw [Real.log_one]; ring
  have h := mono0 (g := fun y => phi y - 3 * (y - 1) ^ 2 / (4 * y + 2))
    (g' := fun y => (y - 1) / y - (3 * (2 * (y - 1)) * (4 * y + 2) - 3 * (y - 1) ^ 2 * 4) / (4 * y + 2) ^ 2) hl (fun y hy => by
      have y0 : 0 < y := by linarith only [hy]
      have b : HasDerivAt (fun y : ℝ => 4 * y + 2) 4 y := by simpa using ((hasDerivAt_id y).const_mul 4).add_const 2
      exact (hasDerivAt_phi y0).sub (((sq_der y).const_mul 3).div b (by positivity))) (by simp [p1]) (fun y hy => by
      have y0 : 0 < y := by linarith only [hy]
      have h0 : 0 ≤ y - 1 := by linarith only [hy]
      have e : (y - 1) / y - (3 * (2 * (y - 1)) * (4 * y + 2) - 3 * (y - 1) ^ 2 * 4) / (4 * y + 2) ^ 2 = 4 * (y - 1) ^ 3 / (y * (4 * y + 2) ^ 2) := by
        field_simp; ring
      rw [e]; positivity)
  linarith only [h]

/-- `φ(l) ≤ (l - 1)²/(l + 1)`. -/
theorem phi_le {l : ℝ} (hl : 1 ≤ l) : phi l ≤ (l - 1) ^ 2 / (l + 1) := by
  have p1 : phi 1 = 0 := by unfold phi; rw [Real.log_one]; ring
  have h := mono0 (g := fun y => (y - 1) ^ 2 / (y + 1) - phi y) (g' := fun y => (2 * (y - 1) * (y + 1) - (y - 1) ^ 2 * 1) / (y + 1) ^ 2 - (y - 1) / y) hl
    (fun y hy => by
      have y0 : 0 < y := by linarith only [hy]
      exact ((sq_der y).div ((hasDerivAt_id y).add_const 1) (by simp only [id]; linarith only [y0])).sub (hasDerivAt_phi y0)) (by simp [p1]) (fun y hy => by
      have y0 : 0 < y := by linarith only [hy]
      have h0 : 0 ≤ y - 1 := by linarith only [hy]
      have e : (2 * (y - 1) * (y + 1) - (y - 1) ^ 2 * 1) / (y + 1) ^ 2 - (y - 1) / y = (y - 1) ^ 2 / (y * (y + 1) ^ 2) := by field_simp; ring
      rw [e]; positivity)
  linarith only [h]

private theorem phi_mid {l : ℝ} (hl : 1 ≤ l) (h : l ≤ 301 / 100) : phi l ≤ 101 / 100 := by
  refine (phi_le hl).trans ((div_le_iff₀ (by linarith only [hl])).2 ?_)
  have := mul_nonneg (by linarith only [hl] : 0 ≤ l - 1) (by linarith only [h] : 0 ≤ 301 / 100 - l); linarith only [this, h, hl]

private theorem phi_far {l : ℝ} (hl : 1 ≤ l) (h : l ≤ 4) : phi l ≤ 9 / 5 := by
  refine (phi_le hl).trans ((div_le_iff₀ (by linarith only [hl])).2 ?_)
  have := mul_nonneg (by linarith only [hl] : 0 ≤ l - 1) (by linarith only [h] : 0 ≤ 4 - l); linarith only [this, h, hl]

theorem budget_mid {a l U η A M : ℝ} (a1 : 1 ≤ a) (hA : a ≤ A) (l1 : 1 ≤ l) (l2 : l ≤ 301 / 100) (hU : U ≤ M) (hM : M ≤ 18 / 100) 
    (h : 107 / 100 * (1 + M * (87601 / 10000)) + (η + 1 / 10000) * (87601 / 10000) + 1 / 1000 + A * (101 / 100) * (33 / 16384) + 52 / 100 ≤ 6999 / 1000) : Budget a l U η := by
  refine ⟨M, 106 / 100, 87591 / 10000, _, hU, hM, .inl rfl, by norm_num, by norm_num, ?_, le_rfl, ?_⟩
  · refine (g_le a1 l1).1.trans (mul_le_mul_of_nonneg_right (by linarith only [l2]) (mul_pos (Real.exp_pos _) (igammac_pos (by linarith only [a1]) (by positivity))).le)
  · have := mul_le_mul hA (phi_mid l1 l2) (phi_nonneg (by linarith only [l1])) (by linarith only [a1, hA]); linarith only [this, h]

theorem budget_far {a l U η A M : ℝ} (a1 : 1 ≤ a) (hA : a ≤ A) (l1 : 301 / 100 ≤ l) (l2 : l ≤ 4) (hU : U ≤ M) (hM : M ≤ 18 / 100)
    (h : 94 / 100 * (1 + M * (11641 / 1000)) + (η + 1 / 10000) * (11641 / 1000) + 1 / 1000 + A * (9 / 5) * (33 / 16384) + 52 / 100 ≤ 6999 / 1000) : Budget a l U η := by
  have l0 : 1 ≤ l := by linarith only [l1]
  refine ⟨M, 93 / 100, 1164 / 100, _, hU, hM, .inr (.inl ⟨rfl, ?_⟩), by norm_num, by norm_num, ?_, by norm_num; exact le_rfl, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    have k : 85 / 100 ≤ phi l := by
      refine le_trans ((le_div_iff₀ (by linarith only [l1])).2 ?_) (phi_ge l0)
      have := mul_nonneg (by linarith only [l1] : 0 ≤ l - 301 / 100) (by linarith only [l1] : 0 ≤ l - 12 / 100); linarith only [this, l2]
    have := mul_le_mul a1 k (by norm_num) (by linarith only [a1]); linarith only [this]
  · refine (g_le a1 l0).1.trans (mul_le_mul_of_nonneg_right (by linarith only [l2]) (mul_pos (Real.exp_pos _) (igammac_pos (by linarith only [a1]) (by positivity))).le)
  · have := mul_le_mul hA (phi_far l0 l2) (phi_nonneg (by linarith only [l0])) (by linarith only [a1, hA]); linarith only [this, h]

/-- `budget_far` from `a = 4` on. -/
theorem budget_far4 {a l U η A M : ℝ} (a1 : 4 ≤ a) (hA : a ≤ A) (l1 : 301 / 100 ≤ l) (l2 : l ≤ 4) (hU : U ≤ M) (hM : M ≤ 18 / 100)
    (h : 94 / 100 * (1 + M * (9301 / 1000)) + (η + 1 / 10000) * (9301 / 1000) + 1 / 1000 + A * (9 / 5) * (33 / 16384) + 52 / 100 ≤ 6999 / 1000) : Budget a l U η := by
  have l0 : 1 ≤ l := by linarith only [l1]
  refine ⟨M, 93 / 100, 93 / 10, _, hU, hM, .inr (.inl ⟨rfl, ?_⟩), by norm_num, by norm_num, g_le4 a1 l0 l2, by norm_num; exact le_rfl, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    have k : 85 / 100 ≤ phi l := by
      refine le_trans ((le_div_iff₀ (by linarith only [l1])).2 ?_) (phi_ge l0)
      have := mul_nonneg (by linarith only [l1] : 0 ≤ l - 301 / 100) (by linarith only [l1] : 0 ≤ l - 12 / 100); linarith only [this, l2]
    have := mul_le_mul a1 k (by norm_num) (by linarith only [a1]); linarith only [this]
  · have := mul_le_mul hA (phi_far l0 l2) (phi_nonneg (by linarith only [l0])) (by linarith only [a1, hA]); linarith only [this, h]

private theorem large {a l U η c : ℝ} (a1 : 16 ≤ a) (l1 : 1 ≤ l) (hW : a * phi l ≤ 746) (hU : U ≤ 1784 / 10000) (c1 : 1 ≤ c) (c2 : c ≤ 86 / 10)
    (hc : 1 / √a ≤ c * gQ a l) (h1 : 107 / 100 * (1 + 1784 / 10000 * (c + 1 / 1000)) + (η + 1 / 10000) * (c + 1 / 1000) ≤ 6444 / 1000)
    (h2 : 81 / 100 * (1 + 1784 / 10000 * (c + 1 / 1000)) + (η + 1 / 10000) * (c + 1 / 1000) ≤ 4975 / 1000) : Budget a l U η := by
  have W0 : 0 ≤ a * phi l := mul_nonneg (by linarith only [a1]) (phi_nonneg (by linarith only [l1]))
  rcases le_or_gt 4 √(a * phi l) with h | h
  · exact ⟨1784 / 10000, 80 / 100, c, 4976 / 1000, hU, by norm_num, .inr (.inr ⟨rfl, h⟩), c1, by linarith only [c2], hc, by linarith only [h2], by linarith only [hW]⟩
  · have W2 : a * phi l ≤ 16 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.le 2; rw [Real.sq_sqrt W0] at this; linarith only [this]
    exact ⟨1784 / 10000, 106 / 100, c, 6445 / 1000, hU, by norm_num, .inl rfl, c1, by linarith only [c2], hc, by linarith only [h1], by linarith only [W2]⟩

theorem large_mid {a l U η : ℝ} (a1 : 16 ≤ a) (l1 : 1 ≤ l) (l2 : l ≤ 301 / 100) (hW : a * phi l ≤ 746) (hU : U ≤ 1784 / 10000) (h : η ≤ 47 / 100) : Budget a l U η := by
  refine large (c := 672 / 100) a1 l1 hW hU (by norm_num) (by norm_num) ?_ (by linarith only [h]) (by linarith only [h])
  exact ((g_le (by linarith only [a1]) l1).2 a1).1.trans (mul_le_mul_of_nonneg_right (by linarith only [l2])
    (mul_pos (Real.exp_pos _) (igammac_pos (by linarith only [a1]) (by have : 0 < a := by linarith only [a1]
                                                                       positivity))).le)

theorem large_far {a l U η : ℝ} (a1 : 16 ≤ a) (l1 : 1 ≤ l) (l2 : l ≤ 4) (hW : a * phi l ≤ 746) (hU : U ≤ 1784 / 10000) (h : η ≤ 339 / 1000) : Budget a l U η :=
  large (c := 86 / 10) a1 l1 hW hU (by norm_num) le_rfl (((g_le (by linarith only [a1]) l1).2 a1).2 l2) (by linarith only [h]) (by linarith only [h])

end Mathri.Special.GammaInc
