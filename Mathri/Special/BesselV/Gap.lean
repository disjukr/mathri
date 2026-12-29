/-
`e^(±E)` where `E = R - a·log((h + R)/x)` cancels, with the exponent `D = ±E` known as `t + b` with an error of at most
`(5.1·R + 2.2·a + 4.1·|D|)/2^53`, `b` what the program takes off it for `R > 2^54`, about `2^-50·R`, and kept to `±300`.

Up to `R = 2^54` the relative error `|e^d - 1|` is at most `2^-31·R`, which the condition of the functions (about `R`) allows. Beyond, `e^d`
could be too large without `b`; with it `d ≤ 0`, and `|e^d - 1| ≤ |d|` holds for every `R` (`exp_gap`). No statement about the ratios of
floats near the root `t₀ = 1.50887956…` of `√(1 + t²) = t·asinh t` is needed. Beyond `±300` both exponents are (`clamp_gap`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselV

private theorem exp_neg {d : ℝ} (h : d ≤ 0) : |Real.exp d - 1| ≤ -d := by
  rw [abs_of_nonpos (by linarith only [Real.exp_le_one_iff.2 h])]
  linarith only [Real.add_one_le_exp d]

theorem exp_gap {d R : ℝ} (h : (R ≤ 101 / 100 * 2 ^ 54 ∧ |d| ≤ 15 / 2 / 2 ^ 53 * R) ∨ (-(17 / 2 ^ 53 * R) ≤ d ∧ d ≤ 0)) (h0 : 0 ≤ R) :
    |Real.exp d - 1| ≤ 1 / 2 ^ 31 * R := by
  rcases h with ⟨h, hd⟩ | ⟨d1, d0⟩
  · rcases le_total d 0 with d0 | d0
    · rw [abs_of_nonpos d0] at hd
      refine (exp_neg d0).trans ?_
      linarith only [hd, h0]
    · rw [abs_of_nonneg d0] at hd
      have d16 : d ≤ 16 := by linarith only [hd, h]
      -- the chord of `e^d` over `[0, 16]`
      have c := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 16) (by linarith only [d16] : 0 ≤ 1 - d / 16) (by positivity : 0 ≤ d / 16) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at c
      rw [show d / 16 * 16 = d by ring] at c
      have e16 : Real.exp 16 ≤ 8920000 := by
        have e : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
        rw [e]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.7183)) 16).trans (by norm_num)
      rw [abs_of_nonneg (by linarith only [Real.add_one_le_exp d, d0])]
      have m := mul_le_mul_of_nonneg_left e16 d0
      linarith only [c, m, hd, d0]
  · refine (exp_neg d0).trans ?_
    linarith only [d1, h0]

/-- The relative error of `e^D`. -/
noncomputable def gapE (R a : ℝ) : ℝ := if R ≤ 2 ^ 30 then (512 / 100 * R + 221 / 100 * a + 1400) / 2 ^ 53 else 1 / 2 ^ 31 * R

private theorem near {R a d : ℝ} (a0 : 0 ≤ a) (aR : a ≤ R) (h : (R ≤ 101 / 100 * 2 ^ 54 ∧ |d| ≤ (511 / 100 * R + 22 / 10 * a + 1300) / 2 ^ 53) ∨
    (99 / 100 * 2 ^ 54 ≤ R ∧ -(17 / 2 ^ 53 * R) ≤ d ∧ d ≤ 0)) : |Real.exp d - 1| ≤ gapE R a := by
  have R0 := a0.trans aR
  unfold gapE
  split_ifs with hR
  · obtain ⟨-, h⟩ := h.resolve_right fun h => by linarith only [h.1, hR]
    have d1 : |d| ≤ 1 / 2 ^ 19 := by linarith only [h, hR, aR]
    have e := Real.abs_exp_sub_one_sub_id_le (x := d) (d1.trans (by norm_num))
    have t := abs_add_le (Real.exp d - 1 - d) d
    rw [show Real.exp d - 1 - d + d = Real.exp d - 1 by ring] at t
    have s : d ^ 2 ≤ 1 / 2 ^ 19 * |d| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right d1 (abs_nonneg d)
    linarith only [t, e, s, h, a0, R0]
  · have hR := not_le.1 hR
    refine exp_gap (h.imp (fun h => ⟨h.1, h.2.trans ?_⟩) fun h => h.2) R0
    linarith only [aR, hR]

theorem clamp_gap {R a D t b : ℝ} (a0 : 0 ≤ a) (aR : a ≤ R)
    (h : |t + b - D| ≤ (51 / 10 * R + 22 / 10 * a + 41 / 10 * |D|) / 2 ^ 53)
    (hb : (b = 0 ∧ R ≤ 101 / 100 * 2 ^ 54) ∨ (99 / 100 * 2 ^ 54 ≤ R ∧ 799 / 100 / 2 ^ 53 * R ≤ b ∧ b ≤ 801 / 100 / 2 ^ 53 * R)) :
    |Real.exp (max (min t 300) (-300)) - Real.exp D| ≤ gapE R a * Real.exp D ∨ (300 ≤ D ∧ max (min t 300) (-300) = 300) ∨
      (D ≤ -300 ∧ max (min t 300) (-300) = -300) := by
  have R0 := a0.trans aR
  have fin : ∀ w, |Real.exp (w - D) - 1| ≤ gapE R a → |Real.exp w - Real.exp D| ≤ gapE R a * Real.exp D := fun w hw => by
    have e : Real.exp w - Real.exp D = (Real.exp (w - D) - 1) * Real.exp D := by rw [Real.exp_sub]; field_simp [(Real.exp_pos D).ne']
    rw [e, abs_mul, abs_of_pos (Real.exp_pos D)]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos D).le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have b0 : 0 ≤ b := hb.elim (fun h => h.1.ge) fun h => le_trans (by positivity) h.2.1
  by_cases small : |D| ≤ 300 ∨ |t| ≤ 300
  · -- `d` is between 0 and `t - D`
    have D1 : 41 / 10 * |D| ≤ 1290 + 1 / 1000 * R := by
      rcases small with hs | hs
      · linarith only [hs, R0]
      · have t1 := abs_sub_abs_le_abs_sub D (t + b)
        have t2 := abs_add_le t b
        rw [abs_sub_comm] at t1
        rw [abs_of_nonneg b0] at t2
        have : b ≤ 801 / 100 / 2 ^ 53 * R := hb.elim (fun h => h.1.trans_le (by positivity)) fun h => h.2.2
        linarith only [t1, t2, this, h, hs, aR, R0]
    have hw : (0 ≤ max (min t 300) (-300) - D ∧ max (min t 300) (-300) - D ≤ t - D) ∨
        (t - D ≤ max (min t 300) (-300) - D ∧ max (min t 300) (-300) - D ≤ 0) := by
      rcases small with hs | hs
      · obtain ⟨s1, s2⟩ := abs_le.1 hs
        rcases le_total t 300 with c | c
        · rw [min_eq_left c]
          rcases le_total (-300) t with c' | c'
          · rw [max_eq_left c']
            rcases le_total t D with e | e
            · exact .inr ⟨le_rfl, by linarith only [e]⟩
            · exact .inl ⟨by linarith only [e], le_rfl⟩
          · rw [max_eq_right c']; exact .inr ⟨by linarith only [c'], by linarith only [s1]⟩
        · rw [min_eq_right c, max_eq_left (by norm_num)]; exact .inl ⟨by linarith only [s2], by linarith only [c]⟩
      · obtain ⟨s1, s2⟩ := abs_le.1 hs
        rw [min_eq_left s2, max_eq_left s1]
        rcases le_total t D with e | e
        · exact .inr ⟨le_rfl, by linarith only [e]⟩
        · exact .inl ⟨by linarith only [e], le_rfl⟩
    refine .inl (fin _ (near a0 aR ?_))
    generalize max (min t 300) (-300) - D = d at *
    refine hb.imp (fun ⟨e, hR⟩ => ⟨hR, ?_⟩) fun ⟨hR, b1, b2⟩ => ⟨hR, ?_⟩
    · rw [e] at h1 h2
      rw [abs_le]
      rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;> constructor <;> linarith only [w1, w2, h1, h2, D1, R0, a0]
    · have k : t - D ≤ 0 := by linarith only [h2, D1, b1, aR, hR]
      rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;> constructor <;> linarith only [w1, w2, h1, D1, b2, k, hR, aR]
  · rw [not_or, not_le, not_le] at small
    obtain ⟨s1, s2⟩ := small
    rcases lt_abs.1 s1 with sD | sD
    · rcases lt_abs.1 s2 with st | st
      · exact .inr (.inl ⟨sD.le, by rw [min_eq_right st.le, max_eq_left (by norm_num)]⟩)
      · -- `R` is so large that every value from 0 to `e^D` will do
        have w : max (min t 300) (-300) = -300 := by rw [min_eq_left (by linarith only [st]), max_eq_right (by linarith only [st])]
        rw [abs_of_pos (by linarith only [sD])] at h1
        have b2 : b ≤ 801 / 100 / 2 ^ 53 * R := hb.elim (fun h => h.1.trans_le (by positivity)) fun h => h.2.2
        have hR : 2 ^ 50 ≤ R := by linarith only [h1, sD, st, b2, aR]
        refine .inl (fin _ ?_)
        rw [w, gapE, ite_eq_right (by linarith only [hR]), abs_of_nonpos (by
          rw [sub_nonpos, Real.exp_le_one_iff]; linarith only [sD])]
        linarith only [hR, Real.exp_pos (-300 - D)]
    · rcases lt_abs.1 s2 with st | st
      · exfalso
        rw [abs_of_neg (by linarith only [sD])] at h2
        rcases hb with ⟨e, hR⟩ | ⟨hR, b1, b2⟩
        · linarith only [e, hR, h2, st, sD, aR]
        · linarith only [h2, st, sD, aR, b1, R0]
      · exact .inr (.inr ⟨by linarith only [sD], by rw [min_eq_left (by linarith only [st]), max_eq_right (by linarith only [st])]⟩)

end Mathri.Special.BesselV
