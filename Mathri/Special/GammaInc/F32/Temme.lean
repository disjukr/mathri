/-
**Temme's form for `a ≥ 8`, `1/2 ≤ x/a ≤ 2`** (binary32): with `λ = x/a` and `s(λ) = Σ_{k≤6} a^-k·S_k(w)`, `w = (λ-1)/(λ+1)`,

    λ ≥ 1:  Q(a, x) = erfc(√(aφ(λ)))/2 + e(a, λ)·s(λ),
    λ ≤ 1:  P(a, x) = erfc(√(aφ(λ)))/2 - e(a, λ)·s(λ),

each within `2^-28` relatively (`temme_right`, `temme_left`).
-/
module

public import Mathri.Special.GammaInc.Centre
public import Mathri.Special.GammaInc.F32.Data
public import Mathri.Special.GammaInc.GStar
import Mathri.Special.GammaInc.F32.Piece.Right0
import Mathri.Special.GammaInc.F32.Piece.Right1
import Mathri.Special.GammaInc.F32.Piece.Right2
import Mathri.Special.GammaInc.F32.Piece.Left0
import Mathri.Special.GammaInc.F32.Piece.Left1
import Mathri.Special.GammaInc.F32.Piece.Left2
import Mathri.Special.GammaInc.F32.Piece.Left3
import Mathri.Special.GammaInc.F32.Piece.Left4
import Mathri.Special.GammaInc.F32.Piece.Left5
import Mathri.Special.GammaInc.F32.Piece.Left6
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.GammaInc.F32

open FloatLib.Numerics Set Mathri.Real Data

def S1 : List (List ℚ) := [s1, s2, s3, s4, s5, s6]
/-- `s(λ)`. -/
noncomputable def ss (a l : ℝ) : ℝ := sm (1 / a) (s0 :: S1) (cw l)

theorem centre_ok : cOK (1 / 2) (1 / 2) s0 = true ∧
    (cb0 (1 / 2) (1 / 2) s0 + 1 / 8 * bnd pN cM (pmul cM cθ) (1 / 3) (1 / 8) gamT S1 s0) / (2 / 3) + gamE ≤
      1 / 2 ^ 29 * (98 / 100) := by decide +kernel

theorem right_ok : chOK gamT (1 / 8) gamE (1 / 2 ^ 29) true right 2 = true := by
  simp only [right, chOK, right0_ok, right1_ok, right2_ok, Bool.true_and, Bool.and_true]
  decide +kernel
theorem left_ok : chOK gamT (1 / 8) gamE (1 / 2 ^ 29) false left (1 / 2) = true := by
  simp only [left, chOK, left0_ok, left1_ok, left2_ok, left3_ok, left4_ok, left5_ok, left6_ok, Bool.true_and, Bool.and_true]
  decide +kernel
theorem ends_ok : chJ (1 / 8) true right (s0 :: S1) (1 / 3) 2 ≤ 1 / 2 ^ 31 ∧ chX true right 2 = 10 ∧
    chB (1 / 8) true right (s0 :: S1) (1 / 3) ≤ 1 ∧
    chJ (1 / 8) false left (s0 :: S1) (-1 / 3) (1 / 2) ≤ 1 / 2 ^ 31 ∧ chX false left (1 / 2) = 5 / 1024 ∧
    chB (1 / 8) false left (s0 :: S1) (-1 / 3) ≤ 1 := by decide +kernel

private theorem half_step {a lo hi : ℝ} (ha : 8 ≤ a) (R : Bool) (h1 : 1 / 2 ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ 2)
    (hs : if R then 1 ≤ lo else hi ≤ 1) :
    |(igamma a (a * hi) - app (tauS R) a (ss a) (a * hi)) - (igamma a (a * lo) - app (tauS R) a (ss a) (a * lo))| ≤
      1 / 2 ^ 29 * (igamma a (a * hi) - igamma a (a * lo)) := by
  have a0 : 0 < a := by linarith only [ha]
  have hu : 1 / a ≤ ((1 / 8 : ℚ) : ℝ) := by push_cast; exact one_div_le_one_div_of_le (by norm_num) ha
  have hτ : ∀ l ∈ Ioo lo hi, l ≠ 1 ∧ tauS R * (l - 1) = |l - 1| := fun l hl => by
    cases R
    · simp only [Bool.false_eq_true, ite_false] at hs
      have h : l - 1 < 0 := by linarith only [hl.2, hs]
      exact ⟨fun e => by rw [e] at h; norm_num at h, by rw [abs_of_neg h]; simp [tauS]⟩
    · simp only [ite_true] at hs
      have h : 0 < l - 1 := by linarith only [hl.1, hs]
      exact ⟨fun e => by rw [e] at h; norm_num at h, by rw [abs_of_pos h]; simp [tauS]⟩
  have h := piece_poly (centre_coord.sub h1 h2 h3) (τ := tauS R) (γ := gamT) (S0 := s0) (S := S1) (u0 := 1 / 8)
    (b0 := cb0 (1 / 2) (1 / 2) s0) (eG := gamE) (ε := 1 / 2 ^ 29) rfl (by norm_num) a0 hu (gOK ha) hτ
    (fun l hl => centre_near centre_ok.1 ⟨by linarith only [h1, hl.1], by linarith only [h3, hl.2]⟩ (hτ l hl).1) centre_ok.2
  push_cast at h
  exact h

private theorem cw2 : cw ((2 : ℚ) : ℝ) = ((1 / 3 : ℚ) : ℝ) := by unfold cw; push_cast; norm_num
private theorem cwh : cw ((1 / 2 : ℚ) : ℝ) = ((-1 / 3 : ℚ) : ℝ) := by unfold cw; push_cast; norm_num

/-- At the two ends of the centre. -/
private theorem at_end {a : ℝ} (ha : 8 ≤ a) (R : Bool) :
    |DD R a (s0 :: S1) cw (if R then 2 else 1 / 2)| ≤
      (1 / 2 ^ 29 + 1 / 2 ^ 31 + 1 / 2 ^ 32) * TT R a (a * if R then 2 else 1 / 2) := by
  have a0 : 0 < a := by linarith only [ha]
  have a1 : 1 ≤ a := by linarith only [ha]
  have hu : 1 / a ≤ ((1 / 8 : ℚ) : ℝ) := by push_cast; exact one_div_le_one_div_of_le (by norm_num) ha
  have hG := gOK ha
  obtain ⟨j1, x1, b1, j2, x2, b2⟩ := ends_ok
  cases R
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨-, h⟩ := chain (R := false) (by norm_num) a1 hu hG left (s0 :: S1) cw (-1 / 3) (1 / 2) cwh (by norm_num) left_ok
    rw [x2] at h
    have j2' : (chJ (1 / 8) false left (s0 :: S1) (-1 / 3) (1 / 2) : ℝ) ≤ 1 / 2 ^ 31 := by
      have h := (Rat.cast_le (K := ℝ)).2 j2; push_cast at h ⊢; exact h
    have b2' : (chB (1 / 8) false left (s0 :: S1) (-1 / 3) : ℝ) ≤ 1 := by
      have h := (Rat.cast_le (K := ℝ)).2 b2; push_cast at h ⊢; exact h
    have hφ : phi (1 / 2) + 4 ≤ phi ((5 / 1024 : ℚ) : ℝ) := by
      have e : Real.log ((5 / 1024 : ℚ) : ℝ) = Real.log (1 / 2) - Real.log (512 / 5) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; push_cast; norm_num
      have k : 9 / 2 ≤ Real.log (512 / 5) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9
        rw [← Real.exp_nat_mul] at h1
        have h2 : Real.exp (9 / 2) ^ 2 = Real.exp ((9 : ℕ) * 1) := by rw [← Real.exp_nat_mul]; norm_num
        rw [← h2] at h1
        refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h1.trans_lt (by norm_num)))
      unfold phi
      rw [e]; push_cast; linarith only [k]
    have h2 := end_small (R := false) (B := chB (1 / 8) false left (s0 :: S1) (-1 / 3)) ha (l := ((5 / 1024 : ℚ) : ℝ))
      (by norm_num) hG.2.2 (by norm_num) b2' hφ (phi_nonneg (by norm_num))
    have h3 := ee_le a1 (l := 1 / 2) (by norm_num) hG.2.1 false
    rw [max_eq_left (by norm_num)] at h3
    have T0 := TT_nonneg a0 (mul_pos a0 (by norm_num : (0 : ℝ) < 1 / 2)) false
    have T1 := TT_nonneg a0 (mul_pos a0 (by norm_num : (0 : ℝ) < ((5 / 1024 : ℚ) : ℝ))) false
    have h4 := mul_le_mul_of_nonneg_right j2' T0
    push_cast at h h2 h4 T1
    norm_num at h h2 h3 h4 T0 T1 ⊢
    linarith only [h, h2, h3, h4, T0, T1]
  · simp only [ite_true]
    obtain ⟨-, h⟩ := chain (R := true) (by norm_num) a1 hu hG right (s0 :: S1) cw (1 / 3) 2 cw2 (by norm_num) right_ok
    rw [x1] at h
    have j1' : (chJ (1 / 8) true right (s0 :: S1) (1 / 3) 2 : ℝ) ≤ 1 / 2 ^ 31 := by
      have h := (Rat.cast_le (K := ℝ)).2 j1; push_cast at h ⊢; exact h
    have b1' : (chB (1 / 8) true right (s0 :: S1) (1 / 3) : ℝ) ≤ 1 := by
      have h := (Rat.cast_le (K := ℝ)).2 b1; push_cast at h ⊢; exact h
    have hφ : phi 2 + 4 ≤ phi ((10 : ℚ) : ℝ) := by
      have e : Real.log ((10 : ℚ) : ℝ) = Real.log 2 + Real.log 5 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; push_cast; norm_num
      have k := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
      unfold phi
      rw [e]; push_cast; linarith only [k]
    have h2 := end_small (R := true) (B := chB (1 / 8) true right (s0 :: S1) (1 / 3)) ha (l := ((10 : ℚ) : ℝ))
      (by norm_num) hG.2.2 (by norm_num) b1' hφ (phi_nonneg (by norm_num))
    have h3 := ee_le a1 (l := 2) (by norm_num) hG.2.1 true
    rw [max_eq_right (by norm_num)] at h3
    have T0 := TT_nonneg a0 (mul_pos a0 (by norm_num : (0 : ℝ) < 2)) true
    have T1 := TT_nonneg a0 (mul_pos a0 (by norm_num : (0 : ℝ) < ((10 : ℚ) : ℝ))) true
    have h4 := mul_le_mul_of_nonneg_right j1' T0
    push_cast at h h2 h4 T1
    norm_num at h h2 h3 h4 T0 T1 ⊢
    linarith only [h, h2, h3, h4, T0, T1]

private theorem near_end {a l : ℝ} (ha : 8 ≤ a) (R : Bool) (h1 : 1 / 2 ≤ l) (h2 : l ≤ 2) (hs : if R then 1 ≤ l else l ≤ 1) :
    |DD R a (s0 :: S1) cw l| ≤ 1 / 2 ^ 28 * TT R a (a * l) := by
  have a0 : 0 < a := by linarith only [ha]
  have he := at_end ha R
  cases R
  · simp only [Bool.false_eq_true, ite_false] at he hs
    have h := half_step ha false le_rfl h1 h2 (by simpa using hs)
    simp only [DD, TT, Bool.false_eq_true, ite_false, sub_zero] at he ⊢
    change |igamma a (a * (1 / 2)) - app (tauS false) a (ss a) (a * (1 / 2))| ≤ _ at he
    change |igamma a (a * l) - app (tauS false) a (ss a) (a * l)| ≤ _
    have t := abs_sub_abs_le_abs_sub (igamma a (a * l) - app (tauS false) a (ss a) (a * l))
      (igamma a (a * (1 / 2)) - app (tauS false) a (ss a) (a * (1 / 2)))
    have m := TT_anti a0 (l := l) (l' := 1 / 2) (by linarith only [h1]) (by norm_num) false (by simpa using h1)
    simp only [TT, Bool.false_eq_true, ite_false] at m
    have p := igamma_nonneg a0 (mul_pos a0 (by norm_num : (0 : ℝ) < 1 / 2)).le
    norm_num at he h t m p ⊢
    linarith only [he, h, t, m, p]
  · simp only [ite_true] at he hs
    have h := half_step ha true h1 h2 le_rfl (by simpa using hs)
    simp only [DD, TT, ite_true] at he ⊢
    change |igamma a (a * 2) - app (tauS true) a (ss a) (a * 2) - 1| ≤ _ at he
    change |igamma a (a * l) - app (tauS true) a (ss a) (a * l) - 1| ≤ _
    set X := igamma a (a * l) - app (tauS true) a (ss a) (a * l)
    set Y := igamma a (a * 2) - app (tauS true) a (ss a) (a * 2)
    have t := abs_sub_le X Y 1
    rw [abs_sub_comm X Y] at t
    have m := TT_anti a0 (l := l) (l' := 2) (by linarith only [h1]) (by norm_num) true (by simpa using h2)
    simp only [TT, ite_true] at m
    have p := (igammac_pos a0 (mul_pos a0 (by norm_num : (0 : ℝ) < 2)).le).le
    unfold igammac at *
    norm_num at he h t m p ⊢
    linarith only [he, h, t, m, p]

/-- **Temme's form of `Q`** from `x = a` to `2a`. -/
theorem temme_right {a l : ℝ} (ha : 8 ≤ a) (h1 : 1 ≤ l) (h2 : l ≤ 2) :
    |erfc √(a * phi l) / 2 + ee a l * ss a l - igammac a (a * l)| ≤ 1 / 2 ^ 28 * igammac a (a * l) := by
  have h := near_end ha true (by linarith only [h1]) h2 (by simpa using h1)
  simp only [DD, TT, ite_true] at h
  rw [app_eq (by linarith only [ha])] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [tauS, ite_true, igammac, ss]
  ring

/-- **Temme's form of `P`** from `x = a/2` to `a`. -/
theorem temme_left {a l : ℝ} (ha : 8 ≤ a) (h1 : 1 / 2 ≤ l) (h2 : l ≤ 1) :
    |erfc √(a * phi l) / 2 - ee a l * ss a l - igamma a (a * l)| ≤ 1 / 2 ^ 28 * igamma a (a * l) := by
  have h := near_end ha false h1 (by linarith only [h2]) (by simpa using h2)
  simp only [DD, TT, Bool.false_eq_true, ite_false, sub_zero] at h
  rw [app_eq (by linarith only [ha]), abs_sub_comm] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [tauS, Bool.false_eq_true, ite_false, ss]
  ring

end Mathri.Special.GammaInc.F32
