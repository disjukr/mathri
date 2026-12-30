/-
The function at the mean, `I_{a/(a+b)}(a, b)` for `a, b ≥ 8`: at most `0.55`, and hardly above `1/2` where `b < a` (`mean_le`), from the uniform form.
-/
module

public import Mathri.Special.BetaincReg.Unif
import Mathri.Special.BetaincReg.Loss
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.Special.BetaincReg

variable {a b c m x : ℝ}

/-- The coefficients at `w = 0`, without a factor `m`. -/
private def rows : List (List ℤ) := sT.map fun r => (r.headD []).tail

private def ab (l : List ℤ) : ℤ := (l.map fun z => |z|).sum

private theorem chk : sT.all (fun r => (r.headD []).headD 1 == 0 && decide (2 ≤ (r.headD []).length)) = true ∧ rows.length = 6 ∧
    (∀ i < 6, 1 ≤ i → ab (rows.getD i []) * 40 ≤ 2 ^ 80) ∧ ab ((rows.getD 0 []).tail) * 10 ^ 6 ≤ 2 ^ 80 ∧
    333 * 2 ^ 80 ≤ (rows.getD 0 []).headD 0 * 1000 ∧ (rows.getD 0 []).headD 0 * 1000 ≤ 334 * 2 ^ 80 := by decide +kernel

private theorem t1_abs {x : ℝ} (hx : |x| ≤ 1) : ∀ l : List ℤ, |t1 Alg.re x l| ≤ (ab l : ℤ)
  | [] => by simp [t1, tab, ab, re_c]
  | [a] => by simp [t1, tab, ab, re_c]
  | a :: c :: l => by
    have i := t1_abs hx (c :: l)
    simp only [t1, tab, re_fo, re_add, re_mul, re_c, ab, List.map_cons, List.sum_cons] at i ⊢
    push_cast at i ⊢
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans i

private theorem t1_cons (x : ℝ) (z : ℤ) : ∀ l : List ℤ, l ≠ [] → t1 Alg.re x (z :: l) = z + x * t1 Alg.re x l
  | [], h => absurd rfl h
  | _ :: _, _ => by simp only [t1, tab, re_fo, re_add, re_mul, re_c]

private theorem tab_zero {β : Type} (f : β → ℝ) (a : β) (l : List β) : tab Alg.re 0 f (a :: l) = f a := by
  cases l with
  | nil => rfl
  | cons c l => exact show f a + 0 * tab Alg.re 0 f (c :: l) = f a by ring

private theorem row0 (m : ℝ) (r : List (List ℤ)) (h : ((r.headD []).headD 1 == 0 && decide (2 ≤ (r.headD []).length)) = true) :
    t2 Alg.re 0 m r = m * t1 Alg.re m (r.headD []).tail := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  match r with
  | [] => simp at h
  | [] :: _ => simp at h
  | [z] :: _ => simp at h
  | (z :: y :: l) :: r =>
    obtain rfl : z = 0 := h.1
    rw [t2, tab_zero, t1_cons _ _ _ (List.cons_ne_nil _ _)]; simp

private theorem tab_row (c m : ℝ) : ∀ l : List (List (List ℤ)), l.all (fun r => (r.headD []).headD 1 == 0 && decide (2 ≤ (r.headD []).length)) = true →
    tab Alg.re c (t2 Alg.re 0 m) l = m * tab Alg.re c (t1 Alg.re m) (l.map fun r => (r.headD []).tail)
  | [], _ => by simp [tab, re_c]
  | [r], h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h
    exact row0 m r h
  | r :: q :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have i := tab_row c m (q :: l) h.2
    simp only [tab, re_fo, re_add, re_mul, List.map_cons] at i ⊢
    rw [i, row0 m r h.1]; ring

/-- `S` at the mean is about `m/3`. -/
private theorem s_mean (c0 : 0 ≤ c) (c1 : c ≤ 1 / 4) (hm : |m| ≤ 1) : ∃ g, sR c 0 m = m * g ∧ 0 ≤ g ∧ g ≤ 343 / 1000 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := chk
  refine ⟨tab Alg.re c (t1 Alg.re m) rows / 2 ^ 80, ?_, ?_⟩
  · unfold sR t3; rw [tab_row c m sT k0, mul_div_assoc]; rfl
  match hr : rows, k1 with
  | [r0, r1, r2, r3, r4, r5], _ =>
    rw [hr] at k2 k3 k4 k5
    have b : ∀ r : List ℤ, ab r * 40 ≤ 2 ^ 80 → |t1 Alg.re m r| ≤ 2 ^ 80 / 40 := fun r h => by
      have h' : ((ab r : ℤ) : ℝ) * 40 ≤ 2 ^ 80 := by exact_mod_cast h
      refine (t1_abs hm r).trans ?_
      rw [le_div_iff₀ (by norm_num)]; exact h'
    have b1 := abs_le.1 (b r1 (k2 1 (by norm_num) le_rfl))
    have b2 := abs_le.1 (b r2 (k2 2 (by norm_num) (by norm_num)))
    have b3 := abs_le.1 (b r3 (k2 3 (by norm_num) (by norm_num)))
    have b4 := abs_le.1 (b r4 (k2 4 (by norm_num) (by norm_num)))
    have b5 := abs_le.1 (b r5 (k2 5 (by norm_num) (by norm_num)))
    have b0 : 332 / 1000 * 2 ^ 80 ≤ t1 Alg.re m r0 ∧ t1 Alg.re m r0 ≤ 3345 / 10000 * 2 ^ 80 := by
      match r0 with
      | [] => simp at k4
      | z :: l =>
        have k4' : (333 : ℝ) * 2 ^ 80 ≤ z * 1000 := by exact_mod_cast k4
        have k5' : (z : ℝ) * 1000 ≤ 334 * 2 ^ 80 := by exact_mod_cast k5
        have k3' : ((ab l : ℤ) : ℝ) * 10 ^ 6 ≤ 2 ^ 80 := by exact_mod_cast k3
        match l with
        | [] => simp only [t1, tab, re_c]; norm_num at k4' k5' ⊢; constructor <;> linarith
        | y :: l =>
          rw [t1_cons _ _ _ (List.cons_ne_nil _ _)]
          have t : |m * t1 Alg.re m (y :: l)| ≤ (ab (y :: l) : ℤ) := by
            rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (t1_abs hm _)
          have t' := abs_le.1 t
          norm_num at k3' k4' k5' ⊢; constructor <;> linarith [t'.1, t'.2]
    simp only [tab, re_fo, re_add, re_mul]
    generalize t1 Alg.re m r0 = x0 at *
    generalize t1 Alg.re m r1 = x1 at *
    generalize t1 Alg.re m r2 = x2 at *
    generalize t1 Alg.re m r3 = x3 at *
    generalize t1 Alg.re m r4 = x4 at *
    generalize t1 Alg.re m r5 = x5 at *
    have st : ∀ {x q B : ℝ}, -(2 ^ 80 / 40) ≤ x ∧ x ≤ 2 ^ 80 / 40 → |q| ≤ 2 ^ 80 / 30 → |x + c * q| ≤ 2 ^ 80 / 30 := fun {x q _} hx hq => by
      have := mul_le_mul c1 hq (abs_nonneg _) (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg c0]
      have := abs_le.2 hx
      norm_num at *; linarith
    have e5 : |x5| ≤ 2 ^ 80 / 30 := (abs_le.2 b5).trans (by norm_num)
    have e1 := st (B := 0) b1 (st (B := 0) b2 (st (B := 0) b3 (st (B := 0) b4 e5)))
    generalize x1 + c * (x2 + c * (x3 + c * (x4 + c * x5))) = q at *
    have e := mul_le_mul c1 e1 (abs_nonneg _) (by norm_num)
    have e := (show |c * q| = c * |q| by rw [abs_mul, abs_of_nonneg c0]).le.trans e
    have e' := abs_le.1 e
    constructor
    · exact div_nonneg (by norm_num at *; linarith) (by norm_num)
    · rw [div_le_iff₀ (by norm_num)]; norm_num at *; linarith

/-- **At the mean.** -/
theorem mean_le (ha : 8 ≤ a) (hb : 8 ≤ b) : betainc a b (a / (a + b)) ≤ if a ≤ b then 55 / 100 else 1 / 2 + 1 / 2 ^ 20 := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have U := unif ha hb (w := 0) (by norm_num) le_rfl
  have ex : ux a b 0 = a / (a + b) := by unfold ux; simp
  have C0 := c_pos a0 b0
  have C1 : uc a b ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) ha
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) hb
    unfold uc; linarith
  obtain ⟨m0, m1⟩ := m_bd a0 b0
  obtain ⟨g, e, g0, g1⟩ := s_mean C0.le C1 (abs_le.2 ⟨m0.le, m1.le⟩)
  rw [ex, ua, ue_zero, e, Real.sqrt_zero, show erfc 0 = 1 by simp [erfc], neg_zero, Real.exp_zero, one_mul] at U
  have r0 := Real.sqrt_nonneg (uc a b / (2 * Real.pi))
  have hV := (abs_le.1 U).1
  generalize betainc a b (a / (a + b)) = V at *
  split_ifs with h
  · have M0 : 0 ≤ um a b := div_nonneg (by linarith) (by linarith)
    have k : √(uc a b / (2 * Real.pi)) * um a b ≤ 1411 / 10000 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have q : uc a b * um a b ^ 2 ≤ 1 / 8 := by
        have e1 : uc a b * um a b ^ 2 = (b - a) ^ 2 / (a * b * (a + b)) := by unfold uc um; field_simp; ring
        rw [e1, div_le_iff₀ (by positivity)]
        have h1 := mul_nonneg (mul_nonneg b0.le (by linarith : 0 ≤ a + b)) (by linarith : 0 ≤ a - 8)
        nlinarith [mul_pos a0 b0]
      have p := Real.pi_gt_d4
      rw [show uc a b / (2 * Real.pi) * um a b ^ 2 = uc a b * um a b ^ 2 / (2 * Real.pi) by ring, div_le_iff₀ (by positivity)]
      norm_num at p ⊢; linarith
    have := mul_le_mul k g1 g0 (by norm_num)
    norm_num at hV this ⊢; linarith
  · have M0 : um a b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have := mul_nonneg r0 (mul_nonneg (neg_nonneg.2 M0) g0)
    norm_num at hV ⊢; linarith

end Mathri.Special.BetaincReg.F64
