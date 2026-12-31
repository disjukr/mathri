/-
The root near a point with a small residual (`near_root`), for all `a, b`: where `|log p - log I_x(a, b)| ≤ g δ`, `g` the slope of `log I` in
`logit x`, the root is within `3/2 δ` of `x` in `logit x`. This needs only that `x` is not far to the right of the mean.
-/
module

public import Mathri.Special.BetaincInv.Real
import Mathri.Special.BetaincReg.Cmp
import Mathri.Special.BetaincInv.Slope
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg FloatLib.Numerics Set

variable {a b x p : ℝ}

/-- Left of the mean the slope is at least `n`. -/
theorem le_inv (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hn : 0 < a - (a + b) * x) :
    betainc a b x ≤ dn a b x * (1 / (a - (a + b) * x)) := by
  have ab : 0 < a + b := by positivity
  have q : ∀ t, t ≤ x → 0 < a - (a + b) * t := fun t ht => by
    have := mul_le_mul_of_nonneg_left ht ab.le; linarith only [this, hn]
  refine le_fac ha hb h0 h1 (C := fun t => 1 / (a - (a + b) * t)) (C' := fun t => (a + b) / (a - (a + b) * t) ^ 2) ?_ (fun t ht => ?_) fun t ht => ?_
  · exact continuousOn_const.div (by fun_prop) fun t ht => (q t ht.2).ne'
  · have d := ((hasDerivAt_id t).const_mul (a + b)).const_sub a
    refine ((hasDerivAt_const t (1 : ℝ)).div d (q t ht.2.le).ne').congr_deriv ?_
    simp only [id]; ring
  · have := q t ht.2.le
    have t0 := ht.1
    have t1 : 0 < 1 - t := by linarith only [ht.2, h1]
    rw [mul_one_div_cancel this.ne']
    have : 0 ≤ t * (1 - t) * ((a + b) / (a - (a + b) * t) ^ 2) := by positivity
    linarith only [this]

section
variable (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1)
include ha hb h0 h1

omit hb in
theorem der_I (t : ℝ) : HasDerivAt (fun t => betainc a b (mv x t)) (dn a b (mv x t)) t := by
  have p := mv_pos h0 h1 t
  have h2 : 0 < 1 - mv x t := by linarith only [mv_lt h0 h1 t]
  refine ((inc_der ha p (mv_lt h0 h1 t)).comp t (mv_der h0 h1 t)).congr_deriv ?_
  field_simp

theorem der_lD (t : ℝ) : HasDerivAt (fun t => Real.log (dn a b (mv x t))) (nI a b x t) t := by
  have p := mv_pos h0 h1 t
  have h2 : 0 < 1 - mv x t := by linarith only [mv_lt h0 h1 t]
  have D := dn_pos ha hb p (mv_lt h0 h1 t)
  refine (((dn_der p (mv_lt h0 h1 t)).comp t (mv_der h0 h1 t)).log D.ne').congr_deriv ?_
  change dn a b (mv x t) * (a - (a + b) * mv x t) / (mv x t * (1 - mv x t)) * (mv x t * (1 - mv x t)) / dn a b (mv x t) = _
  unfold nI; field_simp

omit ha hb in
theorem mv_sub (t : ℝ) : mv x t - x = x * (1 - x) * (Real.exp t - 1) / (1 - x + x * Real.exp t) := by
  have := (mv_den h0 h1 t).ne'
  unfold mv; field_simp; ring

/-- The change of `n`. -/
theorem n_move {t T : ℝ} (ht : |t| ≤ T) : |nI a b x t - (a - (a + b) * x)| ≤ (a + b) * (x * (1 - x)) * (Real.exp T - 1) := by
  have w : 0 < 1 - x := by linarith only [h1]
  have E := mv_den h0 h1 t
  have e0 := Real.exp_pos t
  have ab : 0 < a + b := by positivity
  have e : nI a b x t - (a - (a + b) * x) = -((a + b) * (mv x t - x)) := by unfold nI; ring
  rw [e, abs_neg, abs_mul, abs_of_pos ab, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ab.le
  rw [mv_sub h0 h1, abs_div, abs_of_pos E, div_le_iff₀ E, abs_mul, abs_of_pos (mul_pos h0 w), mul_assoc (x * (1 - x))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos h0 w).le
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have E1 : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 t2
  have E2 : Real.exp (-T) ≤ Real.exp t := Real.exp_le_exp.2 t1
  have E3 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  have E4 := Real.exp_pos T
  have T0 : 0 ≤ T := (abs_nonneg _).trans ht
  have E5 : 1 ≤ Real.exp T := Real.one_le_exp T0
  rcases le_total 1 (Real.exp t) with c | c
  · rw [abs_of_nonneg (by linarith only [c])]
    have k : 1 ≤ 1 - x + x * Real.exp t := by have := mul_le_mul_of_nonneg_left c h0.le; linarith only [this]
    have := mul_le_mul_of_nonneg_left k (by linarith only [E5] : 0 ≤ Real.exp T - 1)
    linarith only [this, E1]
  · rw [abs_of_nonpos (by linarith only [c])]
    have k : Real.exp t ≤ 1 - x + x * Real.exp t := by have := mul_le_mul_of_nonneg_left c w.le; linarith only [this]
    have k1 := mul_le_mul_of_nonneg_left k (by linarith only [E5] : 0 ≤ Real.exp T - 1)
    have k2 := mul_le_mul_of_nonneg_left E2 E4.le
    linarith only [k1, k2, E3]

/-- `n` further left. -/
theorem n_left {t : ℝ} (ht : 0 ≤ t) : a - (a + b) * x + (a + b) * (x * (1 - x)) * (1 - Real.exp (-t)) ≤ nI a b x (-t) := by
  have w : 0 < 1 - x := by linarith only [h1]
  have E := mv_den h0 h1 (-t)
  have ab : 0 < a + b := by positivity
  have e : nI a b x (-t) - (a - (a + b) * x) = (a + b) * (x - mv x (-t)) := by unfold nI; ring
  have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ht])
  have k : 1 - x + x * Real.exp (-t) ≤ 1 := by have := mul_le_mul_of_nonneg_left e1 h0.le; linarith only [this]
  have : x * (1 - x) * (1 - Real.exp (-t)) ≤ x - mv x (-t) := by
    rw [show x - mv x (-t) = -(mv x (-t) - x) by ring, mv_sub h0 h1, ← neg_div, le_div_iff₀ E]
    have q := mul_le_mul_of_nonneg_left k (mul_nonneg (mul_pos h0 w).le (by linarith only [e1] : 0 ≤ 1 - Real.exp (-t)))
    linarith only [q]
  have := mul_le_mul_of_nonneg_left this ab.le
  linarith only [this, e]

theorem n_anti : Antitone (nI a b x) := by
  refine antitone_of_deriv_nonpos (fun t => ?_) fun t => ?_
  · exact ((flow ha hb h0 h1 |t|).hn t le_rfl).differentiableAt
  · rw [((flow ha hb h0 h1 |t|).hn t le_rfl).deriv]
    have := (flow ha hb h0 h1 |t|).m0 t le_rfl
    linarith only [this]

/-- **Near the mean the slope is large.** -/
theorem m_slope (hn : -2 ^ 20 ≤ a - (a + b) * x) :
    (a + b) * (x * (1 - x)) ≤ 2 ^ 46 ∨ (a + b) * (x * (1 - x)) ≤ 9 * (dn a b x / betainc a b x) ^ 2 := by
  rcases le_or_gt ((a + b) * (x * (1 - x))) (2 ^ 46) with c | c
  · exact .inl c
  right
  set m := (a + b) * (x * (1 - x)) with hm
  have m0 : 0 < m := lt_trans (by positivity) c
  set q := Real.sqrt m with hq
  have q2 : q * q = m := Real.mul_self_sqrt m0.le
  have q1 : 2 ^ 23 ≤ q := Real.le_sqrt_of_sq_le (by norm_num at c ⊢; exact c.le)
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) q1
  set τ := 1 / q with hτ
  have t0 : 0 < τ := by positivity
  have t1 : τ ≤ 1 / 2 ^ 23 := one_div_le_one_div_of_le (by positivity) q1
  have tq : τ * q = 1 := one_div_mul_cancel q0.ne'
  have I0 := betainc_pos ha hb h0 h1.le
  have D0 := dn_pos ha hb h0 h1
  -- `n` at `-τ`
  have ex : Real.exp (-τ) ≤ 1 - τ + τ ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -τ) (by rw [abs_neg, abs_of_pos t0]; exact t1.trans (by norm_num))
    have := (abs_le.1 h).2; rw [neg_sq] at this; linarith only [this]
  have nl : 7 / 10 * q ≤ nI a b x (-τ) := by
    refine le_trans ?_ (n_left ha hb h0 h1 t0.le)
    rw [← hm]
    have k := mul_le_mul_of_nonneg_left (by linarith only [ex] : τ - τ ^ 2 ≤ 1 - Real.exp (-τ)) m0.le
    have k1 : m * (τ - τ ^ 2) = q - 1 := by rw [← q2]; linear_combination (q - q * τ - 1) * tq
    norm_num at hn q1; linarith only [k, k1, hn, q1]
  -- `D` between
  have DD : ∀ s ∈ Icc (-τ) 0, dn a b (mv x s) ≤ 8 / 7 * dn a b x := fun s hs => by
    have k := (convex_Icc (-τ) 0).mul_sub_le_image_sub_of_le_deriv (f := fun t => Real.log (dn a b (mv x t))) (C := -2 ^ 20)
      (fun t _ => (der_lD ha hb h0 h1 t).continuousAt.continuousWithinAt) (fun t _ => (der_lD ha hb h0 h1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(der_lD ha hb h0 h1 t).deriv]
        rw [interior_Icc] at ht
        refine hn.trans ?_
        have := n_anti ha hb h0 h1 ht.2.le
        rwa [show nI a b x 0 = a - (a + b) * x by unfold nI; rw [mv_zero]] at this) s hs 0 ⟨by linarith only [t0], le_rfl⟩ hs.2
    simp only [mv_zero] at k
    have P := dn_pos ha hb (mv_pos h0 h1 s) (mv_lt h0 h1 s)
    have l : Real.log (dn a b (mv x s)) ≤ 1 / 8 + Real.log (dn a b x) := by
      norm_num at t1 k; linarith only [k, hs.1, t1]
    have := Real.exp_le_exp.2 l
    rw [Real.exp_log P, Real.exp_add, Real.exp_log D0] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ D0.le)
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have i1 : betainc a b x - betainc a b (mv x (-τ)) ≤ 8 / 7 * dn a b x * τ := by
    have k := (convex_Icc (-τ) 0).image_sub_le_mul_sub_of_deriv_le (f := fun t => betainc a b (mv x t)) (C := 8 / 7 * dn a b x)
      (fun t _ => (der_I ha h0 h1 t).continuousAt.continuousWithinAt) (fun t _ => (der_I ha h0 h1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(der_I ha h0 h1 t).deriv]; exact DD t (interior_subset ht)) (-τ) ⟨le_rfl, by linarith only [t0]⟩ 0 ⟨by linarith only [t0], le_rfl⟩
      (by linarith only [t0])
    simp only [mv_zero] at k; linarith only [k]
  have i2 : betainc a b (mv x (-τ)) ≤ 8 / 7 * dn a b x * (10 / 7 * τ) := by
    have n0 : 0 < nI a b x (-τ) := lt_of_lt_of_le (by positivity) nl
    refine (le_inv ha hb (mv_pos h0 h1 _) (mv_lt h0 h1 _) n0).trans ?_
    refine mul_le_mul (DD _ ⟨le_rfl, by linarith only [t0]⟩) ?_ (by exact (one_div_pos.2 n0).le) (by positivity)
    refine (one_div_le_one_div_of_le (by positivity) nl).trans (le_of_eq ?_)
    rw [hτ]; field_simp
  have i3 : q ≤ 3 * (dn a b x / betainc a b x) := by
    rw [mul_div_assoc', le_div_iff₀ I0]
    have k : betainc a b x ≤ 3 * dn a b x * τ := by
      have := mul_pos D0 t0; linarith only [i1, i2, this]
    have := mul_le_mul_of_nonneg_left k q0.le
    linear_combination this + 3 * dn a b x * tq
  have := mul_le_mul i3 i3 q0.le (q0.le.trans i3)
  linarith only [this, q2]

/-- **The root is near.** -/
theorem near_root (hn : -2 ^ 20 ≤ a - (a + b) * x) (p0 : 0 < p) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 2 ^ 26) (d2 : dn a b x / betainc a b x * δ ≤ 1 / 2 ^ 24)
    (h : |Real.log p - Real.log (betainc a b x)| ≤ dn a b x / betainc a b x * δ) : ∃ t, |t| ≤ 3 / 2 * δ ∧ betainc a b (mv x t) = p := by
  have I0 := betainc_pos ha hb h0 h1.le
  have D0 := dn_pos ha hb h0 h1
  set I := betainc a b x with hI
  set D := dn a b x with hD
  set g := D / I with hg
  have g0 : 0 < g := by positivity
  have gI : g * I = D := div_mul_cancel₀ _ I0.ne'
  set T := 3 / 2 * δ with hT
  have T0 : 0 ≤ T := by positivity
  have T1 : T ≤ 3 / 2 ^ 27 := by rw [hT]; norm_num at d1 ⊢; linarith only [d1]
  have gT : g * T ≤ 3 / 2 ^ 25 := by rw [hT]; norm_num at d2 ⊢; linarith only [d2]
  set m := (a + b) * (x * (1 - x)) with hm
  have m0 : 0 < m := by have : 0 < 1 - x := by linarith only [h1]
                        positivity
  have eT : Real.exp T - 1 ≤ 2 * T := by
    have := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg T0]; exact T1.trans (by norm_num))
    rw [abs_of_nonneg T0] at this; exact (le_abs_self _).trans this
  set N := |a - (a + b) * x| + m * (2 * T) with hN
  have nN : ∀ t, |t| ≤ T → |nI a b x t| ≤ N := fun t ht => by
    have k := (n_move ha hb h0 h1 ht).trans (mul_le_mul_of_nonneg_left eT m0.le)
    have := abs_sub_abs_le_abs_sub (nI a b x t) (a - (a + b) * x)
    linarith only [k, this]
  have NT : N * T ≤ 1 / 8 := by
    have k1 : |a - (a + b) * x| * T ≤ 1 / 32 := by
      rcases le_total 0 (a - (a + b) * x) with c | c
      · rw [abs_of_nonneg c]
        rcases c.eq_or_lt with c | c
        · rw [← c, zero_mul]; norm_num
        · have k := le_inv ha hb h0 h1 c
          rw [mul_one_div, le_div_iff₀ c] at k
          have : a - (a + b) * x ≤ g := by rw [hg, le_div_iff₀ I0]; linarith only [k]
          exact (mul_le_mul_of_nonneg_right this T0).trans (gT.trans (by norm_num))
      · rw [abs_of_nonpos c]
        refine (mul_le_mul (by linarith only [hn] : _ ≤ (2 : ℝ) ^ 20) T1 T0 (by positivity)).trans (by norm_num)
    have k2 : m * (T * T) ≤ 9 / 2 ^ 8 := by
      rcases m_slope ha hb h0 h1 hn with c | c
      · exact (mul_le_mul c (mul_le_mul T1 T1 T0 (by positivity)) (by positivity) (by positivity)).trans (by norm_num)
      · have a1 := mul_le_mul_of_nonneg_right c (mul_nonneg T0 T0)
        have a2 := mul_le_mul gT gT (by positivity) (by positivity)
        rw [← hg] at a1
        norm_num at a2 ⊢; linarith only [a1, a2]
    rw [hN]; norm_num at k2 ⊢; linarith only [k1, k2]
  have DD : ∀ t, |t| ≤ T → 7 / 8 * D ≤ dn a b (mv x t) := fun t ht => by
    have k := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Real.log (dn a b (mv x t))) (C := N)
      (fun s _ => (der_lD ha hb h0 h1 s).hasDerivWithinAt) (fun s hs => nN s (abs_le.2 hs)) (x := 0) ⟨by linarith only [T0], T0⟩ (y := t) (abs_le.1 ht)
    simp only [mv_zero, Real.norm_eq_abs, sub_zero] at k
    have N0 : 0 ≤ N := by positivity
    have k' := (k.trans (mul_le_mul_of_nonneg_left ht N0)).trans NT
    have P := dn_pos ha hb (mv_pos h0 h1 t) (mv_lt h0 h1 t)
    have l : -(1 / 8) + Real.log D ≤ Real.log (dn a b (mv x t)) := by linarith only [(abs_le.1 k').1]
    have := Real.exp_le_exp.2 l
    rw [Real.exp_log P, Real.exp_add, Real.exp_log D0] at this
    refine le_trans (mul_le_mul_of_nonneg_right ?_ D0.le) this
    have := Real.add_one_le_exp (-(1 / 8) : ℝ)
    linarith only [this]
  have inc : ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, s ≤ t → 7 / 8 * D * (t - s) ≤ betainc a b (mv x t) - betainc a b (mv x s) :=
    (convex_Icc (-T) T).mul_sub_le_image_sub_of_le_deriv (f := fun t => betainc a b (mv x t))
      (fun t _ => (der_I ha h0 h1 t).continuousAt.continuousWithinAt) (fun t _ => (der_I ha h0 h1 t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(der_I ha h0 h1 t).deriv]; exact DD t (abs_le.2 (interior_subset ht)))
  have z : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith only [T0], T0⟩
  have u1 := inc 0 z T ⟨by linarith only [T0], le_rfl⟩ T0
  have u2 := inc (-T) ⟨le_rfl, by linarith only [T0]⟩ 0 z (by linarith only [T0])
  rw [mv_zero] at u1 u2
  have e1 : 7 / 8 * D * T = 21 / 16 * (g * δ) * I := by rw [← gI, hT]; ring
  have y0 : 0 ≤ g * δ := by positivity
  -- `p` against `I`
  obtain ⟨l1, l2⟩ := abs_le.1 h
  have r1 : p ≤ I + 21 / 16 * (g * δ) * I := by
    have k := Real.exp_le_exp.2 (by linarith only [l2] : Real.log p ≤ g * δ + Real.log I)
    rw [Real.exp_log p0, Real.exp_add, Real.exp_log I0] at k
    have k1 := Real.abs_exp_sub_one_sub_id_le (x := g * δ) (by rw [abs_of_nonneg y0]; exact d2.trans (by norm_num))
    have k2 := (abs_le.1 k1).2
    have k3 : (g * δ) ^ 2 ≤ 1 / 2 ^ 24 * (g * δ) := by rw [sq]; exact mul_le_mul_of_nonneg_right d2 y0
    have k4 : Real.exp (g * δ) ≤ 1 + 21 / 16 * (g * δ) := by norm_num at k3; linarith only [k2, k3, y0]
    have := mul_le_mul_of_nonneg_right k4 I0.le
    linarith only [k, this]
  have r2 : I - 21 / 16 * (g * δ) * I ≤ p := by
    have k := Real.exp_le_exp.2 (by linarith only [l1] : -(g * δ) + Real.log I ≤ Real.log p)
    rw [Real.exp_log p0, Real.exp_add, Real.exp_log I0] at k
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(g * δ))) I0.le
    have := mul_nonneg y0 I0.le
    linarith only [k, ‹(-(g * δ) + 1) * I ≤ _›, this]
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith only [T0] : -T ≤ T) (f := fun t => betainc a b (mv x t))
    (fun t _ => (der_I ha h0 h1 t).continuousAt.continuousWithinAt) (show p ∈ Icc _ _ from
      ⟨by linarith only [u2, e1, r2, (by ring : 7 / 8 * D * (0 - -T) = 7 / 8 * D * T)], by linarith only [u1, e1, r1, (by ring : 7 / 8 * D * (T - 0) = 7 / 8 * D * T)]⟩)
  exact ⟨t, abs_le.2 ht, e⟩

end

/-! ## The root -/

/-- `X` is the root. -/
def Root (a b p X : ℝ) : Prop := 0 < X ∧ X < 1 ∧ betainc a b X = p

theorem Root.symm (ha : 0 < a) (hb : 0 < b) {X : ℝ} (h : Root a b p X) : Root b a (1 - p) (1 - X) := by
  obtain ⟨h0, h1, e⟩ := h
  have := betainc_add_betainc ha hb h0.le h1.le
  exact ⟨by linarith only [h1], by linarith only [h0], by linarith only [this, e]⟩

theorem inc_strict (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (h0 : 0 < x) (h1 : y < 1) (h : x < y) : betainc a b x < betainc a b y := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt (fun t => betainc a b t) (dn a b t / (t * (1 - t))) t := fun t ht =>
    inc_der ha (h0.trans_le ht.1) (ht.2.trans_lt h1)
  have := strictMonoOn_of_deriv_pos (convex_Icc x y) (f := fun t => betainc a b t)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht := interior_subset ht
      rw [(hd t ht).deriv]
      have t0 := h0.trans_le ht.1
      have t1 := ht.2.trans_lt h1
      exact div_pos (dn_pos ha hb t0 t1) (mul_pos t0 (by linarith only [t1])))
  exact this (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h

/-- The value tells the place. -/
theorem Root.lt (ha : 0 < a) (hb : 0 < b) {X : ℝ} (r : Root a b p X) (h0 : 0 < x) (h1 : x < 1) : (X < x ↔ p < betainc a b x) ∧ (x < X ↔ betainc a b x < p) := by
  obtain ⟨r0, r1, e⟩ := r
  have k1 := fun h => inc_strict ha hb (x := X) (y := x) r0 h1 h
  have k2 := fun h => inc_strict ha hb (x := x) (y := X) h0 r1 h
  rw [e] at k1 k2
  refine ⟨⟨k1, fun h => ?_⟩, k2, fun h => ?_⟩ <;> by_contra c <;> rcases (not_lt.1 c).eq_or_lt with c | c
  · rw [c, e] at h; exact lt_irrefl _ h
  · exact lt_asymm h (k2 c)
  · rw [← c, e] at h; exact lt_irrefl _ h
  · exact lt_asymm h (k1 c)

theorem Root.unique (ha : 0 < a) (hb : 0 < b) {X Y : ℝ} (r : Root a b p X) (s : Root a b p Y) : X = Y := by
  have h := r.lt ha hb s.1 s.2.1
  rw [s.2.2] at h
  rcases lt_trichotomy X Y with c | c | c
  · exact absurd (h.1.1 c) (lt_irrefl _)
  · exact c
  · exact absurd (h.2.1 c) (lt_irrefl _)

theorem Root.exists (ha : 0 < a) (hb : 0 < b) (p0 : 0 < p) (p1 : p < 1) : ∃ X, Root a b p X := by
  have key : ∀ {a b p : ℝ}, 0 < a → 0 < b → 0 < p → ∃ u, 0 < u ∧ u < 1 / 2 ∧ betainc a b u < p := fun {a b p} ha hb p0 => by
    have c := inc_cont (b := b) ha (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 ⟨le_rfl, by norm_num⟩
    have z : betainc a b 0 = 0 := by simp [betainc]
    have c' : Filter.Tendsto (fun x => betainc a b x) (nhdsWithin 0 (Ioo 0 (1 / 2))) (nhds 0) := by
      have := c.mono_left (nhdsWithin_mono 0 (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1 / 2)))
      simp only [z] at this; exact this
    have : (nhdsWithin (0 : ℝ) (Ioo 0 (1 / 2))).NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
    obtain ⟨u, h1, h2⟩ := ((c'.eventually (gt_mem_nhds p0)).and self_mem_nhdsWithin).exists
    exact ⟨u, h2.1, h2.2, h1⟩
  obtain ⟨u, u0, u1, hu⟩ := key ha hb p0
  obtain ⟨v, v0, v1, hv⟩ := key hb ha (by linarith only [p1] : 0 < 1 - p)
  have hv' : p < betainc a b (1 - v) := by
    have := betainc_add_betainc hb ha v0.le (by linarith only [v1]); linarith only [this, hv]
  obtain ⟨X, hX, e⟩ := intermediate_value_Icc (by linarith only [u1, v1] : u ≤ 1 - v) (f := fun t => betainc a b t)
    (fun t ht => (inc_der ha (u0.trans_le ht.1) (by linarith only [ht.2, v0])).continuousAt.continuousWithinAt) ⟨hu.le, hv'.le⟩
  exact ⟨X, u0.trans_le hX.1, by linarith only [hX.2, v0], e⟩

end Mathri.Special.BetaincInv
