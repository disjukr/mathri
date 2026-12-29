/-
The recessive solution below the transition: with `y → 0` and `d = x·y' → 0` at 0, the quotient `y/(a·W)`, `a = √u·e^(-η)`, changes by at most
about `K·g/(3W)` on `(0, e]` (`rec_near`), and `|x·y'| ≥ r·|y|` (`rec_d`).
-/
module

public import Mathri.Special.BesselN.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Filter Topology

variable {n e K : ℝ} {y d W W₁ W₂ : ℝ → ℝ}

theorem mono_of {f f' : ℝ → ℝ} {l r : ℝ} (hf : ∀ t, l < t → t ≤ r → HasDerivAt f (f' t) t) (h0 : ∀ t, l < t → t ≤ r → 0 ≤ f' t)
    {s t : ℝ} (h1 : l < s) (h2 : s ≤ t) (h3 : t ≤ r) : f s ≤ f t :=
  monotoneOn_of_deriv_nonneg (convex_Icc s t) (fun u hu => (hf u (h1.trans_le hu.1) (hu.2.trans h3)).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (h1.trans_le (interior_subset hu).1) ((interior_subset hu).2.trans h3)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu := interior_subset hu
      rw [(hf u (h1.trans_le hu.1) (hu.2.trans h3)).deriv]; exact h0 u (h1.trans_le hu.1) (hu.2.trans h3)) ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2

/-- A function increasing on `(0, x]` with the limit 0 at 0. -/
theorem nonneg_of_lim {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hf : ∀ t, 0 < t → t ≤ x → HasDerivAt f (f' t) t) (h0 : ∀ t, 0 < t → t ≤ x → 0 ≤ f' t)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 0)) : 0 ≤ f x := by
  refine le_of_tendsto hl ?_
  filter_upwards [Ioc_mem_nhdsGT hx] with t ht
  exact mono_of hf h0 ht.1 ht.2 le_rfl

private theorem lim_x {f : ℝ → ℝ} (h : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- `|x·y'| ≥ r·|y|`, and `|y|` increases. -/
theorem rec_d (h : Along (-1) n e K y d W W₁ W₂ (0 < ·)) (ly : Tendsto y (𝓝[>] 0) (𝓝 0)) (ld : Tendsto d (𝓝[>] 0) (𝓝 0)) {x : ℝ} (h1 : 0 < x) (h2 : x ≤ e) :
    rE n x * |y x| ≤ |d x| ∧ ∀ t, 0 < t → t ≤ x → |y t| ≤ |y x| := by
  have M : ∀ x, 0 < x → x ≤ e → 0 ≤ y x * d x := fun x h1 h2 => nonneg_of_lim (f := fun t => y t * d t)
    (f' := fun t => d t / t * d t + y t * (rE n t ^ 2 * y t / t)) h1 (fun t a b => (h.hy t a (b.trans h2)).mul (h.hd t a (b.trans h2)))
    (fun t a b => by
      have : d t / t * d t + y t * (rE n t ^ 2 * y t / t) = (d t ^ 2 + rE n t ^ 2 * y t ^ 2) / t := by ring
      rw [this]; positivity) (by simpa using ly.mul ld)
  have H := nonneg_of_lim (f := fun t => d t ^ 2 - (n ^ 2 - t ^ 2) * y t ^ 2) (f' := fun t => 2 * t * y t ^ 2) h1
    (fun t a b => by
      have b := b.trans h2
      refine (((h.hd t a b).fun_pow 2).sub (((hasDerivAt_pow 2 t).const_sub (n ^ 2)).mul ((h.hy t a b).fun_pow 2))).congr_deriv ?_
      rw [rE_sq a (b.trans_lt h.en)]; push_cast; ring)
    (fun t a b => by positivity)
    (by simpa using (ld.pow 2).sub ((lim_x (f := fun t => n ^ 2 - t ^ 2) (by fun_prop)).mul (ly.pow 2)))
  constructor
  · have r0 := rE_pos h1 (h2.trans_lt h.en)
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [mul_pow, sq_abs, sq_abs, rE_sq h1 (h2.trans_lt h.en)]
    linarith only [H]
  · intro t a b
    refine abs_le_of_sq_le_sq ?_ (abs_nonneg _) |>.trans_eq rfl
    rw [sq_abs]
    exact mono_of (f := fun t => y t ^ 2) (l := 0) (r := x) (fun s a b => (h.hy s a (b.trans h2)).fun_pow 2)
      (fun s a b => by
        have : ((2 : ℕ) : ℝ) * y s ^ (2 - 1) * (d s / s) = 2 * (y s * d s) / s := by push_cast; ring
        rw [this]; exact div_nonneg (mul_nonneg zero_le_two (M s a (b.trans h2))) a.le) a b le_rfl

theorem a_lim (n0 : 0 < n) : Tendsto (aE (-1) n) (𝓝[>] 0) (𝓝 0) := by
  have r : Continuous (rE n) := by unfold rE; fun_prop
  have r0 : rE n 0 = n := by simp [rE, Real.sqrt_sq n0.le]
  have l1 := lim_x r
  rw [r0] at l1
  have l2 := (l1.const_add n).log (by positivity)
  have l3 : Tendsto (etaE n) (𝓝[>] 0) atTop :=
    ((l2.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).const_mul_atTop n0).atTop_add l1.neg |>.congr fun t => by
      simp only [etaE, Function.comp]; ring
  have l4 := Real.tendsto_exp_neg_atTop_nhds_zero.comp l3
  have l5 := ((tendsto_const_nhds (x := (1 : ℝ))).div l1 n0.ne').sqrt
  have := l5.mul l4
  rw [mul_zero] at this
  refine this.congr fun t => ?_
  simp only [aE, Function.comp, neg_one_mul, Pi.div_apply]

theorem k_lim (n0 : 0 < n) : Tendsto (kE n) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (gE n) (𝓝[>] 0) (𝓝 (n ^ 2 / n ^ 3)) ∧ Tendsto (wE n) (𝓝[>] 0) (𝓝 1) := by
  have r : Continuous (rE n) := by unfold rE; fun_prop
  have r0 : rE n 0 = n := by simp [rE, Real.sqrt_sq n0.le]
  have l1 := lim_x r
  rw [r0] at l1
  have w : Tendsto (wE n) (𝓝[>] 0) (𝓝 1) := by
    have := lim_x (f := wE n) (by unfold wE; fun_prop)
    simpa [wE] using this
  refine ⟨?_, (tendsto_const_nhds).div (l1.pow 3) (by positivity), w⟩
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub w).div w one_ne_zero
  rw [sub_self, zero_div] at this
  exact this

theorem rec_z (h : Along (-1) n e K y d W W₁ W₂ (0 < ·)) (ly : Tendsto y (𝓝[>] 0) (𝓝 0)) (ld : Tendsto d (𝓝[>] 0) (𝓝 0))
    (lz : Tendsto (zE (-1) n y d W W₁) (𝓝[>] 0) (𝓝 0)) {x : ℝ} (h1 : 0 < x) (h2 : x ≤ e) :
    |zE (-1) n y d W W₁ x| ≤ K * |y x| * (aE (-1) n x * kE n x * gE n x) := by
  have n0 : 0 < n := h1.trans (h2.trans_lt h.en)
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR x h1 h2)
  have L : Tendsto (fun t => aE (-1) n t * kE n t * gE n t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((a_lim n0).mul (k_lim n0).1).mul (k_lim n0).2.1
  have D : ∀ t, 0 < t → t ≤ x → HasDerivAt (fun t => aE (-1) n t * kE n t * gE n t)
      (aE (-1) n t * kE n t * gE n t * (kE n t / 2 + rE n t + 2 / wE n t + 3 * kE n t) / t) t := fun t a b => by
    have b := b.trans_lt (h2.trans_lt h.en)
    refine (((aE_has (-1) a b).mul (kE_has a b)).mul (gE_has a b)).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ K * |y x| * (aE (-1) n x * kE n x * gE n x) - s * zE (-1) n y d W W₁ x := fun s hs =>
    nonneg_of_lim (f := fun t => K * |y x| * (aE (-1) n t * kE n t * gE n t) - s * zE (-1) n y d W W₁ t) h1
      (fun t a b => ((D t a b).const_mul (K * |y x|)).sub ((h.z_has a (b.trans h2)).const_mul s))
      (fun t a b => by
        have tn := b.trans_lt (h2.trans_lt h.en)
        have z := h.z_le a (b.trans h2) ((rec_d h ly ld h1 h2).2 t a b)
        have e2 := le_abs_self (s * (-(y t * (aE (-1) n t * (kE n t / wE n t) * resE (-1) (wE n t) (gE n t) (W t) (W₁ t) (W₂ t))) / t))
        rw [abs_mul, hs, one_mul] at e2
        have z := e2.trans z
        refine sub_nonneg.2 (z.trans ?_)
        rw [← mul_div_assoc (K * |y x|)]
        refine div_le_div_of_nonneg_right ?_ a.le
        have k0 := kE_pos a tn; have w0 := wE_pos a tn; have g0 := gE_pos a tn; have r0 := rE_pos a tn; have a0 := aE_pos (-1) a tn
        have e1 : kE n t / wE n t = kE n t * gE n t * rE n t := by
          rw [div_eq_iff w0.ne']; linear_combination -kE n t * wgr a tn
        have : 0 ≤ K * |y x| * (aE (-1) n t * kE n t * gE n t * (kE n t / 2 + 2 / wE n t + 3 * kE n t)) := by positivity
        rw [e1]; linarith only [this])
      (by simpa using (L.const_mul (K * |y x|)).sub (lz.const_mul s))
  rw [abs_le]
  constructor
  · linarith only [key (-1) (by simp)]
  · linarith only [key 1 (by simp)]

/-- The quotient by the form, against its value at `e`. -/
theorem rec_near (h : Along (-1) n e K y d W W₁ W₂ (0 < ·)) (ly : Tendsto y (𝓝[>] 0) (𝓝 0)) (ld : Tendsto d (𝓝[>] 0) (𝓝 0))
    (lz : Tendsto (zE (-1) n y d W W₁) (𝓝[>] 0) (𝓝 0)) {m : ℝ} (m0 : 0 < m) (hm : ∀ t, 0 < t → t ≤ e → m ≤ W t) {c E q : ℝ}
    (he : |y e / (aE (-1) n e * W e) - c| ≤ E) (hq : K / (3 * m) * gE n e ≤ q) (q1 : q < 1) {x : ℝ} (h1 : 0 < x) (h2 : x ≤ e) :
    |y x / (aE (-1) n x * W x) - c| ≤ E + (|c| + E) / (1 - q) * q := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h.hR x h1 h2)
  have := quot_var (f := fun x => y x / (aE (-1) n x * W x)) (P := fun _ => 0) (P' := fun _ => 0) (Q := fun x => K / (3 * m) * gE n x)
    (Q' := fun x => K / (3 * m) * (kE n x * (3 * gE n x) / x)) h2 (fun t a b => h.q_has (h1.trans_le a) b) (fun t _ _ => hasDerivAt_const t 0)
    (fun t a b => (gE_has (h1.trans_le a) (b.trans_lt h.en)).const_mul _) (fun _ _ _ => le_rfl)
    (fun t a b => by
      have a := h1.trans_le a; have tn := b.trans_lt h.en
      have := kE_pos a tn; have := gE_pos a tn; positivity)
    (fun M hM t a b => by
      have hM := hM t a b
      have a := h1.trans_le a; have tn := b.trans_lt h.en
      have k0 := kE_pos a tn; have g0 := gE_pos a tn; have a0 := aE_pos (-1) a tn; have w0 := h.hW t a b
      have z := rec_z h ly ld lz a b
      have f0 : 0 < aE (-1) n t * W t := by positivity
      rw [abs_div, abs_of_pos f0, div_le_iff₀ f0] at hM
      rw [zero_add, abs_div, abs_div, abs_of_pos a, abs_of_pos (by positivity : 0 < (aE (-1) n t * W t) ^ 2)]
      rw [show M * (K / (3 * m) * (kE n t * (3 * gE n t) / t)) = M * K * kE n t * gE n t / m / t by field_simp]
      refine div_le_div_of_nonneg_right ?_ a.le
      rw [div_le_div_iff₀ (by positivity) m0]
      have M0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hM) f0
      have s1 := mul_le_mul_of_nonneg_right z m0.le
      have s2 := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ K * (aE (-1) n t * kE n t * gE n t) * m)
      have s3 := mul_le_mul_of_nonneg_left (hm t a b) (by positivity : 0 ≤ M * K * kE n t * gE n t * (aE (-1) n t ^ 2 * W t))
      linarith only [s1, s2, s3])
    (p := 0) (by simp) (q := q) (by
      have : 0 ≤ K / (3 * m) * gE n x := by have := gE_pos h1 (h2.trans_lt h.en); positivity
      linarith only [this, hq]) q1 he
  simpa using this.1

end Mathri.Special.BesselN
