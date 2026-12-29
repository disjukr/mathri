/-
`Y_v` at small `x` from a checked row of `Mathri.Special.BesselJV.SmallRow`: with `t = x/2`, `y = t²`, `v = m + μ`,
`t^v·Y_v = (-1)^m·Σ (-y)^j·c_j(s) + t^v·(μ·cot(πμ))·J_v·Λ` within `rowE` (`yV_row`), at integers too (`yV_row0`), and the same for `J_v` (`jV_row`).
-/
module

public import Mathri.Special.BesselJV.SmallRow
import Mathri.Special.BesselJV.Ord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Filter Topology Mathri.Special.BesselN Mathri.Special.BesselV

variable {μ s : ℝ} {P Q : List (List ℤ)} {S : List ℤ} {σ : ℤ} {m : ℕ}

/-- `μ·cot(πμ)`. -/
noncomputable def cC (μ : ℝ) : ℝ := if μ = 0 then 1 / Real.pi else μ * (Real.cos (Real.pi * μ) / Real.sin (Real.pi * μ))

/-- What the row is to say of `Y_v`. -/
noncomputable def yF (L : List (List ℤ × ℕ)) (m : ℕ) (μ s x : ℝ) : ℝ :=
  (x / 2) ^ (m + μ) * yV (m + μ) x - ((-1) ^ m * suV s (x ^ 2 / 4) 0 L + (x / 2) ^ (m + μ) * (cC μ * (jV (m + μ) x * lam μ (x / 2))))

theorem yV_row (H : Side μ s P Q S) (hσ : 2 * μ = σ * s) {L : List (List ℤ × ℕ)} (h : rowOK P Q S σ m 0 L = true) (hm : m ≤ L.length) {x : ℝ} {Y : ℚ}
    (hx : 0 < x) (yY : x ^ 2 / 4 ≤ Y) (hY : 4 * Y ≤ (L.length - m + 1 : ℚ) * (L.length + 1)) : |yF L m μ s x| ≤ rowE m Y L := by
  have r := row_err H hσ h hm (by positivity) yY hY
  have sn : Real.sin (Real.pi * μ) ≠ 0 := fun e => by
    have := H.sn
    rw [e, abs_zero] at this
    exact absurd H.s0 (not_lt.2 this)
  have μ0 : μ ≠ 0 := fun e => sn (by rw [e, mul_zero, Real.sin_zero])
  have t0 := half_pos hx
  have k : (x / 2) ^ (m + μ) * (x / 2) ^ (-(m + μ)) = 1 := by rw [← Real.rpow_add t0, add_neg_cancel, Real.rpow_zero]
  rw [yF, yV_form m sn hx, cC, ite_eq_right μ0, ← abs_neg]
  refine le_trans (le_of_eq (congrArg _ ?_)) r
  linear_combination (-(hN m μ (x ^ 2 / 4) / Real.sin (Real.pi * μ))) * k

theorem cC_lim : Tendsto cC (𝓝[≠] 0) (𝓝 (cC 0)) := by
  have d : HasDerivAt (fun μ : ℝ => Real.sin (Real.pi * μ)) Real.pi 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin
    simpa using this
  have q := hasDerivAt_iff_tendsto_slope.1 d
  have c : Tendsto (fun μ : ℝ => Real.cos (Real.pi * μ)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun μ : ℝ => Real.cos (Real.pi * μ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have t := c.div q Real.pi_ne_zero
  rw [cC, ite_eq_left rfl]
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have h : μ ≠ 0 := hμ
  rw [cC, ite_eq_right h, Pi.div_apply, slope_def_field, mul_zero, Real.sin_zero, sub_zero, sub_zero, div_div_eq_mul_div]; ring

theorem lam_lim {t : ℝ} (ht : 0 < t) : Tendsto (fun μ => lam μ t) (𝓝[≠] 0) (𝓝 (lam 0 t)) := by
  have d : HasDerivAt (fun μ : ℝ => t ^ (-2 * μ)) (-2 * Real.log t) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).const_rpow ht
    simpa [mul_comm] using this
  have q := (hasDerivAt_iff_tendsto_slope.1 d).neg
  rw [show lam 0 t = -(-2 * Real.log t) by rw [lam, neg_zero, phi, ite_eq_left rfl]; ring]
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have h : μ ≠ 0 := hμ
  rw [lam, phi, ite_eq_right (neg_ne_zero.2 h), slope_def_field, mul_zero, Real.rpow_zero, sub_zero, show 2 * -μ = -2 * μ by ring]
  field_simp; ring

private theorem suV_cont (y : ℝ) : ∀ (L : List (List ℤ × ℕ)) (j : ℕ), Continuous fun s => suV s y j L
  | [], _ => by simp only [suV]; exact continuous_const
  | h :: L, j => by
    have e : ∀ p : List ℤ, Continuous fun s : ℝ => ev1 s p := fun p => by
      induction p with
      | nil => simp only [ev1]; exact continuous_const
      | cons c p ih => simp only [ev1]; exact continuous_const.add (continuous_id.mul ih)
    simp only [suV, coV]
    exact (continuous_const.mul ((e h.1).div_const _)).add (suV_cont y L (j + 1))

/-- **At integers**, from positive `μ` as well as from negative ones. -/
theorem yV_row0 {L : List (List ℤ × ℕ)} {x B : ℝ} (hx : 0 < x) (hσ : σ ≠ 0) (h : ∀ s : ℝ, 0 < s → s ≤ 1 → |yF L m (σ * s / 2) s x| ≤ B) :
    |yF L m 0 0 x| ≤ B := by
  have t0 := half_pos hx
  have z : Tendsto (fun s : ℝ => (σ : ℝ) * s / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s : ℝ => (σ : ℝ) * s / 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : (0 : ℝ) < s := hs
      have : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
      exact div_ne_zero (mul_ne_zero this hs.ne') two_ne_zero
  have v0 : Tendsto (fun μ : ℝ => (m : ℝ) + μ) (𝓝[≠] 0) (𝓝[≠] (m : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun μ : ℝ => (m : ℝ) + μ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ hμ e
      exact hμ (add_eq_left.1 e)
  have p : Tendsto (fun μ : ℝ => (x / 2) ^ ((m : ℝ) + μ)) (𝓝[≠] 0) (𝓝 ((x / 2) ^ ((m : ℝ) + 0))) := by
    have : Continuous fun μ : ℝ => (x / 2) ^ ((m : ℝ) + μ) := Continuous.rpow continuous_const (by fun_prop) fun _ => .inl t0.ne'
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have y := (yV_lim m hx).comp v0
  have j := ((jV_lim m hx).mono_left nhdsWithin_le_nhds).comp v0
  have u : Tendsto (fun s => suV s (x ^ 2 / 4) 0 L) (𝓝[>] 0) (𝓝 (suV 0 (x ^ 2 / 4) 0 L)) :=
    ((suV_cont _ L 0).tendsto 0).mono_left nhdsWithin_le_nhds
  have a := (p.mul y).comp z
  have b := (p.mul (cC_lim.mul (j.mul (lam_lim t0)))).comp z
  have t := (a.sub ((u.const_mul ((-1) ^ m)).add b)).abs
  have t' : Tendsto (fun s : ℝ => |yF L m (σ * s / 2) s x|) (𝓝[>] 0) (𝓝 |yF L m 0 0 x|) := by
    refine (t.congr fun s => ?_).trans (le_of_eq ?_)
    · simp only [yF, Function.comp]
    · rw [yF, add_zero]
  refine le_of_tendsto t' ?_
  have : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
  filter_upwards [this] with s hs using h s hs.1 hs.2

/-! ## `J_v` -/

/-- `gE v (-y)` from the table. -/
noncomputable def jS (P : List (List ℤ)) (m : ℕ) (s y : ℝ) (I : ℕ) : ℝ :=
  ∑ i ∈ range I, (-y) ^ i * (ev1 s (P.getD (m + i) []) / 2 ^ SD / ((i.factorial : ℝ) * (m + i).factorial))

def jE (m : ℕ) (Y : ℚ) (I : ℕ) : ℚ :=
  ∑ i ∈ range I, 1 / 2 ^ 48 * (2 * (m + i : ℕ) + 1) / ((i.factorial : ℚ) * (m + i).factorial) * Y ^ i + 4 * (m + I + 1) / ((I.factorial : ℚ) * (m + I).factorial) * Y ^ I

theorem jV_row (H : Side μ s P Q S) {I : ℕ} (hI : m + I ≤ P.length) {x : ℝ} {Y : ℚ} (hx : 0 < x) (yY : x ^ 2 / 4 ≤ Y)
    (hY : 4 * Y ≤ (I + 1 : ℚ) * (m + I + 1)) : |jS P m s (x ^ 2 / 4) I - (x / 2) ^ (-(m + μ)) * jV (m + μ) x| ≤ jE m Y I := by
  have t0 := half_pos hx
  have k : (x / 2) ^ (-(m + μ)) * jV (m + μ) x = gE (m + μ) (-(x ^ 2 / 4)) := by
    rw [jV, ← mul_assoc, ← Real.rpow_add t0, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [k]
  set y := x ^ 2 / 4 with hy
  have y0 : 0 ≤ y := by positivity
  have hY' : 4 * (Y : ℝ) ≤ (I + 1 : ℝ) * (m + I + 1) := by exact_mod_cast hY
  have m2 : |μ| ≤ 1 / 2 := by linarith only [H.mu, H.s1]
  set f : ℕ → ℝ := fun i => (-y) ^ i * (gh (m + i) μ / ((i.factorial : ℝ) * (m + i).factorial)) with hf
  have hs : HasSum f (gE (m + μ) (-y)) := by
    have h := (gc_summable (m + μ) (-y)).hasSum
    rw [show ∑' k, gc (m + μ) k * (-y) ^ k = gE (m + μ) (-y) from (gE_eq _ _).symm] at h
    refine h.congr_fun fun i => ?_
    simp only [hf, gc, gh]; push_cast
    rw [show (m : ℝ) + μ + i + 1 = μ + (m + i) + 1 by ring]
    have : (((m + i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have gb : ∀ i : ℕ, |gh i μ| ≤ 2 * (i + 1) := fun i => by
    have a := abs_le.1 (gh_near m2 H.mu.le H.p0 i)
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have b := mul_le_mul_of_nonneg_left H.s1 (by positivity : (0 : ℝ) ≤ 2 * i + 1)
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b, i0]
  set b : ℕ → ℝ := fun i => 2 * (m + i + 1) / ((i.factorial : ℝ) * (m + i).factorial) * y ^ i with hb
  have step : ∀ k, b (I + k) ≤ b I * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have c0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have c1 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
      have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      set i := I + k with hi
      have ci : (i : ℝ) = I + k := by rw [hi]; push_cast; ring
      have q : 4 * y ≤ (i + 1) * (m + i + 1) := (by linarith only [hY', yY] : 4 * y ≤ (I + 1) * (m + I + 1)).trans
        (by rw [ci]; exact mul_le_mul (by linarith only [c2]) (by linarith only [c2]) (by positivity) (by positivity))
      have e : b (i + 1) = b i * ((m + i + 2) / (m + i + 1) * (y / ((i + 1) * (m + i + 1)))) := by
        rw [hb]; simp only
        rw [show m + (i + 1) = m + i + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]; push_cast; field_simp; ring
      have r : (m + i + 2 : ℝ) / (m + i + 1) * (y / ((i + 1) * (m + i + 1))) ≤ 1 / 2 := by
        have r1 : (m + i + 2 : ℝ) / (m + i + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [c0, c1, c2, ci]
        have r2 : y / ((i + 1) * (m + i + 1) : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith only [q]
        exact (mul_le_mul r1 r2 (by positivity) (by norm_num)).trans (by norm_num)
      have b0 : 0 ≤ b i := by rw [hb]; positivity
      rw [show I + (k + 1) = i + 1 by rw [hi]; ring, e, pow_succ, ← mul_assoc (b I)]
      exact mul_le_mul ih r (by positivity) (b0.trans ih)
  have g : HasSum (fun k : ℕ => b I * (1 / 2) ^ k) (b I * 2) := by
    have := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (b I)
    norm_num at this ⊢; exact this
  have tl := ((hasSum_nat_add_iff' I).2 hs).norm_le_of_bounded g fun k => by
    refine le_trans ?_ (step k)
    rw [show k + I = I + k by ring, hf, hb, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg y0, mul_comm, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((I + k).factorial : ℝ) * (m + (I + k)).factorial)]
    have := gb (m + (I + k))
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
    refine this.trans (le_of_eq ?_); push_cast; ring
  rw [Real.norm_eq_abs] at tl
  have hd : |jS P m s y I - ∑ i ∈ range I, f i| ≤ ∑ i ∈ range I, 1 / 2 ^ 48 * (2 * ((m + i : ℕ) : ℝ) + 1) / ((i.factorial : ℝ) * (m + i).factorial) * (Y : ℝ) ^ i := by
    rw [jS, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have l : m + i < P.length := by have := mem_range.1 hi; omega
    have p := (H.hP (m + i) _ (List.getElem?_eq_getElem l)).1
    rw [List.getD_eq_getElem _ _ l, hf, ← mul_sub, ← sub_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg y0, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (i.factorial : ℝ) * (m + i).factorial), mul_comm]
    refine mul_le_mul (div_le_div_of_nonneg_right (p.trans (mul_le_of_le_one_right (by positivity) H.s1)) (by positivity)) (pow_le_pow_left₀ y0 yY i)
      (by positivity) (by positivity)
  have e : b I * 2 ≤ 4 * (m + I + 1) / ((I.factorial : ℝ) * (m + I).factorial) * (Y : ℝ) ^ I := by
    rw [hb, show 2 * ((m : ℝ) + I + 1) / ((I.factorial : ℝ) * (m + I).factorial) * y ^ I * 2 = 4 * (m + I + 1) / ((I.factorial : ℝ) * (m + I).factorial) * y ^ I by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 yY I) (by positivity)
  have t1 := abs_le.1 tl; have t2 := abs_le.1 hd
  rw [jE]; push_cast at t2 ⊢
  rw [abs_le]; constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, e]

end Mathri.Special.BesselJV
