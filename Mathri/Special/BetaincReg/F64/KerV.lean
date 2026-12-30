/-
Lower bounds of `I_y(B, A)`, for the error against `1 - V` where `V = I_x(A, B)` is returned: at least `I_y(1, A)^B` for `B ≤ 1` (`inc_pow_le`),
and at least `1/2` from the mean `B/(A+B)` on for `1 ≤ B < A` (`inc_mean`: the median is below the mean). `amp1`, `amp2`, `ampB`: `V` over `1 - V`.
-/
module

public import Mathri.Special.BetaincReg.F64.KerI
import Mathri.Special.BetaincReg.F64.KerZ
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set

variable {A B y : ℝ}

theorem inc_zero : betainc B A 0 = 0 := by
  unfold betainc; rw [intervalIntegral.integral_same, zero_div]

/-- Continuous on the whole interval. -/
theorem inc_cont1 (hA : 0 < A) (hB : 0 < B) : ContinuousOn (fun t => betainc B A t) (Icc 0 1) := by
  intro t ht
  by_cases c : t ≤ 1 / 2
  · have h := inc_cont (b := A) (x0 := 3 / 4) hB (by norm_num) (by norm_num)
    exact (h t ⟨ht.1, by linarith only [c]⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio (3 / 4), isOpen_Iio, by simp only [mem_Iio]; linarith only [c], fun z hz => ⟨hz.2.1, le_of_lt hz.1⟩⟩)
  · have h := inc_cont (a := A) (b := B) (x0 := 3 / 4) hA (by norm_num) (by norm_num)
    have g : ContinuousWithinAt (fun t => 1 - betainc A B (1 - t)) (Icc 0 1) t := by
      refine continuousWithinAt_const.sub ?_
      have k : ContinuousWithinAt (fun x => betainc A B x) (Icc 0 (3 / 4)) (1 - t) := h (1 - t) ⟨by linarith only [ht.2], by linarith only [c]⟩
      have o : ContinuousWithinAt (fun t : ℝ => 1 - t) (Icc 0 1 ∩ Ioi (1 / 4)) t := (continuous_const.sub continuous_id).continuousWithinAt
      have := k.comp o (fun z hz => ⟨by linarith only [hz.1.2], by have := hz.2; simp only [mem_Ioi] at this; linarith only [this]⟩)
      exact this.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith only [c]))))
    refine g.congr (fun z hz => ?_) ?_
    · have := betainc_add_betainc hB hA hz.1 hz.2; linarith only [this]
    · have := betainc_add_betainc hB hA ht.1 ht.2; linarith only [this]

/-- The power of `I_y(1, A)`. -/
noncomputable def pw (A y : ℝ) : ℝ := 1 - (1 - y) ^ A

private theorem pw_star (hA : 1 ≤ A) {z : ℝ} (h0 : 0 < y) (hz : y ≤ z) (z1 : z ≤ 1) : pw A z / z ≤ pw A y / y := by
  have z0 : 0 < z := lt_of_lt_of_le h0 hz
  have c := (convexOn_rpow hA).2 (by simp : (1 : ℝ) ∈ Ici 0) (by simp only [mem_Ici]; linarith only [z1] : 1 - z ∈ Ici 0)
    (by rw [sub_nonneg, div_le_one z0]; exact hz : 0 ≤ 1 - y / z) (by positivity : 0 ≤ y / z) (by ring)
  simp only [smul_eq_mul, mul_one, Real.one_rpow] at c
  rw [show 1 - y / z + y / z * (1 - z) = 1 - y by field_simp; ring] at c
  rw [div_le_div_iff₀ z0 h0]
  unfold pw
  have := mul_le_mul_of_nonneg_right c z0.le
  have e : (1 - y / z + y / z * (1 - z) ^ A) * z = z - y + y * (1 - z) ^ A := by field_simp
  rw [e] at this
  linarith only [this]

theorem pw_pos (hA : 1 ≤ A) (h0 : 0 < y) (h1 : y ≤ 1) : 0 < pw A y := by
  have := Real.rpow_lt_one (by linarith only [h1] : 0 ≤ 1 - y) (by linarith only [h0]) (by linarith only [hA] : 0 < A)
  unfold pw; linarith only [this]

theorem inc_pow_le (hA : 1 ≤ A) (hB : 0 < B) (B1 : B ≤ 1) (h0 : 0 < y) (h1 : y < 1) : pw A y ^ B ≤ betainc B A y := by
  have A0 : 0 < A := by linarith only [hA]
  have β0 := ProbabilityTheory.beta_pos hB A0
  obtain ⟨β, hβ⟩ : ∃ β, β = ProbabilityTheory.beta B A := ⟨_, rfl⟩
  rw [← hβ] at β0
  -- the sign of the derivative
  let k : ℝ → ℝ := fun t => 1 / β - A * B * (pw A t / t) ^ (B - 1)
  have der : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => betainc B A t - pw A t ^ B) (t ^ (B - 1) * (1 - t) ^ (A - 1) * k t) t := by
    intro t ht
    have y0 : 0 < 1 - t := by linarith only [ht.2]
    have p := pw_pos hA ht.1 ht.2.le
    have d1 := hasDerivAt_betainc_right (b := A) hB ht.1 ht.2
    rw [← hβ] at d1
    have d2 : HasDerivAt (fun t => pw A t) (A * (1 - t) ^ (A - 1)) t := by
      have := (((hasDerivAt_id t).const_sub 1).rpow_const (p := A) (.inl y0.ne')).const_sub 1
      refine this.congr_deriv ?_
      simp only [id]; ring
    refine (d1.sub (d2.rpow_const (p := B) (.inl p.ne'))).congr_deriv ?_
    simp only [k]
    rw [Real.div_rpow p.le ht.1.le]
    have := (Real.rpow_pos_of_pos ht.1 (B - 1)).ne'
    field_simp
  have cont : ContinuousOn (fun t => betainc B A t - pw A t ^ B) (Icc 0 1) := by
    refine (inc_cont1 A0 hB).sub ?_
    unfold pw
    exact ((continuous_const.sub ((continuous_const.sub continuous_id).rpow_const fun _ => .inr A0.le)).rpow_const fun _ => .inr hB.le).continuousOn
  have mono : ∀ {s t : ℝ}, 0 < s → s ≤ t → t ≤ 1 → k t ≤ k s := by
    intro s t s0 st t1
    have h := pw_star hA s0 st t1
    have p : 0 < pw A t / t := div_pos (pw_pos hA (by linarith only [s0, st]) t1) (by linarith only [s0, st])
    have := Real.rpow_le_rpow_of_nonpos p h (by linarith only [B1] : B - 1 ≤ 0)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ A * B)
    simp only [k]; linarith only [this]
  have w : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ t ^ (B - 1) * (1 - t) ^ (A - 1) := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith only [ht.2]) _)
  rw [← sub_nonneg]
  rcases le_total 0 (k y) with c | c
  · have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) (cont.mono (Icc_subset_Icc_right h1.le))
      (f' := fun t => t ^ (B - 1) * (1 - t) ^ (A - 1) * k t) (fun t ht => by
        rw [interior_Icc] at ht; exact (der t ⟨ht.1, by linarith only [ht.2, h1]⟩).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact mul_nonneg (w t ⟨ht.1, by linarith only [ht.2, h1]⟩) (c.trans (mono ht.1 ht.2.le h1.le)))
      (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
    simp only [inc_zero, pw, sub_zero, Real.one_rpow, sub_self, Real.zero_rpow hB.ne'] at this
    exact this
  · have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y 1) (cont.mono (Icc_subset_Icc_left h0.le))
      (f' := fun t => t ^ (B - 1) * (1 - t) ^ (A - 1) * k t) (fun t ht => by
        rw [interior_Icc] at ht; exact (der t ⟨by linarith only [ht.1, h0], ht.2⟩).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact mul_nonpos_of_nonneg_of_nonpos (w t ⟨by linarith only [ht.1, h0], ht.2⟩) ((mono h0 ht.1.le ht.2.le).trans c))
      (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le) h1.le
    simp only [betainc_one hB A0, pw, sub_self, Real.zero_rpow A0.ne', sub_zero, Real.one_rpow] at this
    exact this

/-! ## The median is below the mean -/

/-- The density without its constant. -/
noncomputable def dE (A B t : ℝ) : ℝ := t ^ (B - 1) * (1 - t) ^ (A - 1)

/-- One change of sign: from `m`, the density on the left is above the one on the right, then below. -/
private theorem cross (hB : 1 ≤ B) (hAB : B < A) {m : ℝ} (hm : m = B / (A + B)) :
    ∃ s0, 0 < s0 ∧ s0 ≤ m ∧ ∀ s, 0 < s → s < m → 0 ≤ (s0 - s) * (dE A B (m - s) - dE A B (m + s)) := by
  have B0 : 0 < B := by linarith only [hB]
  have A0 : 0 < A := by linarith only [hB, hAB]
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m < 1 / 2 := by rw [hm, div_lt_div_iff₀ (by linarith only [A0, B0]) (by norm_num)]; linarith only [hAB]
  have mE : (A + B) * m = B := by rw [hm]; field_simp
  let q : ℝ → ℝ := fun s => (B - 1) * (Real.log (m - s) - Real.log (m + s)) + (A - 1) * (Real.log (1 - m + s) - Real.log (1 - m - s))
  let P : ℝ := m * (1 - m) * (1 - 2 * m)
  let Q : ℝ := A - 1 - B + 2 * m
  have P0 : 0 < P := mul_pos (mul_pos m0 (by linarith only [m1])) (by linarith only [m1])
  have dq : ∀ s, 0 ≤ s → s < m → HasDerivAt q (2 * (P - Q * s ^ 2) / ((m - s) * (m + s) * ((1 - m + s) * (1 - m - s)))) s := fun s h0 h1 => by
    have a1 : 0 < m - s := by linarith only [h1]
    have a2 : 0 < m + s := by linarith only [h0, m0]
    have a3 : 0 < 1 - m + s := by linarith only [h0, m1]
    have a4 : 0 < 1 - m - s := by linarith only [h1, m1]
    have b1 := ((hasDerivAt_id s).const_sub m).log a1.ne'
    have b2 := ((hasDerivAt_id s).const_add m).log a2.ne'
    have b3 := ((hasDerivAt_id s).const_add (1 - m)).log a3.ne'
    have b4 := ((hasDerivAt_id s).const_sub (1 - m)).log a4.ne'
    refine (((b1.sub b2).const_mul (B - 1)).add ((b3.sub b4).const_mul (A - 1))).congr_deriv ?_
    simp only [id, P, Q]
    have a1 := a1.ne'
    have a2 := a2.ne'
    have a3 := a3.ne'
    have a4 := a4.ne'
    field_simp
    linear_combination (2 * m - 2 * m ^ 2 + 2 * s ^ 2 : ℝ) * mE
  have den : ∀ s, 0 ≤ s → s < m → 0 < (m - s) * (m + s) * ((1 - m + s) * (1 - m - s)) := fun s h0 h1 =>
    mul_pos (mul_pos (by linarith only [h1]) (by linarith only [h0, m0])) (mul_pos (by linarith only [h0, m1]) (by linarith only [h1, m1]))
  have q0 : q 0 = 0 := by simp only [q, sub_zero, add_zero, sub_self, mul_zero]
  -- up to where `P = Q·s²` it grows
  have up : ∀ s, 0 ≤ s → s < m → 0 ≤ P - Q * s ^ 2 → 0 ≤ q s := fun s h0 h1 h => by
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) (f := q) (fun t ht => (dq t ht.1 (by linarith only [ht.2, h1])).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact (dq t ht.1.le (by linarith only [ht.2, h1])).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        refine div_nonneg (mul_nonneg (by norm_num) ?_) (den t ht.1.le (by linarith only [ht.2, h1])).le
        rcases le_total Q 0 with c | c
        · have := mul_nonneg (neg_nonneg.2 c) (sq_nonneg t); linarith only [this, P0]
        · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) c; linarith only [this, h])
      (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
    rwa [q0] at this
  have dw : ∀ s t, 0 ≤ s → s ≤ t → t < m → 0 ≤ q t → 0 ≤ q s := fun s t h0 st h1 h => by
    rcases le_total 0 (P - Q * s ^ 2) with c | c
    · exact up s h0 (by linarith only [st, h1]) c
    · have Q0 : 0 < Q := by
        by_contra k
        have := mul_nonneg (neg_nonneg.2 (not_lt.1 k)) (sq_nonneg s); linarith only [this, P0, c]
      have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) (f := q) (fun r hr =>
        (dq r (by linarith only [hr.1, h0]) (by linarith only [hr.2, h1])).continuousAt.continuousWithinAt)
        (fun r hr => by rw [interior_Icc] at hr; exact (dq r (by linarith only [hr.1, h0]) (by linarith only [hr.2, h1])).hasDerivWithinAt)
        (fun r hr => by
          rw [interior_Icc] at hr
          refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_) (den r (by linarith only [hr.1, h0]) (by linarith only [hr.2, h1])).le
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr.1.le 2) Q0.le; linarith only [this, c])
        (left_mem_Icc.2 st) (right_mem_Icc.2 st) st
      exact h.trans this
  -- the logarithms of the densities
  have sg : ∀ s, 0 < s → s < m → (0 ≤ q s ↔ dE A B (m + s) ≤ dE A B (m - s)) := fun s h0 h1 => by
    have a1 : 0 < m - s := by linarith only [h1]
    have a2 : 0 < m + s := by linarith only [h0, m0]
    have a3 : 0 < 1 - (m - s) := by linarith only [h0, m1]
    have a4 : 0 < 1 - (m + s) := by linarith only [h1, m1]
    unfold dE
    refine Iff.trans ?_ (Real.log_le_log_iff (by positivity) (by positivity))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow a2,
      Real.log_rpow a1, Real.log_rpow a3, Real.log_rpow a4, show 1 - (m - s) = 1 - m + s by ring, show 1 - (m + s) = 1 - m - s by ring]
    simp only [q]
    constructor <;> intro h <;> linarith only [h]
  let S : Set ℝ := {s | 0 < s ∧ s < m ∧ 0 ≤ q s}
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = min (m / 2) (P / (|Q| + 1)) := ⟨_, rfl⟩
  have Q1 : 0 < |Q| + 1 := by positivity
  have k0 : 0 < s2 := by rw [h2]; exact lt_min (by linarith only [m0]) (div_pos P0 Q1)
  have k1 : s2 ≤ m / 2 := by rw [h2]; exact min_le_left _ _
  have k2 : s2 * (|Q| + 1) ≤ P := by rw [← le_div_iff₀ Q1, h2]; exact min_le_right _ _
  have mem : s2 ∈ S := by
    refine ⟨k0, by linarith only [k1, m0], up s2 k0.le (by linarith only [k1, m0]) ?_⟩
    have a := mul_le_mul_of_nonneg_right (le_abs_self Q) (sq_nonneg s2)
    have b : s2 ^ 2 ≤ s2 := by have := mul_le_mul_of_nonneg_left (by linarith only [k1, m1] : s2 ≤ 1) k0.le; linarith only [this]
    have c := mul_le_mul_of_nonneg_left b (abs_nonneg Q)
    linarith only [a, c, k2, k0]
  have bd : BddAbove S := ⟨m, fun s hs => hs.2.1.le⟩
  refine ⟨sSup S, lt_of_lt_of_le k0 (le_csSup bd mem), csSup_le ⟨s2, mem⟩ fun s hs => hs.2.1.le, fun s h0 h1 => ?_⟩
  rcases lt_trichotomy s (sSup S) with c | c | c
  · obtain ⟨t, ht, st⟩ := exists_lt_of_lt_csSup ⟨s2, mem⟩ c
    have := (sg s h0 h1).1 (dw s t h0.le st.le ht.2.1 ht.2.2)
    exact mul_nonneg (by linarith only [c]) (by linarith only [this])
  · rw [← c, sub_self, zero_mul]
  · have : ¬ 0 ≤ q s := fun k => absurd (le_csSup bd ⟨h0, h1, k⟩) (not_le.2 c)
    rw [sg s h0 h1, not_le] at this
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [c]) (by linarith only [this])

theorem inc_mean (hB : 1 ≤ B) (hAB : B < A) (h : B / (A + B) ≤ y) (h1 : y < 1) : 1 / 2 ≤ betainc B A y := by
  have B0 : 0 < B := by linarith only [hB]
  have A0 : 0 < A := by linarith only [hB, hAB]
  obtain ⟨m, hm⟩ : ∃ m, m = B / (A + B) := ⟨_, rfl⟩
  rw [← hm] at h
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m < 1 / 2 := by rw [hm, div_lt_div_iff₀ (by linarith only [A0, B0]) (by norm_num)]; linarith only [hAB]
  have mE : B = (A + B) * m := by rw [hm]; field_simp
  obtain ⟨s0, p0, p1, hs⟩ := cross hB hAB hm
  have β0 := ProbabilityTheory.beta_pos B0 A0
  obtain ⟨β, hβ⟩ : ∃ β, β = ProbabilityTheory.beta B A := ⟨_, rfl⟩
  rw [← hβ] at β0
  let M : ℝ → ℝ := fun t => t ^ B * (1 - t) ^ A / ((A + B) * β)
  have dI : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => betainc B A t) (dE A B t / β) t := fun t ht => by
    have := hasDerivAt_betainc_right (b := A) B0 ht.1 ht.2
    rwa [← hβ] at this
  have dM : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt M ((m - t) * (dE A B t / β)) t := fun t ht => by
    have y0 : 0 < 1 - t := by linarith only [ht.2]
    have a := (hasDerivAt_id t).rpow_const (p := B) (.inl ht.1.ne')
    have b := ((hasDerivAt_id t).const_sub 1).rpow_const (p := A) (.inl y0.ne')
    refine ((a.mul b).div_const ((A + B) * β)).congr_deriv ?_
    simp only [id, dE]
    rw [Real.rpow_sub_one ht.1.ne', Real.rpow_sub_one y0.ne']
    have n1 := ht.1.ne'
    have n2 := y0.ne'
    have n3 : A + B ≠ 0 := by linarith only [A0, B0]
    rw [hm]
    field_simp
    ring
  have cI := inc_cont1 A0 B0
  have cM : Continuous M := ((continuous_id.rpow_const fun _ => .inr B0.le).mul ((continuous_const.sub continuous_id).rpow_const fun _ => .inr A0.le)).div_const _
  have p : ∀ s : ℝ, HasDerivAt (fun s => m + s) 1 s := fun s => (hasDerivAt_id s).const_add m
  have q : ∀ s : ℝ, HasDerivAt (fun s => m - s) (-1) s := fun s => (hasDerivAt_id s).const_sub m
  -- up to `m`
  have g1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 m) (f := fun s => s0 * (2 * betainc B A m - betainc B A (m - s) - betainc B A (m + s)) -
    (M (m + s) - M (m - s)))
    (f' := fun s => (s0 - s) * ((dE A B (m - s) - dE A B (m + s)) / β))
    (by
      have c1 : ContinuousOn (fun s => betainc B A (m - s)) (Icc 0 m) := cI.comp (continuous_const.sub continuous_id).continuousOn fun s hs => ⟨by
        linarith only [hs.2], by linarith only [hs.1, m1]⟩
      have c2 : ContinuousOn (fun s => betainc B A (m + s)) (Icc 0 m) := cI.comp (continuous_const.add continuous_id).continuousOn fun s hs => ⟨by
        linarith only [hs.1, m0], by linarith only [hs.2, m1]⟩
      exact (continuousOn_const.mul ((continuousOn_const.sub c1).sub c2)).sub ((cM.comp (continuous_const.add continuous_id)).sub
        (cM.comp (continuous_const.sub continuous_id))).continuousOn)
    (fun s hs => by
      rw [interior_Icc] at hs
      have a1 := (dI (m - s) ⟨by linarith only [hs.2], by linarith only [hs.1, m1]⟩).comp s (q s)
      have a2 := (dI (m + s) ⟨by linarith only [hs.1, m0], by linarith only [hs.2, m1]⟩).comp s (p s)
      have b1 := (dM (m - s) ⟨by linarith only [hs.2], by linarith only [hs.1, m1]⟩).comp s (q s)
      have b2 := (dM (m + s) ⟨by linarith only [hs.1, m0], by linarith only [hs.2, m1]⟩).comp s (p s)
      refine ((((a1.const_sub (2 * betainc B A m)).sub a2).const_mul s0).sub (b2.sub b1)).congr_deriv ?_ |>.hasDerivWithinAt
      ring)
    (fun s hs' => by
      rw [interior_Icc] at hs'
      have := hs s hs'.1 hs'.2
      rw [← mul_div_assoc]; exact div_nonneg this β0.le)
    (left_mem_Icc.2 m0.le) (right_mem_Icc.2 m0.le) m0.le
  have g2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m (1 - m)) (f := fun s => s0 * (2 * betainc B A m - betainc B A (m + s)) - M (m + s))
    (f' := fun s => (s - s0) * (dE A B (m + s) / β))
    (by
      have c2 : ContinuousOn (fun s => betainc B A (m + s)) (Icc m (1 - m)) := cI.comp (continuous_const.add continuous_id).continuousOn fun s hs => ⟨by
        linarith only [hs.1, m0], by linarith only [hs.2]⟩
      exact (continuousOn_const.mul (continuousOn_const.sub c2)).sub (cM.comp (continuous_const.add continuous_id)).continuousOn)
    (fun s hs => by
      rw [interior_Icc] at hs
      have a2 := (dI (m + s) ⟨by linarith only [hs.1, m0], by linarith only [hs.2]⟩).comp s (p s)
      have b2 := (dM (m + s) ⟨by linarith only [hs.1, m0], by linarith only [hs.2]⟩).comp s (p s)
      refine (((a2.const_sub (2 * betainc B A m)).const_mul s0).sub b2).congr_deriv ?_ |>.hasDerivWithinAt
      ring)
    (fun s hs' => by
      rw [interior_Icc] at hs'
      have : 0 ≤ dE A B (m + s) := mul_nonneg (Real.rpow_nonneg (by linarith only [hs'.1, m0]) _) (Real.rpow_nonneg (by linarith only [hs'.2]) _)
      exact mul_nonneg (by linarith only [hs'.1, p1]) (div_nonneg this β0.le))
    (left_mem_Icc.2 (by linarith only [m1])) (right_mem_Icc.2 (by linarith only [m1])) (by linarith only [m1])
  have M0 : M 0 = 0 := by simp only [M]; rw [Real.zero_rpow B0.ne', zero_mul, zero_div]
  have M1 : M 1 = 0 := by simp only [M]; rw [sub_self, Real.zero_rpow A0.ne', mul_zero, zero_div]
  simp only [sub_zero, add_zero, sub_self, inc_zero, M0] at g1
  simp only [show m + (1 - m) = 1 by ring, betainc_one B0 A0, M1, sub_zero] at g2
  have k : 0 ≤ s0 * (2 * betainc B A m - 1) := by linarith only [g1, g2]
  have k := nonneg_of_mul_nonneg_right k p0
  have mo := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m y) (cI.mono (Icc_subset_Icc m0.le h1.le)) (f' := fun t => dE A B t / β)
    (fun t ht => by rw [interior_Icc] at ht; exact (dI t ⟨by linarith only [ht.1, m0], by linarith only [ht.2, h1]⟩).hasDerivWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [ht.1, m0]) _) (Real.rpow_nonneg (by linarith only [ht.2, h1]) _)) β0.le)
    (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  have mo : betainc B A m ≤ betainc B A y := mo
  linarith only [k, mo]

/-- `I_t(B, A)/t^B` falls. -/
theorem inc_star (hA : 1 ≤ A) (hB : 0 < B) {t : ℝ} (t0 : 0 < t) (ty : t ≤ y) (h1 : y < 1) : (t / y) ^ B * betainc B A y ≤ betainc B A t := by
  have A0 : 0 < A := by linarith only [hA]
  have h0 : 0 < y := by linarith only [t0, ty]
  obtain ⟨β, hβ⟩ : ∃ β, β = ProbabilityTheory.beta B A := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = betainc B A y := ⟨_, rfl⟩
  have yB : 0 < y ^ B := Real.rpow_pos_of_pos h0 B
  rw [← hI, Real.div_rpow t0.le h0.le, ← sub_nonneg]
  let k : ℝ → ℝ := fun t => (1 - t) ^ (A - 1) / β - B * I / y ^ B
  have β0 : 0 < β := by rw [hβ]; exact ProbabilityTheory.beta_pos hB A0
  have der : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => betainc B A t - t ^ B / y ^ B * I) (t ^ (B - 1) * k t) t := by
    intro t ht
    have d1 := hasDerivAt_betainc_right (b := A) hB ht.1 ht.2
    rw [← hβ] at d1
    refine (d1.sub ((((hasDerivAt_id t).rpow_const (p := B) (.inl ht.1.ne')).div_const (y ^ B)).mul_const I)).congr_deriv ?_
    simp only [k, id]; ring
  have cont : ContinuousOn (fun t => betainc B A t - t ^ B / y ^ B * I) (Icc 0 1) :=
    (inc_cont1 A0 hB).sub (((continuous_id.rpow_const fun _ => .inr hB.le).div_const _).mul_const _).continuousOn
  have mono : ∀ {s t : ℝ}, s ≤ t → t ≤ 1 → k t ≤ k s := fun {s t} st t1 => by
    have := div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith only [t1]) (by linarith only [st] : 1 - t ≤ 1 - s) (by linarith only [hA] : 0 ≤ A - 1)) β0.le
    simp only [k]; linarith only [this]
  have t1 : t < 1 := by linarith only [ty, h1]
  rcases le_total 0 (k t) with c | c
  · have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (cont.mono (Icc_subset_Icc_right t1.le))
      (f' := fun t => t ^ (B - 1) * k t) (fun s hs => by rw [interior_Icc] at hs; exact (der s ⟨hs.1, by linarith only [hs.2, t1]⟩).hasDerivWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (c.trans (mono hs.2.le t1.le)))
      (left_mem_Icc.2 t0.le) (right_mem_Icc.2 t0.le) t0.le
    simp only [inc_zero, Real.zero_rpow hB.ne', zero_div, zero_mul, sub_self] at this
    exact this
  · have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t y) (cont.mono (Icc_subset_Icc t0.le h1.le))
      (f' := fun t => t ^ (B - 1) * k t) (fun s hs => by
        rw [interior_Icc] at hs; exact (der s ⟨by linarith only [hs.1, t0], by linarith only [hs.2, h1]⟩).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith only [hs.1, t0]) _) ((mono hs.1.le (by linarith only [hs.2, h1])).trans c))
      (left_mem_Icc.2 ty) (right_mem_Icc.2 ty) ty
    simp only [← hI, div_self yB.ne', one_mul, sub_self] at this
    exact this

/-! ## `V` over `1 - V` -/

private theorem pw_ge {X r : ℝ} (hA : 8 ≤ A) (B1 : B ≤ 1) (X0 : 0 < X) (X1 : X < 1) (h : r ≤ rR0 A B X) : 1 - Real.exp (-r) ≤ pw A (1 - X) := by
  have l := log_mid X0 X1
  have x1 : 0 < 1 + X := by linarith only [X0]
  have q : 0 ≤ 2 * (1 - X) / (1 + X) := div_nonneg (by linarith only [X1]) x1.le
  have a := mul_le_mul_of_nonneg_left l (by linarith only [hA] : 0 ≤ A)
  have e : rR0 A B X = lm A B * (2 * (1 - X) / (1 + X)) := by rw [rR0]; ring
  have b := mul_le_mul_of_nonneg_right (by unfold lm; linarith only [B1] : lm A B ≤ A) q
  rw [pw, sub_sub_cancel, Real.rpow_def_of_pos X0]
  have := Real.exp_le_exp.2 (by linarith only [a, b, e, h] : Real.log X * A ≤ -r)
  linarith only [this]

private theorem rp {w v B : ℝ} {p q : ℕ} (w0 : 0 < w) (w1 : w ≤ 1) (v0 : 0 < v) (q0 : 0 < q) (hB : B ≤ (p : ℝ) / q) (h : v ^ q ≤ w ^ p) : v ≤ w ^ B := by
  have q' : (0 : ℝ) < q := by exact_mod_cast q0
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge w0 w1 hB)
  rw [div_eq_mul_inv, Real.rpow_mul w0.le, Real.rpow_natCast]
  have := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 q'.le)
  rwa [← Real.rpow_natCast v q, ← Real.rpow_mul v0.le, mul_inv_cancel₀ q'.ne', Real.rpow_one] at this

private theorem ex_sum {r : ℝ} (r0 : 0 ≤ r) {S e : ℝ} (e0 : 0 < e) (h : S ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) (hS : 1 ≤ S * e) :
    Real.exp (-r) ≤ e := by
  have := Real.sum_le_exp_of_nonneg r0 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  have E := Real.exp_pos r
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ E]
  have := mul_le_mul_of_nonneg_left (h.trans (by linarith only [this] : _ ≤ Real.exp r)) e0.le
  linarith only [this, hS]

theorem amp1 {X : ℝ} (hA : 8 ≤ A) (hB : 0 < B) (B1 : B ≤ 1) (X0 : 0 < X) (X1 : X < 1) (h : 49999 / 100000 ≤ rR0 A B X) :
    (B ≤ 3 / 4 → betainc A B X ≤ 1014 / 1000 * (1 - betainc A B X)) ∧ (B ≤ 19 / 20 → betainc A B X ≤ 1427 / 1000 * (1 - betainc A B X)) ∧
      betainc A B X ≤ 1542 / 1000 * (1 - betainc A B X) := by
  have A0 : 0 < A := by linarith only [hA]
  have y0 : 0 < 1 - X := by linarith only [X1]
  have s := betainc_add_betainc A0 hB X0.le X1.le
  have i := inc_pow_le (A := A) (by linarith only [hA]) hB B1 y0 (by linarith only [X0])
  have w := pw_ge hA B1 X0 X1 h
  have e := ex_sum (r := 49999 / 100000) (by norm_num) (S := 1649 / 1000 - 32 / 100000) (e := 6066 / 10000) (by norm_num) (by norm_num) (by norm_num)
  have w := (by linarith only [w, e] : (3934 / 10000 : ℝ) ≤ pw A (1 - X))
  have m := (Real.rpow_le_rpow (by norm_num) w hB.le).trans i
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  · have := (rp (p := 3) (q := 4) (v := 4966 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast b) (by norm_num)).trans m
    linarith only [this, s]
  · have := (rp (p := 19) (q := 20) (v := 4121 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast b) (by norm_num)).trans m
    linarith only [this, s]
  · have := (rp (p := 1) (q := 1) (v := 3934 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact B1) (by norm_num)).trans m
    linarith only [this, s]

theorem amp2 {X : ℝ} (hA : 8 ≤ A) (hB : 0 < B) (B1 : B ≤ 1) (X0 : 0 < X) (X1 : X < 1) (h : 874 / 1000 ≤ rR0 A B X) : betainc A B X ≤ 3 / 4 * (1 - betainc A B X) := by
  have A0 : 0 < A := by linarith only [hA]
  have y0 : 0 < 1 - X := by linarith only [X1]
  have s := betainc_add_betainc A0 hB X0.le X1.le
  have i := inc_pow_le (A := A) (by linarith only [hA]) hB B1 y0 (by linarith only [X0])
  have w := pw_ge hA B1 X0 X1 h
  have e := ex_sum (r := 874 / 1000) (by norm_num) (S := 2395 / 1000) (e := 418 / 1000) (by norm_num) (by norm_num) (by norm_num)
  have w := (by linarith only [w, e] : (582 / 1000 : ℝ) ≤ pw A (1 - X))
  have m := (Real.rpow_le_rpow (by norm_num) w hB.le).trans i
  have := (rp (p := 1) (q := 1) (v := 582 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact B1) (by norm_num)).trans m
  linarith only [this, s]

theorem ampB {X : ℝ} (hA : 8 ≤ A) (hB : 1 ≤ B) (B8 : B < 8) (X0 : 0 < X) (X1 : X < 1) (h : B * (1 - 1 / 2 ^ 20) ≤ rR0 A B X) :
    betainc A B X ≤ 1042 / 1000 * (1 - betainc A B X) := by
  have A0 : 0 < A := by linarith only [hA]
  have B0 : 0 < B := by linarith only [hB]
  have y0 : 0 < 1 - X := by linarith only [X1]
  have x1 : 0 < 1 + X := by linarith only [X0]
  have s := betainc_add_betainc A0 B0 X0.le X1.le
  have S : 0 < A + B := by linarith only [A0, B0]
  -- `y` is at least the mean, but for `2^-20`
  obtain ⟨t, ht⟩ : ∃ t, t = B / (A + B) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tS : t * (A + B) = B := by rw [ht]; field_simp
  have t1 : t < 1 / 2 := by rw [ht, div_lt_div_iff₀ S (by norm_num)]; linarith only [hA, B8]
  have hy : t * (1 - 1 / 2 ^ 20) ≤ 1 - X := by
    rw [rR0, le_div_iff₀ x1, show 2 * lm A B = 2 * A + B - 1 by unfold lm; ring] at h
    refine le_of_mul_le_mul_right (a := 2 * (A + B)) ?_ (by linarith only [S])
    have k : 0 ≤ B * (1 - X) := mul_nonneg B0.le y0.le
    linarith only [h, tS, y0, B0, k]
  have m := inc_mean hB (by linarith only [hA, B8]) (le_of_eq ht.symm) (by linarith only [t1])
  have c : 98 / 100 * (1 / 2) ≤ betainc B A (1 - X) := by
    rcases le_total t (1 - X) with c | c
    · have := inc_mean (y := 1 - X) hB (by linarith only [hA, B8] : B < A) (by rw [← ht]; exact c) (by linarith only [X0])
      linarith only [this]
    · refine le_trans ?_ (inc_star (by linarith only [hA]) B0 y0 c (by linarith only [t1]))
      refine mul_le_mul ?_ m (by norm_num) (Real.rpow_nonneg (div_nonneg y0.le t0.le) _)
      have q : 1 - 1 / 2 ^ 20 ≤ (1 - X) / t := by rw [le_div_iff₀ t0]; linarith only [hy]
      refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) q B0.le)
      refine rp (p := 8) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact B8.le) (by norm_num)
  linarith only [c, s]

end Mathri.Special.BetaincReg.F64
