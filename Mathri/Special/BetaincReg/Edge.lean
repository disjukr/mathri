/-
The uniform form at `w = -1/3`, that is `x = a/(a + 2b)`: `J(c) = √(2π/c)/2·erfcx(√(κ/c))` against `gR·P/Q - sR`, `P/Q` the
fraction of 8 terms divided by `c` (`frac_eq`), for all `c = 1/a + 1/b` at once. Both nearly solve `c²·J' + (κ + c/2)·J = √(κ/2)`, and
`√c·e^(-κ/c)` times their difference tends to 0 with `c` (`edge_j`).
-/
module

public import Mathri.Special.BetaincReg.UniSpec
public import Mathri.Special.BetaincReg.Frac
public import Mathri.Special.GammaInc.EndCell
import Mathri.Special.Gelu.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Special.GammaInc FloatLib.Numerics Set Filter Topology

/-! The recurrence, scaled. -/

section
variable {a b : ℝ}

private theorem eE_ab (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    eE Alg.re (1 / a + 1 / b) ((b - a) / (a + b)) n = 2 * (a + 2 * n - 1) / a := by
  simp only [eE, re_add, re_mul, re_sm, re_c]; push_cast; field_simp; ring

private theorem eb_ab (ha : 1 < a) (hb : 0 < b) (n : ℕ) :
    eb Alg.re (1 / a + 1 / b) ((b - a) / (a + b)) n = (1 / a + 1 / b) * bt a b (a / (a + 2 * b)) n * (3 + (b - a) / (a + b)) *
      (2 * (a + 2 * n - 1) / a) * (2 * (a + 2 * n + 1) / a) := by
  have a0 : 0 < a := by linarith only [ha]
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have d1 : a + 2 * (n : ℝ) - 1 ≠ 0 := by linarith only [ha, n0]
  have d2 : a + 2 * (n : ℝ) + 1 ≠ 0 := by linarith only [ha, n0]
  have h1 := eE_ab a0 hb n
  have h2 := eE_ab a0 hb (n + 1)
  simp only [eb, re_add, re_mul, re_sm, re_c, h1, h2, e1m, e2m, Alg.sub, bt]
  push_cast; field_simp; ring

private theorem ea_ab (ha : 1 < a) (hb : 0 < b) (n : ℕ) :
    ea Alg.re (1 / a + 1 / b) ((b - a) / (a + b)) n = (1 / a + 1 / b) ^ 2 * al a b (a / (a + 2 * b)) (n + 1) * (3 + (b - a) / (a + b)) ^ 2 *
      (2 * (a + 2 * n + 1) / a) ^ 2 := by
  have a0 : 0 < a := by linarith only [ha]
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have d2 : a + 2 * (n : ℝ) + 1 ≠ 0 := by linarith only [ha, n0]
  have e : a + 2 * ((n : ℝ) + 1) - 1 = a + 2 * n + 1 := by ring
  simp only [ea, re_add, re_mul, re_sm, re_c, e1m, e2m, Alg.sub, al, e]
  push_cast; field_simp; ring

private theorem scaled (ha : 1 < a) (hb : 0 < b) (n : ℕ) : ∃ o o' : ℝ, 0 < o ∧
    o' = o * ((3 + (b - a) / (a + b)) * (2 * (a + 2 * n - 1) / a) * (2 * (a + 2 * n + 1) / a)) ∧
    let c := 1 / a + 1 / b; let m := (b - a) / (a + b); let x := a / (a + 2 * b)
    c * (eR c m n).1 = c ^ n * o * pn a b x n ∧ c * (eR c m n).2.1 = c ^ (n + 1) * o' * pn a b x (n + 1) ∧
      (eR c m n).2.2.1 = c ^ n * o * qn a b x n ∧ (eR c m n).2.2.2 = c ^ (n + 1) * o' * qn a b x (n + 1) := by
  have a0 : 0 < a := by linarith only [ha]
  have t0 : 0 < 3 + (b - a) / (a + b) := by
    have : 3 + (b - a) / (a + b) = 2 * (a + 2 * b) / (a + b) := by field_simp; ring
    rw [this]; positivity
  induction n with
  | zero =>
    refine ⟨1, _, one_pos, rfl, ?_, ?_, ?_, ?_⟩
    · simp [eR_zero, pn_zero]
    · have h0 := eE_ab a0 hb 0
      have h1 := eE_ab a0 hb 1
      simp only [eR_zero, h0, h1, zero_add, pn_one]; push_cast; ring
    · simp [eR_zero, qn_zero]
    · have h := eb_ab ha hb 0
      simp only [eR_zero, h, zero_add, qn_one]; push_cast; ring
  | succ n ih =>
    obtain ⟨o, o', o0, e, h1, h2, h3, h4⟩ := ih
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have p1 : 0 < a + 2 * (n : ℝ) - 1 := by linarith only [ha, n0]
    have p2 : 0 < a + 2 * (n : ℝ) + 1 := by linarith only [ha, n0]
    have o0' : 0 < o' := by rw [e]; positivity
    have eb' := eb_ab ha hb (n + 1)
    have ea' := ea_ab ha hb n
    have e0 := eE_ab a0 hb n
    have e2 := eE_ab a0 hb (n + 2)
    push_cast at eb' e2
    refine ⟨o', _, o0', rfl, ?_, ?_, ?_, ?_⟩
    · rw [eR_succ]; exact h2
    · rw [eR_succ, pn_two]
      simp only [eb', ea', e0, e2]
      push_cast
      generalize 3 + (b - a) / (a + b) = t at *
      generalize bt a b (a / (a + 2 * b)) (n + 1) = B at *
      generalize al a b (a / (a + 2 * b)) (n + 1) = L at *
      linear_combination (1 / a + 1 / b) * B * t * (2 * (a + 2 * (n + 1) - 1) / a) * (2 * (a + 2 * (n + 1) + 1) / a) * h2 +
        (1 / a + 1 / b) ^ 2 * L * t ^ 2 * (2 * (a + 2 * n + 1) / a) ^ 2 * (2 * (a + 2 * (n + 2) - 1) / a * (2 * (a + 2 * n - 1) / a)) * h1 -
        (1 / a + 1 / b) ^ (n + 2) * (t * (2 * (a + 2 * n + 1) / a) * (2 * (a + 2 * n + 3) / a)) * L * pn a b (a / (a + 2 * b)) n * e
    · rw [eR_succ]; exact h4
    · rw [eR_succ, qn_two]
      simp only [eb', ea', e0, e2]
      push_cast
      generalize 3 + (b - a) / (a + b) = t at *
      generalize bt a b (a / (a + 2 * b)) (n + 1) = B at *
      generalize al a b (a / (a + 2 * b)) (n + 1) = L at *
      rw [h3, h4, e]
      ring

/-- The fraction from the scaled recurrence. -/
theorem frac_eq (ha : 1 < a) (hb : 0 < b) :
    let c := 1 / a + 1 / b; let m := (b - a) / (a + b); let x := a / (a + 2 * b)
    pn a b x 8 / qn a b x 8 = c * ((eR c m 7).2.1 / (eR c m 7).2.2.2) ∧ (0 < qn a b x 8 → 0 < (eR c m 7).2.2.2) := by
  have a0 : 0 < a := by linarith only [ha]
  obtain ⟨o, o', o0, e, -, h2, -, h4⟩ := scaled ha hb 7
  have t0 : 0 < 3 + (b - a) / (a + b) := by
    have : 3 + (b - a) / (a + b) = 2 * (a + 2 * b) / (a + b) := by field_simp; ring
    rw [this]; positivity
  have o0' : 0 < o' := by
    rw [e]; push_cast
    have p1 : 0 < a + 2 * 7 - 1 := by linarith only [ha]
    positivity
  have c0 : 0 < 1 / a + 1 / b := by positivity
  refine ⟨?_, fun h => ?_⟩
  · rw [← mul_div_assoc, h2, h4, mul_div_mul_left _ _ (by positivity)]
  · rw [h4]; positivity
end

/-! The comparison. -/

private theorem eR_at0 (m : ℝ) (n : ℕ) : 0 < (eR 0 m n).2.2.2 := by
  have hb : ∀ n, eb Alg.re 0 m n = 8 := fun n => by
    simp only [eb, eE, e1m, e2m, Alg.sub, re_add, re_mul, re_sm, re_c]; push_cast; ring
  have ha : ∀ n, ea Alg.re 0 m n = 0 := fun n => by
    simp only [ea, e1m, e2m, Alg.sub, re_add, re_mul, re_sm, re_c]; push_cast; ring
  induction n with
  | zero => rw [eR_zero]; simp only [hb]; norm_num
  | succ n ih => rw [eR_succ]; simp only [hb, ha]; linarith only [ih]

private theorem side {κ M c s : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hs : |s| = 1) {Ψ Ψ' : ℝ → ℝ} (hM : 0 ≤ M)
    (cΨ : ContinuousOn Ψ (Icc 0 c)) (dΨ : ∀ t ∈ Ioc 0 c, HasDerivAt Ψ (Ψ' t) t)
    (h : ∀ t ∈ Ioc 0 c, |t ^ 2 * Ψ' t + (κ + t / 2) * Ψ t - √(κ / 2)| ≤ (κ + t / 2) * M) :
    s * (jj κ (1 / c) - Ψ c) ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cΨ
  set K := √(1 / (2 * κ)) + B with hK
  set F : ℝ → ℝ := fun t => √t * Real.exp (-(κ / t)) * (s * (jj κ (1 / t) - Ψ t) - M) with hF
  have dF : ∀ t ∈ Ioc 0 c, HasDerivAt F (√t * Real.exp (-(κ / t)) / t ^ 2 *
      (-(s * (t ^ 2 * Ψ' t + (κ + t / 2) * Ψ t - √(κ / 2))) - (κ + t / 2) * M)) t := fun t ht => by
    have t0 := ht.1
    have q0 : 0 < √t := Real.sqrt_pos.2 t0
    have q2 : √t ^ 2 = t := Real.sq_sqrt t0.le
    have i1 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / t ^ 2)) t := by
      simpa [one_div] using hasDerivAt_inv t0.ne'
    have d1 := Real.hasDerivAt_sqrt t0.ne'
    have d2 := ((i1.const_mul κ).neg).exp
    have d3 := (hasDerivAt_jj hκ (one_div_pos.2 t0)).comp t i1
    have d := (d1.mul d2).mul (((d3.sub (dΨ t ht)).const_mul s).sub_const M)
    have e : F = fun t => √t * Real.exp (-(κ * (1 / t))) * (s * ((jj κ ∘ fun t => 1 / t) t - Ψ t) - M) := by
      funext u; simp only [hF, Function.comp]; rw [mul_one_div]
    rw [e]
    refine d.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply, mul_one_div, Pi.mul_apply]
    generalize jj κ (1 / t) = J
    generalize Real.exp (-(κ / t)) = X
    have q1 : 1 / (2 * √t) = √t / (2 * t) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination -2 * q2
    rw [q1]
    field_simp
    ring
  have anti : AntitoneOn F (Ioc 0 c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 c) (fun t ht => (dF t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [interior_Ioc] at ht; exact (dF t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(dF t ⟨ht.1, ht.2.le⟩).deriv]
      have k := h t ⟨ht.1, ht.2.le⟩
      have k2 := neg_abs_le (s * (t ^ 2 * Ψ' t + (κ + t / 2) * Ψ t - √(κ / 2)))
      rw [abs_mul, hs, one_mul] at k2
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [k, k2])
  have up : ∀ t ∈ Ioc 0 c, F c ≤ √t * K := fun t ht => by
    refine (anti ht ⟨hc, le_rfl⟩ ht.2).trans ?_
    have j := jj_le hκ (one_div_pos.2 ht.1)
    have p := hB t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs] at p
    have b1 : s * (jj κ (1 / t) - Ψ t) - M ≤ K := by
      have k1 := le_abs_self (s * (jj κ (1 / t) - Ψ t))
      rw [abs_mul, hs, one_mul] at k1
      have k2 := abs_sub (jj κ (1 / t)) (Ψ t)
      rw [abs_of_nonneg j.1] at k2
      linarith only [k1, k2, p, j.2, hM, hK]
    have K0 : 0 ≤ K := add_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans p)
    have x1 : Real.exp (-(κ / t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_pos hκ ht.1).le)
    calc F t ≤ √t * Real.exp (-(κ / t)) * K := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ ≤ √t * 1 * K := by gcongr
      _ = √t * K := by ring
  have lim : Tendsto (fun t => √t * K) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t => √t * K) 0 := (Real.continuous_sqrt.mul continuous_const).continuousAt
    have h := this.tendsto
    simp only [Real.sqrt_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 : F c ≤ 0 := ge_of_tendsto lim (by
    filter_upwards [Ioc_mem_nhdsGT hc] with t ht using up t ht)
  have h1 := nonpos_of_mul_nonpos_right h0 (mul_pos (Real.sqrt_pos.2 hc) (Real.exp_pos (-(κ / c))))
  linarith only [h1]

/-- **The edge**, in units of `e^(-E)·√(c/2π)`. -/
theorem edge_j {c m : ℝ} (hm0 : -1 < m) (hm : m < 1) (hc0 : 0 < c) (hc : c ≤ 1 / 4) (hQ : ∀ t ∈ Ioc 0 c, 0 < (eR t m 7).2.2.2) :
    |jj (2 / (9 * yR (-1 / 3) m ^ 2)) (1 / c) - (gR c m * ((eR c m 7).2.1 / (eR c m 7).2.2.2) - sR c (-1 / 3) m)| ≤ 3 * (3 + m) / 2 ^ 30 ∧
      107 * (3 + m) / 300 ≤ gR c m * ((eR c m 7).2.1 / (eR c m 7).2.2.2) := by
  obtain ⟨-, -, -, y0⟩ := y_spec (w := -1 / 3) (by norm_num) (by norm_num) hm0 hm
  set y := yR (-1 / 3) m with hy
  set κ := 2 / (9 * y ^ 2) with hκ
  have k0 : 0 < κ := by positivity
  have r : √(κ / 2) = 1 / (3 * y) := by
    rw [show κ / 2 = (1 / (3 * y)) ^ 2 by rw [hκ]; field_simp; norm_num, Real.sqrt_sq (by positivity)]
  have M0 : 0 ≤ 3 * (3 + m) / 2 ^ 30 := by have : 0 < 3 + m := by linarith only [hm0]
                                           positivity
  set Ψ : ℝ → ℝ := fun t => gR t m * (eR t m 7).2.1 / (eR t m 7).2.2.2 - sR t (-1 / 3) m with hΨ
  have q0 : ∀ t ∈ Icc 0 c, (eR t m 7).2.2.2 ≠ 0 := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e]; exact (eR_at0 m 7).ne'
    · exact (hQ t ⟨e, ht.2⟩).ne'
  have cΨ : ContinuousOn Ψ (Icc 0 c) := by
    obtain ⟨d1, d2⟩ := eR_diff m 7
    exact ((((gR_diff m).continuous.mul d1.continuous).continuousOn).div d2.continuous.continuousOn q0).sub
      (sR_diff (-1 / 3) m).1.continuous.continuousOn
  have key : ∀ t ∈ Ioc 0 c, ∃ Ψ', HasDerivAt Ψ Ψ' t ∧ |t ^ 2 * Ψ' + (κ + t / 2) * Ψ t - √(κ / 2)| ≤ (κ + t / 2) * (3 * (3 + m) / 2 ^ 30) := by
    intro t ht
    obtain ⟨h', q', s', d1, d2, d3, H⟩ := e_spec hm0 hm ht.1 (ht.2.trans hc)
    have Q0 := hQ t ht
    obtain ⟨H, -⟩ := H _ _ _ _ rfl rfl rfl hy
    refine ⟨_, (d1.div d2 Q0.ne').sub d3, ?_⟩
    rw [r]
    simp only [hΨ]
    generalize gR t m * (eR t m 7).2.1 = h at *
    generalize (eR t m 7).2.2.2 = q at *
    generalize sR t (-1 / 3) m = s at *
    have e : t ^ 2 * ((h' * q - h * q') / q ^ 2 - s') + (κ + t / 2) * (h / q - s) - 1 / (3 * y) =
        (18 * y ^ 2 * t ^ 2 * (h' * q - h * q' - s' * q ^ 2) + (4 + 9 * t * y ^ 2) * (h * q - s * q ^ 2) - 6 * y * q ^ 2) / (18 * y ^ 2 * q ^ 2) := by
      rw [hκ]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 18 * y ^ 2 * q ^ 2), div_le_iff₀ (by positivity)]
    refine H.trans (le_of_eq ?_)
    rw [hκ]; field_simp; ring
  choose! Ψ' hd hr using key
  have s1 := side k0 hc0 abs_one M0 cΨ hd hr
  have s2 := side k0 hc0 (s := -1) (by simp) M0 cΨ hd hr
  have e : Ψ c = gR c m * ((eR c m 7).2.1 / (eR c m 7).2.2.2) - sR c (-1 / 3) m := by simp only [hΨ, mul_div_assoc]
  rw [e] at s1 s2
  refine ⟨by rw [abs_le]; constructor <;> linarith only [s1, s2], ?_⟩
  obtain ⟨_, _, _, _, _, _, H⟩ := e_spec hm0 hm hc0 hc
  have := (H _ _ _ _ rfl rfl rfl rfl).2
  have Q0 := hQ c ⟨hc0, le_rfl⟩
  rw [← mul_div_assoc, le_div_iff₀ Q0]; linarith only [this]

/-- `J` for two near values of `κ`. -/
theorem jj_near {κ κ' a η : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') (ha : 0 < a) (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : |κ' - κ| ≤ η * κ) :
    |jj κ a - jj κ' a| ≤ η * jj κ' a := by
  obtain ⟨l, u⟩ := abs_le.1 h
  have p : 0 < √(κ * a) := Real.sqrt_pos.2 (by positivity)
  have p' : 0 < √(κ' * a) := Real.sqrt_pos.2 (by positivity)
  have x' := (erfcx_pos √(κ' * a)).le
  have x := (erfcx_pos √(κ * a)).le
  have hi : √(κ' * a) ≤ (1 + η) * √(κ * a) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + η) * √(κ * a)), mul_pow, Real.sq_sqrt (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : κ' ≤ (1 + η) ^ 2 * κ := by nlinarith only [u, mul_nonneg h0 hκ.le, mul_nonneg (mul_nonneg h0 h0) hκ.le]
    nlinarith only [mul_le_mul_of_nonneg_right this ha.le]
  have lo : (1 - η) * √(κ * a) ≤ √(κ' * a) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (1 - η) ^ 2 * κ ≤ κ' := by nlinarith only [l, mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) hκ.le]
    nlinarith only [mul_le_mul_of_nonneg_right this ha.le]
  have key : |erfcx √(κ * a) - erfcx √(κ' * a)| ≤ η * erfcx √(κ' * a) := by
    rw [abs_le]
    rcases le_total √(κ * a) √(κ' * a) with k | k
    · have a1 := Mathri.Special.Gelu.erfcx_anti p.le p'.le k
      have a2 := Mathri.Special.Gelu.mul_erfcx_mono p.le p'.le k
      simp only at a2
      have a3 := mul_le_mul_of_nonneg_right hi x'
      have a4 : erfcx √(κ * a) ≤ (1 + η) * erfcx √(κ' * a) := le_of_mul_le_mul_left (by linarith only [a2, a3]) p
      constructor
      · linarith only [a1, mul_nonneg h0 x']
      · linarith only [a4]
    · have a1 := Mathri.Special.Gelu.erfcx_anti p'.le p.le k
      have a2 := Mathri.Special.Gelu.mul_erfcx_mono p'.le p.le k
      simp only at a2
      have a3 := mul_le_mul_of_nonneg_right lo x'
      have a4 : (1 - η) * erfcx √(κ' * a) ≤ erfcx √(κ * a) := le_of_mul_le_mul_left (by linarith only [a2, a3]) p
      constructor
      · linarith only [a4]
      · linarith only [a1, mul_nonneg h0 x']
  unfold jj
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(2 * Real.pi * a) / 2)]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ √(2 * Real.pi * a) / 2)
  linarith only [this]

end Mathri.Special.BetaincReg
