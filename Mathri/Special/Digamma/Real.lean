/-
The digamma function `ψ(x) = Γ'(x)/Γ(x)` over the reals (`psi`):

* `psi_eq`: it is FloatLib's `digamma`, so that its asymptotic series and its enclosures apply;
* `psi_step`: `ψ(x + 1) = ψ(x) + 1/x`; `psi_refl`: `ψ(x) = ψ(1 - x) + π·tan(πx + π/2)`;
* `psi_ser`, `psi_big`: its asymptotic series in `q = 1/a`, within `1/a^16`, `2^-62` for `a ≥ 15`;
* `abs_psi_expand_le`: `ψ(c + h) = ψ(c) + Σ_{j<N} (-1)^j ζ(j+2, c)·h^(j+1) + E`,
  `|E| ≤ |h|·r^N·ζ(N+2, c)/(1 - r/c)` for `|h| ≤ r < c`, with the Hurwitz zeta function
  `Mathri.Real.hz`, from the partial sums of `Σ (1/(c + m) - 1/(c + h + m))`.
-/
module

public import Mathri.Real.LogGamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Special.Digamma

open Filter Topology Finset Mathri.Real

/-- The digamma function, the logarithmic derivative of `Γ`. -/
noncomputable def psi (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

/-- No pole at `x`: neither `0` nor a negative integer. -/
def Reg (x : ℝ) : Prop := ∀ n : ℕ, x ≠ -(n : ℝ)

theorem reg_pos {x : ℝ} (h : 0 < x) : Reg x := fun n hn => by
  have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, h, hn]

theorem psi_eq {x : ℝ} (hx : Reg x) : psi x = FloatLib.Numerics.digamma x := by
  have hc : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m h => hx m (by exact_mod_cast h)
  have h1 := (Complex.differentiableAt_Gamma (x : ℂ) hc).hasDerivAt.real_of_complex
  have h2 : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := h1
  rw [psi, h2.deriv, FloatLib.Numerics.digamma, Complex.digamma_def, logDeriv_apply,
    Complex.Gamma_ofReal, Complex.div_ofReal_re]

theorem psi_step {x : ℝ} (hx : Reg x) : psi (x + 1) = psi x + 1 / x := by
  have h := FloatLib.Numerics.digamma_add_natCast hx 1
  have h1 : Reg (x + 1) := fun n hn => hx (n + 1) (by push_cast; linarith only [hn])
  rw [psi_eq hx, psi_eq h1]
  simpa using h

/-- **The reflection.** -/
theorem psi_refl {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    psi x = psi (1 - x) + Real.pi * Real.tan (Real.pi * x + Real.pi / 2) := by
  have hc : ∀ n : ℤ, (x : ℂ) ≠ n := fun n h => hx n (by exact_mod_cast h)
  have h := congrArg Complex.re (Complex.digamma_one_sub hc)
  have r1 : Reg x := fun n h => hx (-(n : ℤ)) (by push_cast; exact h)
  have r2 : Reg (1 - x) := fun n h => hx (n + 1) (by push_cast; linarith only [h])
  rw [psi_eq r1, psi_eq r2, FloatLib.Numerics.digamma, FloatLib.Numerics.digamma]
  have e : (Real.pi : ℂ) * Complex.cot (Real.pi * x) = ((Real.pi * Real.cot (Real.pi * x) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.add_re, e, Complex.ofReal_re] at h
  push_cast
  rw [h, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
    Real.cot_eq_cos_div_sin]
  ring

/-! ## The expansion around a point -/

private theorem rem_eq {a h : ℝ} (ha : a ≠ 0) (hah : a + h ≠ 0) : ∀ N : ℕ,
    1 / a - 1 / (a + h) - ∑ j ∈ range N, (-1) ^ j * h ^ (j + 1) * (1 / a ^ (j + 2)) =
      (-1) ^ N * h ^ (N + 1) / (a ^ (N + 1) * (a + h))
  | 0 => by simp; field_simp; ring
  | N + 1 => by
    rw [sum_range_succ, ← sub_sub, rem_eq ha hah N]
    have : (-1 : ℝ) ^ (N + 1) = -(-1) ^ N := by ring
    rw [this]
    field_simp
    ring

private theorem tendsto_hz {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ∑ m ∈ range n, 1 / (c + m) ^ k) atTop (𝓝 (hz k c)) :=
  (summable_hz hk hc).hasSum.tendsto_sum_nat

private theorem tendsto_diff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ∑ m ∈ range n, (1 / (c + m) - 1 / (d + m))) atTop
      (𝓝 (FloatLib.Numerics.digamma d - FloatLib.Numerics.digamma c)) := by
  have h1 := FloatLib.Numerics.tendsto_log_sub_harmonic_digamma hc
  have h2 := FloatLib.Numerics.tendsto_log_sub_harmonic_digamma hd
  have h3 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + d) - Real.log ((n : ℝ) + c)) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => 1 + (d - c) / ((n : ℝ) + c)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [add_zero] at hq
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hl
    refine hl.congr fun n => ?_
    have h1 : 0 < (n : ℝ) + c := by positivity
    have h2 : 0 < (n : ℝ) + d := by positivity
    rw [Function.comp_apply, ← Real.log_div h2.ne' h1.ne']
    congr 1; field_simp; ring
  have h := (h2.sub h1).sub h3
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [sum_sub_distrib]
  simp only [add_comm c, add_comm d]
  ring

/-- **The expansion of `ψ` around `c`.** -/
theorem abs_psi_expand_le {c h r : ℝ} (hc : 0 < c) (hr : |h| ≤ r) (hrc : r < c) (N : ℕ) :
    |psi (c + h) - psi c - ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c * h ^ (j + 1)| ≤
      |h| * (r ^ N * hz (N + 2) c / (1 - r / c)) := by
  have hr0 : 0 ≤ r := (abs_nonneg h).trans hr
  have hh := abs_le.1 hr
  have hch : 0 < c + h := by linarith only [hh.1, hrc]
  have hden : 0 < 1 - r / c := by have := (div_lt_one hc).2 hrc; linarith only [this]
  rw [psi_eq (reg_pos hch), psi_eq (reg_pos hc)]
  set B := |h| * r ^ N / (1 - r / c) with hB
  have hcm : ∀ m : ℕ, 0 < c + m := fun m => by positivity
  have hle : ∀ m : ℕ, c ≤ c + m := fun m => by
    have := Nat.cast_nonneg (α := ℝ) m; linarith only [this]
  have hR : ∀ m : ℕ, |1 / (c + m) - 1 / (c + h + m) -
      ∑ j ∈ range N, (-1) ^ j * h ^ (j + 1) * (1 / (c + m) ^ (j + 2))| ≤ B * (1 / (c + m) ^ (N + 2)) := by
    intro m
    have hp : (c + m) * (1 - r / c) ≤ c + m + h := by
      have h1 : r / c * c ≤ r / c * (c + m) := mul_le_mul_of_nonneg_left (hle m) (by positivity)
      rw [div_mul_cancel₀ _ hc.ne'] at h1
      linarith only [h1, hh.1]
    have hp0 : 0 < c + m + h := lt_of_lt_of_le (mul_pos (hcm m) hden) hp
    rw [show c + h + m = c + m + h by ring, rem_eq (hcm m).ne' hp0.ne' N, abs_div, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_mul, abs_of_pos hp0,
      abs_of_pos (pow_pos (hcm m) _)]
    calc |h| ^ (N + 1) / ((c + m) ^ (N + 1) * (c + m + h))
        ≤ |h| * r ^ N / ((c + m) ^ (N + 1) * ((c + m) * (1 - r / c))) :=
          div_le_div₀ (by positivity) (by
              rw [pow_succ, mul_comm]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr _) (abs_nonneg _))
            (mul_pos (pow_pos (hcm m) _) (mul_pos (hcm m) hden))
            (mul_le_mul_of_nonneg_left hp (pow_pos (hcm m) _).le)
      _ = _ := by rw [hB]; have := (hcm m).ne'; have := hden.ne'; field_simp; ring
  have hB0 : 0 ≤ B := by positivity
  have hT : ∀ n : ℕ, |∑ m ∈ range n, (1 / (c + m) - 1 / (c + h + m)) -
      ∑ j ∈ range N, (-1) ^ j * h ^ (j + 1) * ∑ m ∈ range n, 1 / (c + m) ^ (j + 2)| ≤ B * hz (N + 2) c := by
    intro n
    have e : ∑ m ∈ range n, (1 / (c + m) - 1 / (c + h + m)) -
        ∑ j ∈ range N, (-1) ^ j * h ^ (j + 1) * ∑ m ∈ range n, 1 / (c + m) ^ (j + 2) =
        ∑ m ∈ range n, (1 / (c + m) - 1 / (c + h + m) -
          ∑ j ∈ range N, (-1) ^ j * h ^ (j + 1) * (1 / (c + m) ^ (j + 2))) := by
      simp only [mul_sum, sum_sub_distrib]
      rw [sum_comm (s := range N) (t := range n)]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => hR m).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((summable_hz (by omega) hc).sum_le_tsum _ (fun m _ => by positivity)) hB0
  have hlim := (tendsto_diff hc hch).sub (tendsto_finsetSum (range N) fun j _ =>
    (tendsto_hz (k := j + 2) (by omega) hc).const_mul ((-1) ^ j * h ^ (j + 1)))
  have := le_of_tendsto' hlim.abs hT
  have e : ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c * h ^ (j + 1) =
      ∑ j ∈ range N, (-1) ^ j * h ^ (j + 1) * hz (j + 2) c := sum_congr rfl fun j _ => by ring
  rw [e]
  refine this.trans (le_of_eq ?_)
  rw [hB]; ring

/-! ## Large arguments -/

private theorem bern_val {j : ℕ} (hj : j < 17) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 17).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 17) =
    [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730, 0, 7 / 6, 0, -3617 / 510] := by
  decide +kernel

/-- The series in `w = 1/a²`, without its first factor `w`. -/
noncomputable def serR (w : ℝ) : ℝ :=
  1 / 12 + w * (-1 / 120 + w * (1 / 252 + w * (-1 / 240 + w * (1 / 132 + w * (-691 / 32760 +
    w * (1 / 12 + w * (-3617 / 8160)))))))

private theorem ser_eq (a : ℝ) :
    ∑ j ∈ range (2 * 8 - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) / a ^ (j + 2) =
      1 / a * (1 / a) * serR (1 / a * (1 / a)) := by
  simp only [show 2 * 8 - 1 = 15 from rfl, sum_range_succ, sum_range_zero]
  rw [bern_val (j := 0 + 2) (by norm_num) (by norm_num), bern_val (j := 1 + 2) (by norm_num) (by norm_num),
    bern_val (j := 2 + 2) (by norm_num) (by norm_num), bern_val (j := 3 + 2) (by norm_num) (by norm_num),
    bern_val (j := 4 + 2) (by norm_num) (by norm_num), bern_val (j := 5 + 2) (by norm_num) (by norm_num),
    bern_val (j := 6 + 2) (by norm_num) (by norm_num), bern_val (j := 7 + 2) (by norm_num) (by norm_num),
    bern_val (j := 8 + 2) (by norm_num) (by norm_num), bern_val (j := 9 + 2) (by norm_num) (by norm_num),
    bern_val (j := 10 + 2) (by norm_num) (by norm_num), bern_val (j := 11 + 2) (by norm_num) (by norm_num),
    bern_val (j := 12 + 2) (by norm_num) (by norm_num), bern_val (j := 13 + 2) (by norm_num) (by norm_num),
    bern_val (j := 14 + 2) (by norm_num) (by norm_num), bvals]
  unfold serR
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
  have hq : ∀ (x : ℝ) (k : ℕ), x / a ^ k = x * (1 / a) ^ k := fun x k => by
    rw [one_div, inv_pow, div_eq_mul_inv]
  simp only [hq]
  generalize 1 / a = q
  push_cast
  ring

/-- **The asymptotic series**, from eight terms. -/
theorem psi_ser {a : ℝ} (a0 : 0 < a) :
    |psi a - (Real.log a - 1 / a / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a)))| ≤ 1 / a ^ 16 := by
  have h := FloatLib.Numerics.abs_digamma_sub_le a0 (k := 8) (by norm_num)
  rw [psi_eq (reg_pos a0)]
  rw [ser_eq] at h
  rw [show 1 / a / 2 = 1 / (2 * a) by rw [div_div, mul_comm]]
  refine h.trans ?_
  have hπ : (6283 / 1000 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d4]
  have p1 := pow_le_pow_left₀ (by norm_num) hπ (2 * 8)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_one (by positivity)]
  refine le_trans ?_ p1
  norm_num [Nat.factorial]

theorem psi_big {a : ℝ} (ha : 15 ≤ a) :
    |psi a - (Real.log a - 1 / a / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a)))| ≤ 1 / 2 ^ 62 := by
  refine (psi_ser (by linarith only [ha])).trans ?_
  refine one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ha 16))

/-- The negatives by the positives. -/
theorem psi_neg {a : ℝ} (hn : ∀ n : ℤ, a ≠ n) :
    psi (-a) = psi (1 + a) + Real.pi * Real.tan (Real.pi * -a + Real.pi / 2) := by
  have h := psi_refl (x := -a) (fun n hx => hn (-n) (by push_cast; linarith only [hx]))
  rwa [sub_neg_eq_add] at h

theorem psi_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : psi x ≤ psi y := by
  rw [psi_eq (reg_pos hx), psi_eq (reg_pos (hx.trans_le h))]
  exact FloatLib.Numerics.digamma_le_digamma hx h

end Mathri.Special.Digamma
