/-
`K₀` and `K₁` by their series with a logarithm. With `s = x²/4`, `e_n = E (ic n) s` (so that `I₀ = e₀`,
`I₁ = (x/2)·e₁`), `t₀ = Σ H_k·s^k/k!²`, `t₁ = t₀'` and a constant `gK` (`log 2` less Euler's constant, which nothing here
needs to know):

    K₀(x) = (gK - log x)·e₀ + t₀                    (`kR_zero_eq`)
    x·K₁(x) = e₀ + 2s·((log x - gK)·e₁ - t₁)        (`kR_one_eq`)

Both sides solve `f' = -h/x`, `h' = -x·f`; the Wronskian of their difference with `(e₀, x²/2·e₁)` is constant, and 0 as
`x → 0`, so the difference is a multiple of `(e₀, -x²/2·e₁)`, which `gK` absorbs. As `K₀ > 0` is tiny at a large `x`, the
first line encloses `gK` (`gK_bounds`).
-/
module

public import Mathri.Special.BesselI.Order
public import Mathri.Special.BesselK.Int
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace Mathri.Special.BesselK

open Set Filter Topology Mathri.Special.BesselI

/-- `H_k`. -/
noncomputable def hsum : ℕ → ℝ
  | 0 => 0
  | k + 1 => hsum k + 1 / (k + 1)

/-- The coefficients `H_k/k!²`. -/
noncomputable def tc (k : ℕ) : ℝ := hsum k / (k.factorial : ℝ) ^ 2

theorem hsum_bounds (k : ℕ) : 0 ≤ hsum k ∧ hsum k ≤ k := by
  induction k with
  | zero => simp [hsum]
  | succ k ih =>
    have h1 : (1 : ℝ) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg k)
    have h2 : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
    simp only [hsum]; push_cast
    exact ⟨by linarith only [ih, h2], by linarith only [ih, h1]⟩

theorem tc_small : Small tc := fun k => by
  obtain ⟨h1, h2⟩ := hsum_bounds k
  have h3 : (k : ℝ) ≤ k.factorial := by exact_mod_cast Nat.self_le_factorial k
  have h4 : (0 : ℝ) < k.factorial := by positivity
  rw [tc, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) h4]
  nlinarith only [h2.trans h3, h4]

/-- `t₁ = t₀'`, with the coefficients `H_{k+1}/(k!·(k+1)!)`. -/
theorem der_tc (k : ℕ) : der tc k = hsum (k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
  rw [der, tc, Nat.factorial_succ]; push_cast; field_simp

/-- `(s·t₁)' = t₀ + e₁`. -/
theorem hasDerivAt_mul_t1 (s : ℝ) : HasDerivAt (fun s => s * E (der tc) s) (E tc s + E (ic 1) s) s := by
  refine ((hasDerivAt_id s).mul (hasDerivAt_E tc_small.der s)).congr_deriv ?_
  rw [one_mul, id]
  have s1 := tc_small.der.summable s
  have s2 := (tc_small.der.der.summable s).mul_left s
  have s0 := tc_small.summable s
  have s3 := (ic_small 1).summable s
  rw [E, E, E, E, ← tsum_mul_left, ← s0.tsum_add s3, s1.tsum_eq_zero_add, (s0.add s3).tsum_eq_zero_add]
  have e : ∀ k, tc (k + 1) * s ^ (k + 1) + ic 1 (k + 1) * s ^ (k + 1) =
      der tc (k + 1) * s ^ (k + 1) + s * (der (der tc) k * s ^ k) := fun k => by
    rw [show der (der tc) k = (k + 1) * der tc (k + 1) from rfl, der_tc]
    change hsum (k + 1) / ((k + 1).factorial : ℝ) ^ 2 * s ^ (k + 1) +
      1 / (((k + 1).factorial : ℝ) * ((k + 1 + 1).factorial : ℝ)) * s ^ (k + 1) = _
    rw [show hsum (k + 1 + 1) = hsum (k + 1) + 1 / (((k + 1 : ℕ) : ℝ) + 1) from rfl, Nat.factorial_succ (k + 1)]
    push_cast; field_simp; ring
  rw [tsum_congr e, ((summable_nat_add_iff 1).2 s1).tsum_add s2]
  simp [ic, tc, der, hsum]; ring

/-! ## The other solution -/

/-- `t₀ - log x·e₀`. -/
noncomputable def sA (x : ℝ) : ℝ := E tc (x ^ 2 / 4) - Real.log x * E (ic 0) (x ^ 2 / 4)

/-- `e₀ + 2s·(log x·e₁ - t₁)`. -/
noncomputable def sB (x : ℝ) : ℝ :=
  E (ic 0) (x ^ 2 / 4) + 2 * (Real.log x * (x ^ 2 / 4 * E (ic 1) (x ^ 2 / 4)) - x ^ 2 / 4 * E (der tc) (x ^ 2 / 4))

private theorem hsq (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (x / 2) x :=
  ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by norm_num; ring)

private theorem d0 (x : ℝ) : HasDerivAt (fun x => E (ic 0) (x ^ 2 / 4)) (E (ic 1) (x ^ 2 / 4) * (x / 2)) x := by
  have := hasDerivAt_E_sq (ic_small 0) x; rwa [der_ic] at this

private theorem d1 (x : ℝ) :
    HasDerivAt (fun x => x ^ 2 / 4 * E (ic 1) (x ^ 2 / 4)) (E (ic 0) (x ^ 2 / 4) * (x / 2)) x :=
  HasDerivAt.comp (h₂ := fun s => s * E (ic 1) s) x (hasDerivAt_mul_E1 (x ^ 2 / 4)) (hsq x)

private theorem d2 (x : ℝ) : HasDerivAt (fun x => x ^ 2 / 4 * E (der tc) (x ^ 2 / 4))
    ((E tc (x ^ 2 / 4) + E (ic 1) (x ^ 2 / 4)) * (x / 2)) x :=
  HasDerivAt.comp (h₂ := fun s => s * E (der tc) s) x (hasDerivAt_mul_t1 (x ^ 2 / 4)) (hsq x)

theorem hasDerivAt_sA {x : ℝ} (hx : 0 < x) : HasDerivAt sA (-(sB x / x)) x := by
  refine ((hasDerivAt_E_sq tc_small x).sub ((Real.hasDerivAt_log hx.ne').mul (d0 x))).congr_deriv ?_
  rw [sB]; field_simp; ring

theorem hasDerivAt_sB {x : ℝ} (hx : 0 < x) : HasDerivAt sB (-(x * sA x)) x := by
  refine ((d0 x).add ((((Real.hasDerivAt_log hx.ne').mul (d1 x)).sub (d2 x)).const_mul 2)).congr_deriv ?_
  rw [sA]; field_simp; ring

/-! ## The Wronskian -/

/-- `x·(D₁·I₀ + D₀·I₁)` for `(D₀, x D₁) = (K₀ - A, x K₁ - B)`. -/
private noncomputable def wr (x : ℝ) : ℝ :=
  (x * kR 1 x - sB x) * E (ic 0) (x ^ 2 / 4) + 2 * (kR 0 x - sA x) * (x ^ 2 / 4 * E (ic 1) (x ^ 2 / 4))

private theorem wr_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt wr 0 x := by
  refine ((((hasDerivAt_mul_kR_one hx).sub (hasDerivAt_sB hx)).mul (d0 x)).add
    ((((hasDerivAt_kR_zero hx).sub (hasDerivAt_sA hx)).const_mul 2).mul (d1 x))).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp; ring

private theorem const_pos {f : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f 0 x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x = f y := by
  have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ => 0) (C := 0)
    (fun x hx => (h x hx).hasDerivWithinAt) (fun _ _ => by simp) hy hx
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

private theorem cE {a : ℕ → ℝ} (h : Small a) : Continuous fun x : ℝ => E a (x ^ 2 / 4) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_E_sq h x).continuousAt

private theorem lim_K1 : Tendsto (fun x => x * kR 1 x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => Real.exp (-x) * (1 + x)) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x) * (1 + x)).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x hx
  · exact (mul_kR_one_bounds hx).1
  · exact (mul_kR_one_bounds hx).2

private theorem lim_K0 : Tendsto (fun x => x ^ 2 * kR 0 x) (𝓝[>] 0) (𝓝 0) := by
  have h1 := ((continuous_id.tendsto' (0 : ℝ) 0 rfl).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul lim_K1
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x hx
  · exact mul_nonneg (sq_nonneg x) (kR_zero_nonneg x)
  · have := mul_le_mul_of_nonneg_left (kR_zero_le_one hx) (sq_nonneg x)
    simp only [id]; linarith only [this]

private theorem wr_zero {x : ℝ} (hx : 0 < x) : wr x = 0 := by
  have hl : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have c0 := cE (ic_small 0)
  have c1 := cE (ic_small 1)
  have ct := cE tc_small
  have ct' := cE tc_small.der
  have e0 : E (ic 0) 0 = 1 := by rw [E, tsum_eq_single 0 (fun k hk => by simp [hk])]; simp [ic]
  have eB : sB = fun x => E (ic 0) (x ^ 2 / 4) + 2 * (x * Real.log x * (x / 4 * E (ic 1) (x ^ 2 / 4)) -
      x ^ 2 / 4 * E (der tc) (x ^ 2 / 4)) := by funext x; rw [sB]; ring
  have lB : Tendsto sB (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rw [eB]
    exact Continuous.tendsto' (by fun_prop) 0 1 (by simp [e0])
  have lA : Tendsto (fun x => x ^ 2 * sA x) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    rw [show (fun x => x ^ 2 * sA x) = fun x => x ^ 2 * E tc (x ^ 2 / 4) - x * (x * Real.log x) * E (ic 0) (x ^ 2 / 4) by
      funext x; rw [sA]; ring]
    exact Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  have l0 : Tendsto (fun x : ℝ => E (ic 0) (x ^ 2 / 4)) (𝓝[>] 0) (𝓝 1) :=
    (c0.tendsto' 0 1 (by simp [e0])).mono_left nhdsWithin_le_nhds
  have l1 : Tendsto (fun x : ℝ => E (ic 1) (x ^ 2 / 4) / 2) (𝓝[>] 0) (𝓝 (E (ic 1) 0 / 2)) :=
    ((c1.div_const 2).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have l2 := ((lim_K1.sub lB).mul l0).add ((lim_K0.sub lA).mul l1)
  have l3 : Tendsto wr (𝓝[>] 0) (𝓝 0) := by
    rw [sub_self, sub_self, zero_mul, zero_mul, add_zero] at l2
    refine l2.congr fun x => ?_
    rw [wr]; ring
  have l4 : Tendsto wr (𝓝[>] 0) (𝓝 (wr x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact const_pos (fun x hx => wr_deriv hx) hx hy
  exact tendsto_nhds_unique l4 l3

theorem E0_pos (x : ℝ) : 1 ≤ E (ic 0) (x ^ 2 / 4) := by
  have h := (ic_small 0).summable (x ^ 2 / 4)
  have h0 : ∀ k, 0 ≤ ic 0 k * (x ^ 2 / 4) ^ k := fun k => by unfold ic; positivity
  refine le_trans (le_of_eq ?_) (h.le_tsum 0 fun k _ => h0 k)
  simp [ic]

/-- The constant, `log 2` less Euler's constant. -/
noncomputable def gK : ℝ := (kR 0 1 - sA 1) / E (ic 0) (1 ^ 2 / 4)

private theorem key {x : ℝ} (hx : 0 < x) : kR 0 x - sA x = gK * E (ic 0) (x ^ 2 / 4) := by
  have h : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => (kR 0 x - sA x) / E (ic 0) (x ^ 2 / 4)) 0 x := fun x hx => by
    have hE : E (ic 0) (x ^ 2 / 4) ≠ 0 := (zero_lt_one.trans_le (E0_pos x)).ne'
    refine (((hasDerivAt_kR_zero hx).sub (hasDerivAt_sA hx)).div (d0 x) hE).congr_deriv ?_
    have := wr_zero hx
    rw [wr] at this
    rw [div_eq_zero_iff]; left
    simp only [Pi.sub_apply]
    field_simp
    linear_combination -2 * this
  have h1 := const_pos h hx one_pos
  rw [gK, ← h1, div_mul_cancel₀ _ (zero_lt_one.trans_le (E0_pos x)).ne']

/-- **`K₀` by its series.** -/
theorem kR_zero_eq {x : ℝ} (hx : 0 < x) :
    kR 0 x = (gK - Real.log x) * E (ic 0) (x ^ 2 / 4) + E tc (x ^ 2 / 4) := by
  have := key hx; rw [sA] at this; linear_combination this

/-- **`K₁` by its series.** -/
theorem kR_one_eq {x : ℝ} (hx : 0 < x) : x * kR 1 x = E (ic 0) (x ^ 2 / 4) +
    2 * (x ^ 2 / 4) * ((Real.log x - gK) * E (ic 1) (x ^ 2 / 4) - E (der tc) (x ^ 2 / 4)) := by
  have h1 := key hx
  have h2 := wr_zero hx
  rw [wr, h1] at h2
  have hE : E (ic 0) (x ^ 2 / 4) ≠ 0 := (zero_lt_one.trans_le (E0_pos x)).ne'
  have h3 : x * kR 1 x - sB x + 2 * gK * (x ^ 2 / 4 * E (ic 1) (x ^ 2 / 4)) = 0 := by
    apply mul_left_cancel₀ hE; rw [mul_zero]; linear_combination h2
  rw [sB] at h3; linear_combination h3

/-- **An enclosure of the constant**, as `0 ≤ K₀(x) ≤ e^(-x)·(1 + 1/x)`. -/
theorem gK_bounds {x : ℝ} (hx : 0 < x) :
    Real.log x - E tc (x ^ 2 / 4) / E (ic 0) (x ^ 2 / 4) ≤ gK ∧
      gK ≤ Real.log x - E tc (x ^ 2 / 4) / E (ic 0) (x ^ 2 / 4) +
        Real.exp (-x) * (1 + x) / x / E (ic 0) (x ^ 2 / 4) := by
  have hE0 := zero_lt_one.trans_le (E0_pos x)
  have h := kR_zero_eq hx
  have e : gK = Real.log x - E tc (x ^ 2 / 4) / E (ic 0) (x ^ 2 / 4) + kR 0 x / E (ic 0) (x ^ 2 / 4) := by
    rw [h]; field_simp; ring
  have h1 : 0 ≤ kR 0 x / E (ic 0) (x ^ 2 / 4) := div_nonneg (kR_zero_nonneg x) hE0.le
  have h2 : kR 0 x ≤ Real.exp (-x) * (1 + x) / x := by
    rw [le_div_iff₀ hx, mul_comm]
    exact (mul_le_mul_of_nonneg_left (kR_zero_le_one hx) hx.le).trans (mul_kR_one_bounds hx).2
  have h3 := div_le_div_of_nonneg_right h2 hE0.le
  exact ⟨by linarith only [e, h1], by linarith only [e, h3]⟩

end Mathri.Special.BesselK
