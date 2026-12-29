/-
The oscillating form of `Mathri.Special.BesselN.Osc` for a real order `a ≥ 0`: `oY` with `x·oY' = oD`, its phase at infinity (`oY_asy`),
and the Wronskian of two functions with a phase (`wr_lim`).
-/
module

public import Mathri.Special.BesselJV.Energy
public import Mathri.Special.BesselN.Osc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Filter Topology

/-- The phase. -/
noncomputable def thV (a : ℝ) (δ x : ℝ) : ℝ := √(x ^ 2 - a ^ 2) - a * Real.arccos (a / x) + δ

/-- `y`. -/
noncomputable def oY (a : ℝ) (δ : ℝ) (p q : Pol) (x : ℝ) : ℝ :=
  √(uN (a ^ 2) x) * (pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.cos (thV a δ x) - pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.sin (thV a δ x))

noncomputable def oD (a : ℝ) (δ : ℝ) (p q : Pol) (x : ℝ) : ℝ :=
  dF p q (uN (a ^ 2) x) (gN (a ^ 2) x) (Real.cos (thV a δ x)) (Real.sin (thV a δ x))

theorem thV_has {a : ℝ} {x : ℝ} (δ : ℝ) (a0 : 0 ≤ a) (hx : 0 < x) (h : a ^ 2 < x ^ 2) : HasDerivAt (thV a δ) (1 / (x * uN (a ^ 2) x)) x := by
  have h0 := sub_pos.2 h
  have hn : a < x := lt_of_pow_lt_pow_left₀ 2 hx.le h
  have ax : HasDerivAt (fun x : ℝ => x ^ 2 - a ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).sub_const (a ^ 2)
  have s := Real.sqrt_pos.2 h0
  have q1 : a / x < 1 := (div_lt_one hx).2 hn
  have q0 : (0 : ℝ) ≤ a / x := by positivity
  have hq : HasDerivAt (fun x : ℝ => a / x) (-(a / x ^ 2)) x :=
    ((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne').congr_deriv (by simp only [id]; ring)
  have c := (Real.hasDerivAt_arccos (by linarith only [q0]) q1.ne).comp x hq
  have e : √(1 - (a / x) ^ 2) = √(x ^ 2 - a ^ 2) / x := by
    rw [show 1 - (a / x) ^ 2 = (x ^ 2 - a ^ 2) / x ^ 2 by field_simp, Real.sqrt_div h0.le, Real.sqrt_sq hx.le]
  refine (((ax.sqrt h0.ne').sub (c.const_mul a)).add_const δ).congr_deriv ?_
  rw [e, uN]
  have s2 := Real.sq_sqrt h0.le
  generalize √(x ^ 2 - a ^ 2) = r at *
  field_simp
  linear_combination -s2

private theorem sqrt_has {N x : ℝ} (h : N < x ^ 2) : HasDerivAt (fun x => √(uN N x)) (-(x * uN N x ^ 2) * (√(uN N x) / 2)) x := by
  have u0 := uN_pos h
  refine ((uN_has h).sqrt u0.ne').congr_deriv ?_
  have s := (Real.sqrt_pos.2 u0).ne'
  have s2 := Real.sq_sqrt u0.le
  field_simp
  rw [s2]

theorem oY_has {a : ℝ} {x : ℝ} (δ : ℝ) (p q : Pol) (a0 : 0 ≤ a) (hx : 0 < x) (h : a ^ 2 < x ^ 2) :
    HasDerivAt (oY a δ p q) (oD a δ p q x / x) x := by
  have t := thV_has δ a0 hx h
  refine ((sqrt_has h).mul (((pe_has 0 h p).mul t.cos).sub ((pe_has 0 h q).mul t.sin))).congr_deriv ?_
  have u0 := uN_pos h
  have e := x_sq h
  simp only [oD, dF, zero_add, Pi.sub_apply, Pi.mul_apply]
  generalize uN (a ^ 2) x = u at *
  generalize gN (a ^ 2) x = g at *
  rw [← e]
  field_simp
  ring

theorem oD_has {a : ℝ} {x : ℝ} (δ : ℝ) (p q : Pol) (a0 : 0 ≤ a) (hx : 0 < x) (h : a ^ 2 < x ^ 2) :
    HasDerivAt (oD a δ p q) (((a ^ 2 - x ^ 2) * oY a δ p q x + √(uN (a ^ 2) x) * (x ^ 2 * uN (a ^ 2) x) *
      (rs 2 p q (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.cos (thV a δ x) - rs (-2) q p (uN (a ^ 2) x) (gN (a ^ 2) x) * Real.sin (thV a δ x))) / x) x := by
  have t := thV_has δ a0 hx h
  have u0 := uN_pos h
  have hu := uN_has h
  have hg := gN_has h
  have P0 := pe_has 0 h p
  have P1 := pe_has 1 h p
  have Q0 := pe_has 0 h q
  have Q1 := pe_has 1 h q
  refine ((sqrt_has h).mul (((((hu.add hg).div hu u0.ne').neg).mul ((((P0.div_const 2).add P1).mul t.cos).sub
    (((Q0.div_const 2).add Q1).mul t.sin))).sub (((hasDerivAt_const x (1 : ℝ)).div hu u0.ne').mul
      ((P0.mul t.sin).add (Q0.mul t.cos))))).congr_deriv ?_
  have e := x_sq h
  have e2 : a ^ 2 - x ^ 2 = -(1 / uN (a ^ 2) x ^ 2) := by
    have := uN_sq h
    field_simp; linear_combination -this
  simp only [oY, rs, zero_add, one_add_one_eq_two, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, e2]
  generalize uN (a ^ 2) x = u at *
  generalize gN (a ^ 2) x = g at *
  obtain rfl : g = x ^ 2 * u ^ 3 - u := by linear_combination -e
  field_simp
  ring

private theorem nb {A b : ℝ → ℝ} (hA : Tendsto A atTop (𝓝 0)) (hb : ∀ x, |b x| ≤ 1) : Tendsto (fun x => A x * b x) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_) (by simpa using hA.abs)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

private theorem pe_lim (k : ℕ) {u g : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) : ∀ p : Pol,
    Tendsto (fun x => pe k p (u x) (g x)) atTop (𝓝 (pe k p 0 0))
  | [] => by simp [pe]
  | (c, i, j) :: p => by
    simpa [pe] using (((hu.pow i).const_mul ((c : ℝ) * ((i : ℝ) + 3 * j) ^ k)).mul (hg.pow j)).add (pe_lim k hu hg p)

private theorem gN_lim (N : ℝ) : Tendsto (gN N) atTop (𝓝 0) := by
  have := ((uN_lim N).pow 3).const_mul N
  rw [zero_pow (by norm_num), mul_zero] at this
  exact this

private theorem xu_lim (N : ℝ) : Tendsto (fun x => x * uN N x) atTop (𝓝 1) := by
  have c : ContinuousAt (fun y : ℝ => 1 / √(1 - N * y ^ 2)) 0 := by
    refine continuousAt_const.div (by fun_prop) ?_
    simp
  have := c.tendsto.comp tendsto_inv_atTop_zero
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, Real.sqrt_one, div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp, uN]
  rw [show x ^ 2 - N = x ^ 2 * (1 - N * x⁻¹ ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  field_simp

private theorem th_lim {a : ℝ} (a0 : 0 ≤ a) (δ : ℝ) : Tendsto (fun x => thV a δ x - (x + (δ - a * (Real.pi / 2)))) atTop (𝓝 0) := by
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have la : Tendsto (fun x : ℝ => a * (Real.arccos (a * x⁻¹) - Real.pi / 2)) atTop (𝓝 0) := by
    have c : ContinuousAt (fun y : ℝ => a * (Real.arccos (a * y) - Real.pi / 2)) 0 := by
      have := Real.continuous_arccos; fun_prop
    have := c.tendsto.comp i
    rw [mul_zero, Real.arccos_zero, sub_self, mul_zero] at this
    exact this
  have b : Tendsto (fun x : ℝ => a ^ 2 * (x + √(x ^ 2 - a ^ 2))⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x + √(x ^ 2 - a ^ 2)) atTop atTop :=
      tendsto_atTop_mono (fun x => le_add_of_nonneg_right (Real.sqrt_nonneg _)) tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp this).const_mul (a ^ 2)
  have s := (b.neg).sub la
  rw [neg_zero, sub_zero] at s
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop a] with x hx hn
  have h0 : 0 < x ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hn a0 two_ne_zero)
  have r0 := Real.sqrt_nonneg (x ^ 2 - a ^ 2)
  have r2 := Real.sq_sqrt h0.le
  rw [thV, div_eq_mul_inv]
  generalize √(x ^ 2 - a ^ 2) = r at *
  have : a ^ 2 * (x + r)⁻¹ = x - r := by
    have : x + r ≠ 0 := by positivity
    field_simp; linear_combination r2
  rw [this]; ring_nf

private theorem cs_lim {a : ℝ} (a0 : 0 ≤ a) (δ : ℝ) :
    Tendsto (fun x => Real.cos (thV a δ x) - Real.cos (x + (δ - a * (Real.pi / 2)))) atTop (𝓝 0) ∧
      Tendsto (fun x => Real.sin (thV a δ x) - Real.sin (x + (δ - a * (Real.pi / 2)))) atTop (𝓝 0) := by
  have h : Tendsto (fun x => |thV a δ x - (x + (δ - a * (Real.pi / 2)))|) atTop (𝓝 0) := by simpa using (th_lim a0 δ).abs
  exact ⟨squeeze_zero_norm (fun x => Real.abs_cos_sub_cos_le _ _) h, squeeze_zero_norm (fun x => Real.abs_sin_sub_sin_le _ _) h⟩

theorem oY_asy {a : ℝ} (a0 : 0 ≤ a) (δ : ℝ) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) :
    Tendsto (fun x => √x * oY a δ p q x - Real.cos (x + (δ - a * (Real.pi / 2)))) atTop (𝓝 0) ∧
      Tendsto (fun x => oD a δ p q x / √x + Real.sin (x + (δ - a * (Real.pi / 2)))) atTop (𝓝 0) := by
  have hu := uN_lim (a ^ 2)
  have hg := gN_lim (a ^ 2)
  have xu := xu_lim (a ^ 2)
  have P0 := pe_lim 0 hu hg p
  have P1 := pe_lim 1 hu hg p
  have Q0 := pe_lim 0 hu hg q
  have Q1 := pe_lim 1 hu hg q
  rw [hp] at P0
  rw [hq] at Q0
  obtain ⟨c, s⟩ := cs_lim a0 δ
  have sx : Tendsto (fun x => √(x * uN (a ^ 2) x)) atTop (𝓝 1) := by simpa using xu.sqrt
  have si : Tendsto (fun x => (√(x * uN (a ^ 2) x))⁻¹) atTop (𝓝 1) := by simpa using sx.inv₀ one_ne_zero
  have cb : ∀ x, |Real.cos (thV a δ x)| ≤ 1 := fun x => Real.abs_cos_le_one _
  have sb : ∀ x, |Real.sin (thV a δ x)| ≤ 1 := fun x => Real.abs_sin_le_one _
  have pos : ∀ᶠ x : ℝ in atTop, 0 < x ∧ a ^ 2 < x ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop a] with x hx hn
    exact ⟨hx, pow_lt_pow_left₀ hn a0 two_ne_zero⟩
  constructor
  · have k1 : Tendsto (fun x => √(x * uN (a ^ 2) x) * pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) - 1) atTop (𝓝 0) := by
      simpa using (sx.mul P0).sub_const 1
    have k2 : Tendsto (fun x => √(x * uN (a ^ 2) x) * pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x)) atTop (𝓝 0) := by
      simpa using sx.mul Q0
    have t := ((nb k1 cb).sub (nb k2 sb)).add c
    rw [sub_zero, add_zero] at t
    refine t.congr' ?_
    filter_upwards [pos] with x hx
    rw [oY, Real.sqrt_mul hx.1.le]; ring
  · have ui : Tendsto (fun x => uN (a ^ 2) x * (x * uN (a ^ 2) x) ^ 2 * (√(x * uN (a ^ 2) x))⁻¹) atTop (𝓝 0) := by
      simpa using (hu.mul (xu.pow 2)).mul si
    have k1 : Tendsto (fun x => (√(x * uN (a ^ 2) x))⁻¹ * pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) - 1 -
        uN (a ^ 2) x * (x * uN (a ^ 2) x) ^ 2 * (√(x * uN (a ^ 2) x))⁻¹ *
          (pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) / 2 + pe 1 q (uN (a ^ 2) x) (gN (a ^ 2) x))) atTop (𝓝 0) := by
      simpa using ((si.mul P0).sub_const 1).sub (ui.mul ((Q0.div_const 2).add Q1))
    have k2 : Tendsto (fun x => (√(x * uN (a ^ 2) x))⁻¹ * pe 0 q (uN (a ^ 2) x) (gN (a ^ 2) x) +
        uN (a ^ 2) x * (x * uN (a ^ 2) x) ^ 2 * (√(x * uN (a ^ 2) x))⁻¹ *
          (pe 0 p (uN (a ^ 2) x) (gN (a ^ 2) x) / 2 + pe 1 p (uN (a ^ 2) x) (gN (a ^ 2) x))) atTop (𝓝 0) := by
      simpa using (si.mul Q0).add (ui.mul ((P0.div_const 2).add P1))
    have t := (((nb k1 sb).add (nb k2 cb)).add s).neg
    simp only [add_zero, neg_zero] at t
    refine t.congr' ?_
    filter_upwards [pos] with x hx
    have u0 := uN_pos hx.2
    have e := x_sq hx.2
    rw [oD, dF, Real.sqrt_mul hx.1.le]
    have x0 := Real.sqrt_pos.2 hx.1
    have v0 := Real.sqrt_pos.2 u0
    have x2 := Real.sq_sqrt hx.1.le
    have v2 := Real.sq_sqrt u0.le
    rw [show uN (a ^ 2) x + gN (a ^ 2) x = x ^ 2 * uN (a ^ 2) x ^ 3 from e.symm]
    generalize gN (a ^ 2) x = g at *
    generalize uN (a ^ 2) x = u at *
    generalize √x = X at *
    generalize √u = U at *
    generalize pe 0 p u g = p0 at *
    generalize pe 1 p u g = p1 at *
    generalize pe 0 q u g = q0 at *
    generalize pe 1 q u g = q1 at *
    generalize Real.cos (thV a δ x) = cc at *
    generalize Real.sin (thV a δ x) = ss at *
    clear sb cb k1 k2 ui si sx c s P0 P1 Q0 Q1 xu hu hg t e pos hp hq
    subst x2 v2
    field_simp
    ring


/-! ## Wronskians -/

/-- `x·F'/√x + r·sin → 0`. -/
theorem SV.asy_d {a r φ : ℝ} {F G : ℝ → ℝ} (h : SV a r φ F G) :
    Tendsto (fun x => (a * F x - x * G x) / √x + r * Real.sin (x + φ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun x : ℝ => a * x⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul a
  have s := ((hc.mul h.a0).add ((nb hc (b := fun x => Real.cos (x + φ)) fun x => Real.abs_cos_le_one _).const_mul r)).sub h.a1
  simp only [mul_zero, add_zero, sub_zero] at s
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have q := (Real.sqrt_pos.2 hx).ne'
  have q2 := Real.sq_sqrt hx.le
  rw [show x + (φ - Real.pi / 2) = x + φ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  generalize √x = r at *
  subst q2
  field_simp; ring

/-- The Wronskian of two functions with a phase: its limit. -/
theorem wr_lim {r s φ ψ : ℝ} {F D y d : ℝ → ℝ} (a0 : Tendsto (fun x => √x * F x - r * Real.cos (x + φ)) atTop (𝓝 0))
    (a1 : Tendsto (fun x => D x / √x + r * Real.sin (x + φ)) atTop (𝓝 0))
    (y0 : Tendsto (fun x => √x * y x - s * Real.cos (x + ψ)) atTop (𝓝 0))
    (y1 : Tendsto (fun x => d x / √x + s * Real.sin (x + ψ)) atTop (𝓝 0)) :
    Tendsto (fun x => F x * d x - D x * y x) atTop (𝓝 (r * s * Real.sin (φ - ψ))) := by
  have cb : ∀ ψ x : ℝ, |Real.cos (x + ψ)| ≤ 1 := fun ψ x => Real.abs_cos_le_one _
  have sb : ∀ ψ x : ℝ, |Real.sin (x + ψ)| ≤ 1 := fun ψ x => Real.abs_sin_le_one _
  have t := ((((nb y1 (cb φ)).const_mul r).sub ((nb a0 (sb ψ)).const_mul s)).add (a0.mul y1)).add
    ((((nb y0 (sb φ)).const_mul r).sub ((nb a1 (cb ψ)).const_mul s)).sub (a1.mul y0))
  simp only [mul_zero, sub_zero, add_zero] at t
  have t := t.add_const (r * s * Real.sin (φ - ψ))
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have x0 := (Real.sqrt_pos.2 hx).ne'
  have e : Real.sin (φ - ψ) = Real.sin (x + φ) * Real.cos (x + ψ) - Real.cos (x + φ) * Real.sin (x + ψ) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [e]
  generalize √x = X at *
  field_simp
  ring

/-- **The Wronskian of two solutions** of the same order. -/
theorem SV.wr {a r s φ ψ : ℝ} {F G f g : ℝ → ℝ} (h : SV a r φ F G) (k : SV a s ψ f g) {x : ℝ} (hx : 0 < x) :
    F x * (a * f x - x * g x) - (a * F x - x * G x) * f x = r * s * Real.sin (φ - ψ) := by
  have d : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x => F x * (a * f x - x * g x) - (a * F x - x * G x) * f x) 0 (Set.Ioi 0) z :=
    fun z hz => by
      have hz : 0 < z := hz
      refine ((((h.d0 z hz).mul (k.d1 z hz)).sub ((h.d1 z hz).mul (k.d0 z hz))).congr_deriv ?_).hasDerivWithinAt
      field_simp; ring
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (wr_lim h.a0 h.asy_d k.a0 k.asy_d)
  filter_upwards [eventually_gt_atTop 0] with y hy
  have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (fun _ _ => by simp) (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy)
  rw [zero_mul] at this
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm

/-- `J_a·(x·Y_a') - (x·J_a')·Y_a = 2/π`. -/
theorem wr_jy {a x : ℝ} (h : 0 ≤ a) (hx : 0 < x) : jV a x * yD a x - jD a x * yV a x = 2 / Real.pi := by
  have := (sv_j h).wr (sv_y h) hx
  rwa [show phA a - (phA a - Real.pi / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one, ← sq, rA_sq] at this

end Mathri.Special.BesselJV
