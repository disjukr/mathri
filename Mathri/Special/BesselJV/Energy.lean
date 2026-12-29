/-
The solutions of Bessel's equation of a real order `a ≥ 0` with their phase at infinity (`SV`), and the energy of
`Mathri.Special.BesselN.Rec` for them: at most the square of the amplitude from `x = a` on (`en_le`). `J_a` and `Y_a` are two (`sv_j`,
`sv_y`), and so is `cos t·J_a + sin t·Y_a` (`SV.rot`), which gives bounds of the pair as a vector (`vec`).
-/
module

public import Mathri.Special.BesselJV.Hankel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN Filter Topology

/-- `F` of order `a` and `G` of order `a + 1`, with `√x·F ~ r·cos (x + φ)`. -/
structure SV (a r φ : ℝ) (F G : ℝ → ℝ) : Prop where
  d0 : ∀ x, 0 < x → HasDerivAt F ((a * F x - x * G x) / x) x
  d1 : ∀ x, 0 < x → HasDerivAt (fun x => a * F x - x * G x) ((a ^ 2 - x ^ 2) * F x / x) x
  a0 : Asy r φ F
  a1 : Asy r (φ - Real.pi / 2) G

variable {a r φ : ℝ} {F G : ℝ → ℝ}

/-- `r = √(2/π)`. -/
noncomputable def rA : ℝ := √(2 / Real.pi)

/-- The phase of `J_a`. -/
noncomputable def phA (a : ℝ) : ℝ := -(Real.pi / 4) - a * (Real.pi / 2)

theorem rA_pos : 0 < rA := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
theorem rA_sq : rA ^ 2 = 2 / Real.pi := a_sq

theorem sv_j (h : 0 ≤ a) : SV a rA (phA a) (jV a) (jV (a + 1)) where
  d0 x hx := jV_has a hx
  d1 x hx := (jD_has a hx).congr_deriv (by ring)
  a0 := asy_jV h
  a1 := by
    have := asy_jV (add_nonneg h zero_le_one)
    rwa [show -(Real.pi / 4) - (a + 1) * (Real.pi / 2) = phA a - Real.pi / 2 by rw [phA]; ring] at this

theorem sv_y (h : 0 ≤ a) : SV a rA (phA a - Real.pi / 2) (yV a) (yV (a + 1)) where
  d0 x hx := (yV_eq (.inl h) hx).1
  d1 x hx := (yV_eq (.inl h) hx).2.congr_deriv (by ring)
  a0 := asy_yV h
  a1 := by
    have := asy_yV (add_nonneg h zero_le_one)
    rwa [show -(Real.pi / 4) - (a + 1) * (Real.pi / 2) - Real.pi / 2 = phA a - Real.pi / 2 - Real.pi / 2 by rw [phA]; ring] at this

private theorem rot_asy {f g : ℝ → ℝ} (hf : Asy r φ f) (hg : Asy r (φ - Real.pi / 2) g) (t : ℝ) :
    Asy r (φ - t) (fun x => Real.cos t * f x + Real.sin t * g x) := by
  have s := (hf.const_mul (Real.cos t)).add (hg.const_mul (Real.sin t))
  simp only [mul_zero, add_zero] at s
  refine s.congr fun x => ?_
  rw [show x + (φ - Real.pi / 2) = x + φ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two, show x + (φ - t) = x + φ - t by ring, Real.cos_sub]
  ring

theorem SV.rot {f g : ℝ → ℝ} (h : SV a r φ F G) (k : SV a r (φ - Real.pi / 2) f g) (t : ℝ) :
    SV a r (φ - t) (fun x => Real.cos t * F x + Real.sin t * f x) (fun x => Real.cos t * G x + Real.sin t * g x) where
  d0 x hx := (((h.d0 x hx).const_mul _).add ((k.d0 x hx).const_mul _)).congr_deriv (by ring)
  d1 x hx := by
    refine ((((h.d1 x hx).const_mul (Real.cos t)).add ((k.d1 x hx).const_mul (Real.sin t))).congr_of_eventuallyEq
      (.of_forall fun y => ?_)).congr_deriv (by ring)
    simp only [Pi.add_apply]; ring
  a0 := rot_asy h.a0 k.a0 t
  a1 := by
    have := rot_asy h.a1 k.a1 t
    rwa [show φ - Real.pi / 2 - t = φ - t - Real.pi / 2 by ring] at this

/-- A pair with `|cos t·p + sin t·q| ≤ B` for every `t` has `p² + q² ≤ B²`. -/
theorem vec {p q B : ℝ} (h : ∀ t, |Real.cos t * p + Real.sin t * q| ≤ B) : p ^ 2 + q ^ 2 ≤ B ^ 2 := by
  have B0 := (abs_nonneg _).trans (h 0)
  let z : ℂ := ⟨p, q⟩
  have h1 := h z.arg
  have n2 : ‖z‖ ^ 2 = p ^ 2 + q ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have e : ‖z‖ * (Real.cos z.arg * p + Real.sin z.arg * q) = ‖z‖ ^ 2 := by
    have c := Complex.norm_mul_cos_arg z
    have s := Complex.norm_mul_sin_arg z
    rw [n2]
    change ‖z‖ * Real.cos z.arg = p at c
    change ‖z‖ * Real.sin z.arg = q at s
    linear_combination p * c + q * s
  rw [← n2]
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; exact sq_nonneg B
  · have : Real.cos z.arg * p + Real.sin z.arg * q = ‖z‖ := by
      refine mul_left_cancel₀ h0.ne' (e.trans (sq _))
    rw [this, abs_of_pos h0] at h1
    exact pow_le_pow_left₀ h0.le h1 2

private theorem small {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Amp A f₀ f₁) {γ : ℝ → ℝ} (hγ : Tendsto γ atTop (𝓝 0)) {g : ℝ → ℝ}
    (hg : ∀ᶠ x in atTop, |g x| ≤ x * (f₀ x ^ 2 + f₁ x ^ 2)) : Tendsto (fun x => γ x * g x) atTop (𝓝 0) := by
  have a := (hγ.abs.mul_const (A + 1))
  rw [abs_zero, zero_mul] at a
  refine squeeze_zero_norm' ?_ a
  filter_upwards [h.eventually_le_const (by linarith only : A < A + 1), hg] with x hx hgx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hgx.trans hx) (abs_nonneg _)

theorem en_has (h : SV a r φ F G) {c x : ℝ} (hx : 0 < x) (hR : 0 < x ^ 2 - a ^ 2 + c) :
    HasDerivAt (fun x => en (a ^ 2) c x (F x) (a * F x - x * G x))
      (√(x ^ 2 - a ^ 2 + c) * (dph (a ^ 2) c (x ^ 2) * (2 * x)) * F x ^ 2) x := by
  have hF := h.d0 x hx
  have hD := h.d1 x hx
  have hX : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hr : HasDerivAt (fun x : ℝ => x ^ 2 - a ^ 2 + c) (2 * x) x := (hX.sub_const _).add_const _
  have hs := hr.sqrt hR.ne'
  have hp : HasDerivAt (fun x : ℝ => ph (a ^ 2) c (x ^ 2)) (dph (a ^ 2) c (x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp (h₂ := ph (a ^ 2) c) (h := fun x : ℝ => x ^ 2) x (ph_has hR.ne') hX
  have ha := hX.div (hr.const_mul 2) (by positivity)
  have hE := hs.mul ((((hD.add (ha.mul hF)).pow 2).div hr hR.ne').add (hp.mul (hF.pow 2)))
  refine hE.congr_deriv ?_
  have s2 : √(x ^ 2 - a ^ 2 + c) ^ 2 = x ^ 2 - a ^ 2 + c := Real.sq_sqrt hR.le
  have s0 : √(x ^ 2 - a ^ 2 + c) ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, ph]
  generalize F x = F at *
  generalize a * F - x * G x = D at *
  generalize dph (a ^ 2) c (x ^ 2) = Q
  generalize hs' : √(x ^ 2 - a ^ 2 + c) = s at *
  generalize hR' : x ^ 2 - a ^ 2 + c = R at *
  have hN : a ^ 2 = x ^ 2 + c - R := by linarith only [hR']
  have hx0 := hx.ne'
  have hR0 := hR.ne'
  rw [show 2 * x / (2 * s) = x * s / R by rw [← s2]; field_simp, hN]
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp
  ring

/-- The energy has the limit `r²`. -/
theorem en_lim (h : SV a r φ F G) (c : ℝ) :
    Tendsto (fun x => en (a ^ 2) c x (F x) (a * F x - x * G x)) atTop (𝓝 (r ^ 2)) := by
  have ih := amp_of h.a0 h.a1
  -- the coefficients, as functions of `y = 1/x`
  let ρ : ℝ → ℝ := fun y => 1 + (c - a ^ 2) * y ^ 2
  let α : ℝ → ℝ := fun y => 1 / √(ρ y)
  let k : ℝ → ℝ := fun y => a + 1 / (2 * ρ y)
  let f : ℝ → ℝ := fun y => 1 - c * y ^ 2 / ρ y + (1 / 4 + (a ^ 2 - c) * y ^ 2) * y ^ 2 / ρ y ^ 3
  have r0 : ρ 0 = 1 := by simp [ρ]
  have cρ : ContinuousAt ρ 0 := by fun_prop
  have r1 : ρ 0 ≠ 0 := by rw [r0]; norm_num
  have cs : ContinuousAt (fun y => √(ρ y)) 0 := cρ.sqrt
  have s1 : √(ρ 0) = 1 := by rw [r0, Real.sqrt_one]
  have cα : ContinuousAt α 0 := continuousAt_const.div cs (by rw [s1]; norm_num)
  have ck : ContinuousAt k 0 := continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul cρ) (by rw [r0]; norm_num))
  have cy : ContinuousAt (fun y : ℝ => y ^ 2) 0 := by fun_prop
  have cf : ContinuousAt f 0 := (continuousAt_const.sub ((continuousAt_const.mul cy).div cρ r1)).add
    (((continuousAt_const.add (continuousAt_const.mul cy)).mul cy).div (cρ.pow 3) (pow_ne_zero 3 r1))
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have t1 : Tendsto (fun x : ℝ => α x⁻¹ - 1) atTop (𝓝 0) := by
    have := (cα.tendsto.comp i).sub_const 1
    simpa [α, s1] using this
  have t2 : Tendsto (fun x : ℝ => (√(ρ x⁻¹) * f x⁻¹ + k x⁻¹ ^ 2 * x⁻¹ ^ 2 * α x⁻¹) - 1) atTop (𝓝 0) := by
    have := ((((cs.mul cf).add (((ck.pow 2).mul cy).mul cα)).tendsto).comp i).sub_const 1
    simpa [α, s1, f, r0] using this
  have t3 : Tendsto (fun x : ℝ => k x⁻¹ * x⁻¹ * α x⁻¹) atTop (𝓝 0) := by
    have := (((ck.mul continuousAt_id).mul cα).tendsto).comp i
    simp only [Pi.mul_apply, id, mul_zero, zero_mul] at this
    exact this
  have a1 := small ih t1 (g := fun x => x * G x ^ 2) (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (F x)]) hx.le)
  have a2 := small ih t2 (g := fun x => x * F x ^ 2) (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (G x)]) hx.le)
  have a3 := small ih t3 (g := fun x => x * (2 * G x * F x)) (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_mul, abs_of_pos hx]
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    rw [abs_le]; constructor
    · linarith only [sq_nonneg (G x + F x)]
    · linarith only [sq_nonneg (G x - F x)])
  have s := ((ih.add a1).add a2).sub a3
  simp only [add_zero, sub_zero] at s
  refine s.congr' ?_
  have hρ : ∀ᶠ x : ℝ in atTop, 0 < ρ x⁻¹ := (cρ.tendsto.comp i).eventually_const_lt (by rw [r0]; norm_num)
  filter_upwards [eventually_gt_atTop 0, hρ] with x hx hr
  have eR : x ^ 2 - a ^ 2 + c = x ^ 2 * ρ x⁻¹ := by simp only [ρ]; field_simp; ring
  have es : √(x ^ 2 - a ^ 2 + c) = x * √(ρ x⁻¹) := by rw [eR, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have q0 := (Real.sqrt_pos.2 hr).ne'
  have q2 : √(ρ x⁻¹) ^ 2 = ρ x⁻¹ := Real.sq_sqrt hr.le
  simp only [en, es]
  simp only [ph, eR, α, k, f]
  generalize ρ x⁻¹ = P at *
  generalize √P = S at *
  subst q2
  field_simp
  ring

/-- **The energy is at most `r²`** from `x = a` on. -/
theorem en_le (h : SV a r φ F G) (a0 : 0 ≤ a) {c x : ℝ} (hc : Adm (a ^ 2) c) (h0 : 0 < x)
    (hx : a ≤ x) : en (a ^ 2) c x (F x) (a * F x - x * G x) ≤ r ^ 2 := by
  have hX : ∀ y, x ≤ y → 0 < y ∧ a ^ 2 ≤ y ^ 2 := fun y hy =>
    ⟨h0.trans_le hy, pow_le_pow_left₀ a0 (hx.trans hy) 2⟩
  have d := fun y (hy : x ≤ y) => en_has h (c := c) (hX y hy).1 (hc.R (hX y hy).2)
  have m : MonotoneOn (fun x => en (a ^ 2) c x (F x) (a * F x - x * G x)) (Set.Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy := interior_subset hy
    rw [(d y hy).deriv]
    have a := dph_nonneg hc (hX y hy).2
    have b := (hX y hy).1
    positivity
  exact ge_of_tendsto (en_lim h c) ((eventually_ge_atTop x).mono fun y hy => m Set.self_mem_Ici hy hy)

/-! ## The number `c` -/

/-- A `c` for the energy where `g ≤ 1/5` and `r ≥ 2000/343`: small against `r²`. -/
theorem c_ex {a R : ℝ} (hR : 2000 / 343 ≤ R) (hg : a ^ 2 ≤ 1 / 5 * R ^ 3) :
    ∃ c, Adm (a ^ 2) c ∧ 0 < c ∧ c ≤ 543 / 1000 * R ^ 2 ∧ c ≤ (R ^ 2 + a ^ 2) / 4 + a ^ 2 := by
  have R2 : 33 ≤ R ^ 2 := by have := pow_le_pow_left₀ (by norm_num) hR 2; linarith only [this]
  have N0 : 0 ≤ a ^ 2 := sq_nonneg a
  by_cases h4 : 4 ≤ a ^ 2
  · obtain ⟨c, c0, c3⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = 4 * (a ^ 2) ^ 2 := by
      refine ⟨(4 * (a ^ 2) ^ 2) ^ (1 / 3 : ℝ), by positivity, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    generalize a ^ 2 = N at *
    have cN : c ≤ N := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) N0 ?_
      rw [c3]; have := mul_nonneg (sub_nonneg.2 h4) (sq_nonneg N); linarith only [this]
    have c4 : 4 ≤ c := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) c0.le ?_
      rw [c3]; have := mul_le_mul h4 h4 (by norm_num) N0; linarith only [this]
    have c2 : 3 / 2 * N ≤ c ^ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [← pow_mul, mul_comm 2 3, pow_mul, c3]
      have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ N ^ 3)
      linarith only [this, (by positivity : 0 ≤ N ^ 3)]
    refine ⟨c, ⟨N0, by linarith only [c4], by linarith only [c2, c0], ?_⟩, c0, ?_, by linarith only [cN, N0, R2]⟩
    · have := mul_le_mul_of_nonneg_right cN c0.le
      have p : 0 ≤ N * c := by positivity
      rw [c3]; linarith only [this, p, sq_nonneg N]
    · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have := pow_le_pow_left₀ N0 hg 2
      have p : 0 ≤ R ^ 6 := by positivity
      rw [c3]; linarith only [this, p]
  · have h4 := not_le.1 h4
    generalize a ^ 2 = N at *
    rcases le_total N 1 with h1 | h1
    · refine ⟨1, ⟨N0, by norm_num, by linarith only [h1], ?_⟩, one_pos, by linarith only [R2], by linarith only [R2, N0]⟩
      have := mul_le_mul_of_nonneg_left h1 N0; linarith only [this, N0]
    · refine ⟨N, ⟨N0, by linarith only [h1], ?_, ?_⟩, by linarith only [h1], by linarith only [R2, h4], by linarith only [R2, N0]⟩
      · have := mul_le_mul_of_nonneg_left h1 N0; linarith only [this, h1]
      · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg N); linarith only [this, sq_nonneg N]

end Mathri.Special.BesselJV
