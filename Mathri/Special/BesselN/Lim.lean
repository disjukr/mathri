/-
The energies of `Mathri.Special.BesselN.Rec` at infinity: `x·(F_n² + F_{n+1}²)` has the same limit `A` for every order `n`
(`Amp`, `amp_n`), `2/π` for `J` and for `Y` (`amp_j`, `amp_y`), and so has the energy, which therefore is at most `A`
from `x = n` on (`en_le`). The Wronskian of `J` and `Y` is `2/π` too (`wr_jy`).
-/
module

public import Mathri.Special.BesselN.Cross
import Mathri.Special.BesselJ.Asym
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ Filter Topology

/-- `x·(f₀² + f₁²) → A`. -/
def Amp (A : ℝ) (f₀ f₁ : ℝ → ℝ) : Prop := Tendsto (fun x => x * (f₀ x ^ 2 + f₁ x ^ 2)) atTop (𝓝 A)

private theorem bdd {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Amp A f₀ f₁) : ∀ᶠ x in atTop, 0 < x ∧ x * (f₀ x ^ 2 + f₁ x ^ 2) ≤ A + 1 :=
  (eventually_gt_atTop 0).and (h.eventually_le_const (by linarith only))

private theorem small {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Amp A f₀ f₁) {γ : ℝ → ℝ} (hγ : Tendsto γ atTop (𝓝 0)) {g : ℝ → ℝ}
    (hg : ∀ᶠ x in atTop, |g x| ≤ x * (f₀ x ^ 2 + f₁ x ^ 2)) : Tendsto (fun x => γ x * g x) atTop (𝓝 0) := by
  have a := (hγ.abs.mul_const (A + 1))
  rw [abs_zero, zero_mul] at a
  refine squeeze_zero_norm' ?_ a
  filter_upwards [bdd h, hg] with x hx hgx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hgx.trans hx.2) (abs_nonneg _)

theorem amp_n {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Amp A f₀ f₁) : ∀ n : ℕ, Amp A (sN f₀ f₁ n) (sN f₀ f₁ (n + 1))
  | 0 => h
  | n + 1 => by
    have ih := amp_n h n
    have hc : Tendsto (fun x : ℝ => 2 * ((n : ℝ) + 1) * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 * ((n : ℝ) + 1))
    have h1 : Tendsto (fun x : ℝ => (2 * ((n : ℝ) + 1) * x⁻¹) ^ 2) atTop (𝓝 0) := by simpa using hc.pow 2
    have a := small ih h1 (g := fun x => x * sN f₀ f₁ (n + 1) x ^ 2) (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (sN f₀ f₁ n x)]) hx.le)
    have b := small ih hc (g := fun x => x * (2 * sN f₀ f₁ (n + 1) x * sN f₀ f₁ n x)) (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [abs_mul, abs_of_pos hx]
      refine mul_le_mul_of_nonneg_left ?_ hx.le
      rw [abs_le]; constructor
      · linarith only [sq_nonneg (sN f₀ f₁ (n + 1) x + sN f₀ f₁ n x)]
      · linarith only [sq_nonneg (sN f₀ f₁ (n + 1) x - sN f₀ f₁ n x)])
    have s := (ih.add a).sub b
    rw [add_zero, sub_zero] at s
    refine s.congr fun x => ?_
    rw [sN_rec]; ring

/-- The energy of order `n` has the limit `A` too. -/
theorem en_lim {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Amp A f₀ f₁) (n : ℕ) (c : ℝ) :
    Tendsto (fun x => en (n ^ 2) c x (sN f₀ f₁ n x) (dN f₀ f₁ n x)) atTop (𝓝 A) := by
  have ih := amp_n h n
  -- the coefficients, as functions of `y = 1/x`
  let ρ : ℝ → ℝ := fun y => 1 + (c - (n : ℝ) ^ 2) * y ^ 2
  let α : ℝ → ℝ := fun y => 1 / √(ρ y)
  let k : ℝ → ℝ := fun y => n + 1 / (2 * ρ y)
  let f : ℝ → ℝ := fun y => 1 - c * y ^ 2 / ρ y + (1 / 4 + ((n : ℝ) ^ 2 - c) * y ^ 2) * y ^ 2 / ρ y ^ 3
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
  have a1 := small ih t1 (g := fun x => x * sN f₀ f₁ (n + 1) x ^ 2) (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (sN f₀ f₁ n x)]) hx.le)
  have a2 := small ih t2 (g := fun x => x * sN f₀ f₁ n x ^ 2) (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (sN f₀ f₁ (n + 1) x)]) hx.le)
  have a3 := small ih t3 (g := fun x => x * (2 * sN f₀ f₁ (n + 1) x * sN f₀ f₁ n x)) (by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abs_mul, abs_of_pos hx]
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    rw [abs_le]; constructor
    · linarith only [sq_nonneg (sN f₀ f₁ (n + 1) x + sN f₀ f₁ n x)]
    · linarith only [sq_nonneg (sN f₀ f₁ (n + 1) x - sN f₀ f₁ n x)])
  have s := ((ih.add a1).add a2).sub a3
  simp only [add_zero, sub_zero] at s
  refine s.congr' ?_
  have hρ : ∀ᶠ x : ℝ in atTop, 0 < ρ x⁻¹ := (cρ.tendsto.comp i).eventually_const_lt (by rw [r0]; norm_num)
  filter_upwards [eventually_gt_atTop 0, hρ] with x hx hr
  have eR : x ^ 2 - (n : ℝ) ^ 2 + c = x ^ 2 * ρ x⁻¹ := by simp only [ρ]; field_simp; ring
  have es : √(x ^ 2 - (n : ℝ) ^ 2 + c) = x * √(ρ x⁻¹) := by rw [eR, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have q0 := (Real.sqrt_pos.2 hr).ne'
  have q2 : √(ρ x⁻¹) ^ 2 = ρ x⁻¹ := Real.sq_sqrt hr.le
  simp only [en, es]
  simp only [ph, dN, eR, α, k, f]
  generalize ρ x⁻¹ = P at *
  generalize √P = S at *
  subst q2
  field_simp
  ring

/-- **The energy is at most `A`** from `x = n` on. -/
theorem en_le {A : ℝ} {f₀ f₁ : ℝ → ℝ} (h : Sol f₀ f₁) (hA : Amp A f₀ f₁) {n : ℕ} {c x : ℝ} (hc : Adm (n ^ 2) c) (h0 : 0 < x)
    (hx : (n : ℝ) ≤ x) : en (n ^ 2) c x (sN f₀ f₁ n x) (dN f₀ f₁ n x) ≤ A := by
  have hX : ∀ y, x ≤ y → 0 < y ∧ (n : ℝ) ^ 2 ≤ y ^ 2 := fun y hy =>
    ⟨h0.trans_le hy, pow_le_pow_left₀ n.cast_nonneg (hx.trans hy) 2⟩
  have d := fun y (hy : x ≤ y) => en_has h n (c := c) (hX y hy).1 (hc.R (hX y hy).2)
  have m : MonotoneOn (fun x => en (n ^ 2) c x (sN f₀ f₁ n x) (dN f₀ f₁ n x)) (Set.Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy := interior_subset hy
    rw [(d y hy).deriv]
    have a := dph_nonneg hc (hX y hy).2
    have b := (hX y hy).1
    positivity
  exact ge_of_tendsto (en_lim hA n c) ((eventually_ge_atTop x).mono fun y hy => m Set.self_mem_Ici hy hy)

/-! ## `J` and `Y` -/

private theorem sum_amp {f₀ f₁ : ℝ → ℝ} {g₀ g₁ : ℝ → ℝ} (h0 : ∀ x, 0 < x → |f₀ x - √(2 / (Real.pi * x)) * g₀ x| ≤ √(2 / (Real.pi * x)) * (1 / x))
    (h1 : ∀ x, 0 < x → |f₁ x - √(2 / (Real.pi * x)) * g₁ x| ≤ √(2 / (Real.pi * x)) * (1 / x)) (hg : ∀ x, g₀ x ^ 2 + g₁ x ^ 2 = 1) :
    Amp (2 / Real.pi) f₀ f₁ := by
  have hp := Real.pi_pos
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have b : Tendsto (fun x : ℝ => 2 / Real.pi * (4 * x⁻¹ + 2 * x⁻¹ ^ 2)) atTop (𝓝 0) := by
    simpa using ((i.const_mul 4).add ((i.pow 2).const_mul 2)).const_mul (2 / Real.pi)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ b)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hA : 0 < √(2 / (Real.pi * x)) := Real.sqrt_pos.2 (by positivity)
  have hA2 : √(2 / (Real.pi * x)) ^ 2 = 2 / Real.pi * x⁻¹ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have a0 := h0 x hx
  have a1 := h1 x hx
  have hgx := hg x
  generalize √(2 / (Real.pi * x)) = a at *
  obtain ⟨u, hu⟩ : ∃ u, f₀ x = a * (g₀ x + u) := ⟨f₀ x / a - g₀ x, by field_simp; ring⟩
  obtain ⟨v, hv⟩ : ∃ v, f₁ x = a * (g₁ x + v) := ⟨f₁ x / a - g₁ x, by field_simp; ring⟩
  rw [hu, show a * (g₀ x + u) - a * g₀ x = a * u by ring, abs_mul, abs_of_pos hA, one_div] at a0
  rw [hv, show a * (g₁ x + v) - a * g₁ x = a * v by ring, abs_mul, abs_of_pos hA, one_div] at a1
  have a0 := le_of_mul_le_mul_left a0 hA
  have a1 := le_of_mul_le_mul_left a1 hA
  have i0 : 0 < x⁻¹ := inv_pos.2 hx
  have g0 : |g₀ x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith only [hgx, sq_nonneg (g₁ x)])
  have g1 : |g₁ x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith only [hgx, sq_nonneg (g₀ x)])
  have m0 := mul_le_mul g0 a0 (abs_nonneg _) zero_le_one
  have m1 := mul_le_mul g1 a1 (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at m0 m1
  have u2 : u ^ 2 ≤ x⁻¹ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a0 2
  have v2 : v ^ 2 ≤ x⁻¹ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
  rw [hu, hv, Real.norm_eq_abs, show x * ((a * (g₀ x + u)) ^ 2 + (a * (g₁ x + v)) ^ 2) - 2 / Real.pi =
    2 / Real.pi * (2 * (g₀ x * u) + 2 * (g₁ x * v) + u ^ 2 + v ^ 2) + (x * a ^ 2 * (g₀ x ^ 2 + g₁ x ^ 2) - 2 / Real.pi) +
      (x * a ^ 2 - 2 / Real.pi) * (2 * (g₀ x * u) + 2 * (g₁ x * v) + u ^ 2 + v ^ 2) by ring, hgx, hA2,
    show x * (2 / Real.pi * x⁻¹) = 2 / Real.pi by field_simp, mul_one, sub_self, zero_mul, add_zero, add_zero, abs_mul,
    abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨p1, p2⟩ := abs_le.1 m0
  obtain ⟨p3, p4⟩ := abs_le.1 m1
  rw [abs_le]
  constructor <;> linarith only [p1, p2, p3, p4, u2, v2, sq_nonneg u, sq_nonneg v]

private theorem one_term {ν : ℕ} (hν : ν ≤ 1) {x : ℝ} (hx : 0 < x) :
    |jR ν x - √(2 / (Real.pi * x)) * Real.cos (x - (2 * ν + 1) * Real.pi / 4)| ≤ √(2 / (Real.pi * x)) * (1 / x) ∧
      |yR ν x - √(2 / (Real.pi * x)) * Real.sin (x - (2 * ν + 1) * Real.pi / 4)| ≤ √(2 / (Real.pi * x)) * (1 / x) := by
  have h := hF_ser hν 0 hx
  have hr : rQ ν 0 = 1 := by interval_cases ν <;> simp [rQ, bQ]
  have he : ((eQ ν (0 + 1) : ℚ) : ℝ) ≤ 1 := by
    have : eQ ν (0 + 1) ≤ 1 := by interval_cases ν <;> norm_num [eQ, bQ]
    exact_mod_cast this
  have hd : (eQ ν (0 + 1) : ℝ) * (1 / x) ^ (0 + 1) ≤ 1 / x := by
    rw [zero_add, pow_one] at *; exact mul_le_of_le_one_left (by positivity) he
  have h := h.trans (mul_le_mul_of_nonneg_left hd kap_pos.le)
  obtain ⟨a, b⟩ := amp_phase hν hx (φ := 0) (β := 1) (u := 1) (v := 0) (e₁ := 0) (e₂ := 0) (δ := 1 / x)
    (by simpa [hr] using h) (by simp) (by simp)
  simp only [add_zero, one_mul, zero_mul, zero_add] at a b
  exact ⟨a, b⟩

theorem amp_j : Amp (2 / Real.pi) (jR 0) (jR 1) :=
  sum_amp (fun x hx => (one_term (by norm_num) hx).1) (fun x hx => (one_term le_rfl hx).1) fun x => by
    rw [show x - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 = x - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 4 - Real.pi / 2 by push_cast; ring,
      Real.cos_sub_pi_div_two, Real.cos_sq_add_sin_sq]

theorem amp_y : Amp (2 / Real.pi) (yR 0) (yR 1) :=
  sum_amp (fun x hx => (one_term (by norm_num) hx).2) (fun x hx => (one_term le_rfl hx).2) fun x => by
    rw [show x - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 = x - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 4 - Real.pi / 2 by push_cast; ring,
      Real.sin_sub_pi_div_two, neg_sq, Real.sin_sq_add_cos_sq]

/-! ## The Wronskian of `J` and `Y` -/

private theorem wr_const {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (jR 1 x * yR 0 x - jR 0 x * yR 1 x) = y * (jR 1 y * yR 0 y - jR 0 y * yR 1 y) := by
  have d : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x => x * (jR 1 x * yR 0 x - jR 0 x * yR 1 x)) 0 (Set.Ioi 0) z := fun z hz => by
    have hz : 0 < z := hz
    have a := (hasDerivAt_id z).mul (((sol_j.d1 z hz).mul (sol_y.d0 z hz)).sub ((sol_j.d0 z hz).mul (sol_y.d1 z hz)))
    refine (a.congr_deriv ?_).hasDerivWithinAt
    simp only [id, Pi.mul_apply, Pi.sub_apply]; field_simp; ring
  have h := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (fun _ _ => by simp) hy hx
  rw [zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

private theorem prod_err {a A B u v U V i : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (a0 : 0 < a) (hU : |U - a * A| ≤ a * i) (hV : |V - a * B| ≤ a * i)
    (hu : U = a * (A + u)) (hv : V = a * (B + v)) : |U * V - a ^ 2 * (A * B)| ≤ a ^ 2 * (2 * i + i ^ 2) := by
  rw [hu, show a * (A + u) - a * A = a * u by ring, abs_mul, abs_of_pos a0] at hU
  rw [hv, show a * (B + v) - a * B = a * v by ring, abs_mul, abs_of_pos a0] at hV
  have hU := le_of_mul_le_mul_left hU a0
  have hV := le_of_mul_le_mul_left hV a0
  have i0 := (abs_nonneg u).trans hU
  rw [hu, hv, show a * (A + u) * (a * (B + v)) - a ^ 2 * (A * B) = a ^ 2 * (A * v + B * u + u * v) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < a ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have m0 := mul_le_mul hA hV (abs_nonneg _) zero_le_one
  have m1 := mul_le_mul hB hU (abs_nonneg _) zero_le_one
  have m2 := mul_le_mul hU hV (abs_nonneg _) i0
  rw [← abs_mul] at m0 m1 m2
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [m0, m1, m2]

theorem wr_jy : Wr (2 / Real.pi) (jR 0) (jR 1) (yR 0) (yR 1) := by
  intro x hx
  have hp := Real.pi_pos
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have b : Tendsto (fun y : ℝ => 2 / Real.pi * (2 * (2 * y⁻¹ + y⁻¹ ^ 2))) atTop (𝓝 0) := by
    simpa using (((i.const_mul 2).add (i.pow 2)).const_mul 2).const_mul (2 / Real.pi)
  have key : ∀ᶠ y : ℝ in atTop, |x * (jR 1 x * yR 0 x - jR 0 x * yR 1 x) - 2 / Real.pi| ≤ 2 / Real.pi * (2 * (2 * y⁻¹ + y⁻¹ ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [wr_const hx hy]
    obtain ⟨j0, y0⟩ := one_term (ν := 0) (by norm_num) hy
    obtain ⟨j1, y1⟩ := one_term (ν := 1) le_rfl hy
    rw [show y - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 = y - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 4 - Real.pi / 2 by push_cast; ring] at j1 y1
    rw [Real.cos_sub_pi_div_two] at j1
    rw [Real.sin_sub_pi_div_two] at y1
    generalize y - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 4 = χ at *
    have a0 : 0 < √(2 / (Real.pi * y)) := Real.sqrt_pos.2 (by positivity)
    have a2 : √(2 / (Real.pi * y)) ^ 2 = 2 / Real.pi * y⁻¹ := by rw [Real.sq_sqrt (by positivity)]; field_simp
    rw [one_div] at j0 j1 y0 y1
    generalize √(2 / (Real.pi * y)) = a at *
    have s1 := Real.abs_sin_le_one χ
    have c1 := Real.abs_cos_le_one χ
    have eq : ∀ U A : ℝ, U = a * (A + (U / a - A)) := fun U A => by field_simp; ring
    have m1 := prod_err s1 s1 a0 j1 y0 (eq _ _) (eq _ _)
    have m2 := prod_err c1 (by rw [abs_neg]; exact c1) a0 j0 y1 (eq _ _) (eq _ _)
    have e : y * (jR 1 y * yR 0 y - jR 0 y * yR 1 y) - 2 / Real.pi =
        y * ((jR 1 y * yR 0 y - a ^ 2 * (Real.sin χ * Real.sin χ)) - (jR 0 y * yR 1 y - a ^ 2 * (Real.cos χ * -Real.cos χ))) := by
      have : y * (a ^ 2 * (Real.sin χ ^ 2 + Real.cos χ ^ 2)) = 2 / Real.pi := by rw [Real.sin_sq_add_cos_sq, a2]; field_simp
      linear_combination this
    rw [e, abs_mul, abs_of_pos hy]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add m1 m2)) hy.le).trans (le_of_eq ?_)
    rw [a2]; field_simp; ring
  have h0 := ge_of_tendsto b key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Mathri.Special.BesselN
