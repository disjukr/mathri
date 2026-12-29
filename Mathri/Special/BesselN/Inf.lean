/-
The solutions of Bessel's equation at infinity, with their phase: `√x·F_n - a·cos (x + φ - n·π/2) → 0` for every order from the
orders 0 and 1 (`asy_n`), and the same for the form `yO` of `Mathri.Special.BesselN.Osc` (`yO_asy`), so the Wronskian of the two
tends to `a·sin` of the difference of the phases (`wr_lim`).
-/
module

public import Mathri.Special.BesselN.Osc
import Mathri.Special.BesselJ.Asym
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Special.BesselJ Filter Topology

/-- `√x·f x - a·cos (x + φ) → 0`. -/
def Asy (a φ : ℝ) (f : ℝ → ℝ) : Prop := Tendsto (fun x => √x * f x - a * Real.cos (x + φ)) atTop (𝓝 0)

private theorem nb {A b : ℝ → ℝ} (hA : Tendsto A atTop (𝓝 0)) (hb : ∀ x, |b x| ≤ 1) : Tendsto (fun x => A x * b x) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_) (by simpa using hA.abs)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

/-- A null factor times one that is `a·cos + o(1)`. -/
private theorem na {A f : ℝ → ℝ} {a φ : ℝ} (hA : Tendsto A atTop (𝓝 0)) (hf : Asy a φ f) :
    Tendsto (fun x => A x * (√x * f x)) atTop (𝓝 0) := by
  have h := (hA.mul hf).add ((nb hA (b := fun x => Real.cos (x + φ)) fun x => Real.abs_cos_le_one _).const_mul a)
  simp only [mul_zero, add_zero] at h
  exact h.congr fun x => by ring

theorem asy_n {a φ : ℝ} {f₀ f₁ : ℝ → ℝ} (h0 : Asy a φ f₀) (h1 : Asy a (φ - Real.pi / 2) f₁) : ∀ n : ℕ,
    Asy a (φ - n * (Real.pi / 2)) (sN f₀ f₁ n) ∧ Asy a (φ - (n + 1) * (Real.pi / 2)) (sN f₀ f₁ (n + 1))
  | 0 => ⟨by simpa [sN] using h0, by simpa [sN] using h1⟩
  | n + 1 => by
    obtain ⟨a0, a1⟩ := asy_n h0 h1 n
    refine ⟨by push_cast; exact a1, ?_⟩
    have hc : Tendsto (fun x : ℝ => 2 * ((n : ℝ) + 1) * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 * ((n : ℝ) + 1))
    have s := (na hc a1).sub a0
    rw [sub_zero] at s
    refine s.congr fun x => ?_
    rw [sN_rec, show x + (φ - (((n + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2)) = x + (φ - n * (Real.pi / 2)) - Real.pi by push_cast; ring,
      Real.cos_sub_pi]
    ring

/-- `x·F_n'/√x + a·sin → 0`. -/
theorem asy_d {a φ : ℝ} {f₀ f₁ : ℝ → ℝ} (h0 : Asy a φ f₀) (h1 : Asy a (φ - Real.pi / 2) f₁) (n : ℕ) :
    Tendsto (fun x => dN f₀ f₁ n x / √x + a * Real.sin (x + (φ - n * (Real.pi / 2)))) atTop (𝓝 0) := by
  obtain ⟨a0, a1⟩ := asy_n h0 h1 n
  have hc : Tendsto (fun x : ℝ => (n : ℝ) * x⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (n : ℝ)
  have s := (na hc a0).sub a1
  rw [sub_zero] at s
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have q := (Real.sqrt_pos.2 hx).ne'
  have q2 := Real.sq_sqrt hx.le
  rw [dN, show x + (φ - ((n : ℝ) + 1) * (Real.pi / 2)) = x + (φ - n * (Real.pi / 2)) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  generalize √x = r at *
  subst q2
  field_simp; ring

/-! ## The form `yO` -/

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

private theorem th_lim (n : ℕ) (δ : ℝ) : Tendsto (fun x => thN n δ x - (x + (δ - n * (Real.pi / 2)))) atTop (𝓝 0) := by
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have a : Tendsto (fun x : ℝ => (n : ℝ) * (Real.arccos (n * x⁻¹) - Real.pi / 2)) atTop (𝓝 0) := by
    have c : ContinuousAt (fun y : ℝ => (n : ℝ) * (Real.arccos (n * y) - Real.pi / 2)) 0 := by
      have := Real.continuous_arccos; fun_prop
    have := c.tendsto.comp i
    rw [mul_zero, Real.arccos_zero, sub_self, mul_zero] at this
    exact this
  have b : Tendsto (fun x : ℝ => (n : ℝ) ^ 2 * (x + √(x ^ 2 - (n : ℝ) ^ 2))⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x + √(x ^ 2 - (n : ℝ) ^ 2)) atTop atTop :=
      tendsto_atTop_mono (fun x => le_add_of_nonneg_right (Real.sqrt_nonneg _)) tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp this).const_mul ((n : ℝ) ^ 2)
  have s := (b.neg).sub a
  rw [neg_zero, sub_zero] at s
  refine s.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (n : ℝ)] with x hx hn
  have h0 : 0 < x ^ 2 - (n : ℝ) ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hn n.cast_nonneg two_ne_zero)
  have r0 := Real.sqrt_nonneg (x ^ 2 - (n : ℝ) ^ 2)
  have r2 := Real.sq_sqrt h0.le
  rw [thN, div_eq_mul_inv]
  generalize √(x ^ 2 - (n : ℝ) ^ 2) = r at *
  have : (n : ℝ) ^ 2 * (x + r)⁻¹ = x - r := by
    have : x + r ≠ 0 := by positivity
    field_simp; linear_combination r2
  rw [this]; ring_nf

private theorem cs_lim (n : ℕ) (δ : ℝ) :
    Tendsto (fun x => Real.cos (thN n δ x) - Real.cos (x + (δ - n * (Real.pi / 2)))) atTop (𝓝 0) ∧
      Tendsto (fun x => Real.sin (thN n δ x) - Real.sin (x + (δ - n * (Real.pi / 2)))) atTop (𝓝 0) := by
  have h : Tendsto (fun x => |thN n δ x - (x + (δ - n * (Real.pi / 2)))|) atTop (𝓝 0) := by simpa using (th_lim n δ).abs
  exact ⟨squeeze_zero_norm (fun x => Real.abs_cos_sub_cos_le _ _) h, squeeze_zero_norm (fun x => Real.abs_sin_sub_sin_le _ _) h⟩

theorem yO_asy (n : ℕ) (δ : ℝ) {p q : Pol} (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) :
    Tendsto (fun x => √x * yO n δ p q x - Real.cos (x + (δ - n * (Real.pi / 2)))) atTop (𝓝 0) ∧
      Tendsto (fun x => dO n δ p q x / √x + Real.sin (x + (δ - n * (Real.pi / 2)))) atTop (𝓝 0) := by
  have hu := uN_lim ((n : ℝ) ^ 2)
  have hg := gN_lim ((n : ℝ) ^ 2)
  have xu := xu_lim ((n : ℝ) ^ 2)
  have P0 := pe_lim 0 hu hg p
  have P1 := pe_lim 1 hu hg p
  have Q0 := pe_lim 0 hu hg q
  have Q1 := pe_lim 1 hu hg q
  rw [hp] at P0
  rw [hq] at Q0
  obtain ⟨c, s⟩ := cs_lim n δ
  have sx : Tendsto (fun x => √(x * uN ((n : ℝ) ^ 2) x)) atTop (𝓝 1) := by simpa using xu.sqrt
  have si : Tendsto (fun x => (√(x * uN ((n : ℝ) ^ 2) x))⁻¹) atTop (𝓝 1) := by simpa using sx.inv₀ one_ne_zero
  have cb : ∀ x, |Real.cos (thN n δ x)| ≤ 1 := fun x => Real.abs_cos_le_one _
  have sb : ∀ x, |Real.sin (thN n δ x)| ≤ 1 := fun x => Real.abs_sin_le_one _
  have pos : ∀ᶠ x : ℝ in atTop, 0 < x ∧ (n : ℝ) ^ 2 < x ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (n : ℝ)] with x hx hn
    exact ⟨hx, pow_lt_pow_left₀ hn n.cast_nonneg two_ne_zero⟩
  constructor
  · have k1 : Tendsto (fun x => √(x * uN ((n : ℝ) ^ 2) x) * pe 0 p (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x) - 1) atTop (𝓝 0) := by
      simpa using (sx.mul P0).sub_const 1
    have k2 : Tendsto (fun x => √(x * uN ((n : ℝ) ^ 2) x) * pe 0 q (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x)) atTop (𝓝 0) := by
      simpa using sx.mul Q0
    have t := ((nb k1 cb).sub (nb k2 sb)).add c
    rw [sub_zero, add_zero] at t
    refine t.congr' ?_
    filter_upwards [pos] with x hx
    rw [yO, Real.sqrt_mul hx.1.le]; ring
  · have ui : Tendsto (fun x => uN ((n : ℝ) ^ 2) x * (x * uN ((n : ℝ) ^ 2) x) ^ 2 * (√(x * uN ((n : ℝ) ^ 2) x))⁻¹) atTop (𝓝 0) := by
      simpa using (hu.mul (xu.pow 2)).mul si
    have k1 : Tendsto (fun x => (√(x * uN ((n : ℝ) ^ 2) x))⁻¹ * pe 0 p (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x) - 1 -
        uN ((n : ℝ) ^ 2) x * (x * uN ((n : ℝ) ^ 2) x) ^ 2 * (√(x * uN ((n : ℝ) ^ 2) x))⁻¹ *
          (pe 0 q (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x) / 2 + pe 1 q (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x))) atTop (𝓝 0) := by
      simpa using ((si.mul P0).sub_const 1).sub (ui.mul ((Q0.div_const 2).add Q1))
    have k2 : Tendsto (fun x => (√(x * uN ((n : ℝ) ^ 2) x))⁻¹ * pe 0 q (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x) +
        uN ((n : ℝ) ^ 2) x * (x * uN ((n : ℝ) ^ 2) x) ^ 2 * (√(x * uN ((n : ℝ) ^ 2) x))⁻¹ *
          (pe 0 p (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x) / 2 + pe 1 p (uN ((n : ℝ) ^ 2) x) (gN ((n : ℝ) ^ 2) x))) atTop (𝓝 0) := by
      simpa using (si.mul Q0).add (ui.mul ((P0.div_const 2).add P1))
    have t := (((nb k1 sb).add (nb k2 cb)).add s).neg
    simp only [add_zero, neg_zero] at t
    refine t.congr' ?_
    filter_upwards [pos] with x hx
    have u0 := uN_pos hx.2
    have e := x_sq hx.2
    rw [dO, dF, Real.sqrt_mul hx.1.le]
    have x0 := Real.sqrt_pos.2 hx.1
    have v0 := Real.sqrt_pos.2 u0
    have x2 := Real.sq_sqrt hx.1.le
    have v2 := Real.sq_sqrt u0.le
    rw [show uN ((n : ℝ) ^ 2) x + gN ((n : ℝ) ^ 2) x = x ^ 2 * uN ((n : ℝ) ^ 2) x ^ 3 from e.symm]
    generalize gN ((n : ℝ) ^ 2) x = g at *
    generalize uN ((n : ℝ) ^ 2) x = u at *
    generalize √x = X at *
    generalize √u = U at *
    generalize pe 0 p u g = p0 at *
    generalize pe 1 p u g = p1 at *
    generalize pe 0 q u g = q0 at *
    generalize pe 1 q u g = q1 at *
    generalize Real.cos (thN n δ x) = cc at *
    generalize Real.sin (thN n δ x) = ss at *
    clear sb cb k1 k2 ui si sx c s P0 P1 Q0 Q1 xu hu hg t e pos hp hq
    subst x2 v2
    field_simp
    ring

/-- The Wronskian of `F_n` and `yO`: its limit. -/
theorem wr_lim {a φ δ : ℝ} {f₀ f₁ : ℝ → ℝ} (h0 : Asy a φ f₀) (h1 : Asy a (φ - Real.pi / 2) f₁) (n : ℕ) {p q : Pol}
    (hp : pe 0 p 0 0 = 1) (hq : pe 0 q 0 0 = 0) :
    Tendsto (fun x => sN f₀ f₁ n x * dO n δ p q x - dN f₀ f₁ n x * yO n δ p q x) atTop (𝓝 (a * Real.sin (φ - δ))) := by
  obtain ⟨y0, y1⟩ := yO_asy n δ hp hq
  have a0 := (asy_n h0 h1 n).1
  have a1 := asy_d h0 h1 n
  have cb : ∀ ψ x : ℝ, |Real.cos (x + ψ)| ≤ 1 := fun ψ x => Real.abs_cos_le_one _
  have sb : ∀ ψ x : ℝ, |Real.sin (x + ψ)| ≤ 1 := fun ψ x => Real.abs_sin_le_one _
  have t := ((((nb y1 (cb (φ - n * (Real.pi / 2)))).const_mul a).sub (nb a0 (sb (δ - n * (Real.pi / 2))))).add (a0.mul y1)).add
    ((((nb y0 (sb (φ - n * (Real.pi / 2)))).const_mul a).sub (nb a1 (cb (δ - n * (Real.pi / 2))))).sub (a1.mul y0))
  simp only [mul_zero, sub_zero, add_zero] at t
  have t := t.add_const (a * Real.sin (φ - δ))
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have x0 := (Real.sqrt_pos.2 hx).ne'
  have e : Real.sin (φ - δ) = Real.sin (x + (φ - n * (Real.pi / 2))) * Real.cos (x + (δ - n * (Real.pi / 2))) -
      Real.cos (x + (φ - n * (Real.pi / 2))) * Real.sin (x + (δ - n * (Real.pi / 2))) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [e]
  generalize √x = X at *
  field_simp
  ring

/-! ## `J` and `Y` -/

private theorem of_err {a φ : ℝ} {f : ℝ → ℝ}
    (h : ∀ x, 0 < x → |f x - √(2 / (Real.pi * x)) * Real.cos (x + φ)| ≤ √(2 / (Real.pi * x)) * (1 / x)) (ha : a = √(2 / Real.pi)) :
    Asy a φ f := by
  have b : Tendsto (fun x : ℝ => a * x⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul a
  refine squeeze_zero_norm' ?_ b
  filter_upwards [eventually_gt_atTop 0] with x hx
  have x0 := Real.sqrt_pos.2 hx
  have h := mul_le_mul_of_nonneg_left (h x hx) x0.le
  rw [← div_div, Real.sqrt_div (by positivity), ← ha, one_div] at h
  rw [Real.norm_eq_abs, show √x * f x - a * Real.cos (x + φ) = √x * (f x - a / √x * Real.cos (x + φ)) by field_simp, abs_mul,
    abs_of_pos x0]
  refine h.trans (le_of_eq ?_)
  field_simp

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

theorem asy_j0 : Asy √(2 / Real.pi) (-(Real.pi / 4)) (jR 0) := of_err (fun x hx => by
  have := (one_term (ν := 0) (by norm_num) hx).1
  rwa [show x - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 4 = x + -(Real.pi / 4) by push_cast; ring] at this) rfl

theorem asy_j1 : Asy √(2 / Real.pi) (-(Real.pi / 4) - Real.pi / 2) (jR 1) := of_err (fun x hx => by
  have := (one_term (ν := 1) le_rfl hx).1
  rwa [show x - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 = x + (-(Real.pi / 4) - Real.pi / 2) by push_cast; ring] at this) rfl

theorem asy_y0 : Asy √(2 / Real.pi) (-(Real.pi / 4) - Real.pi / 2) (yR 0) := of_err (fun x hx => by
  have := (one_term (ν := 0) (by norm_num) hx).2
  rwa [← Real.cos_sub_pi_div_two, show x - (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / 4 - Real.pi / 2 = x + (-(Real.pi / 4) - Real.pi / 2) by
    push_cast; ring] at this) rfl

theorem asy_y1 : Asy √(2 / Real.pi) (-(Real.pi / 4) - Real.pi / 2 - Real.pi / 2) (yR 1) := of_err (fun x hx => by
  have := (one_term (ν := 1) le_rfl hx).2
  rwa [← Real.cos_sub_pi_div_two, show x - (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi / 4 - Real.pi / 2 =
    x + (-(Real.pi / 4) - Real.pi / 2 - Real.pi / 2) by push_cast; ring] at this) rfl

end Mathri.Special.BesselN
