/-
`J(a) = √(2πa)/2·erfcx(√(κa))` as a polynomial in `1/a`, for all `a` of an interval at once, by its differential equation

    J' = (κ + 1/(2a))·J - √(κ/2)

from the right end of the interval, or from `∞` (`jcell`). With it `erfc(√(aφ(λ)))/2 = e(a, λ)·J(a)`, `κ = φ(λ)`, at `λ = 2` and
`λ = 1/2`, where Temme's form is compared with the fraction and the series: its error is anchored there relatively.
-/
module

public import Mathri.Special.GammaInc.Cheb
public import Mathri.Special.GammaInc.Cmp
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Real.Erfcx
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology Cheb

noncomputable def jj (κ a : ℝ) : ℝ := √(2 * Real.pi * a) / 2 * erfcx √(κ * a)

theorem jj_erfc {a l : ℝ} (ha : 0 < a) (hl : 0 < l) : erfc √(a * phi l) / 2 = ee a l * jj (phi l) a := by
  have R0 : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  rw [Mathri.Real.erfc_eq_exp_mul_erfcx, Real.sq_sqrt (mul_nonneg ha.le (phi_nonneg hl)), ee, jj, mul_comm (phi l) a]
  field_simp

theorem hasDerivAt_jj {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    HasDerivAt (jj κ) ((κ + 1 / (2 * a)) * jj κ a - √(κ / 2)) a := by
  have pi0 := Real.pi_pos
  have d1 := (((hasDerivAt_id a).const_mul (2 * Real.pi)).sqrt (by simp only [id]; positivity)).div_const 2
  have d2 := (hasDerivAt_erfcx √(κ * a)).comp a (((hasDerivAt_id a).const_mul κ).sqrt (by simp only [id]; positivity))
  have h := d1.mul d2
  refine h.congr_deriv ?_
  simp only [Function.comp, id, mul_one]
  unfold jj
  have r1 : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by positivity)
  have r2 : 0 < √(κ * a) := Real.sqrt_pos.2 (by positivity)
  have r3 : 0 < √Real.pi := Real.sqrt_pos.2 pi0
  have s1 : √(2 * Real.pi * a) ^ 2 = 2 * Real.pi * a := Real.sq_sqrt (by positivity)
  have s2 : √(κ * a) ^ 2 = κ * a := Real.sq_sqrt (by positivity)
  have k : √(2 * Real.pi * a) * κ = 2 * √(κ / 2) * (√Real.pi * √(κ * a)) := by
    rw [← Real.sqrt_mul pi0.le, show 2 * √(κ / 2) * √(Real.pi * (κ * a)) = 2 * (√(κ / 2) * √(Real.pi * (κ * a))) by ring,
      ← Real.sqrt_mul (by positivity), show κ / 2 * (Real.pi * (κ * a)) = (κ / 2) ^ 2 * (2 * Real.pi * a) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (κ / 2) ^ 2) (2 * Real.pi * a), Real.sqrt_sq (by positivity)]
    ring
  have k2 : √(κ / 2) = √(2 * Real.pi * a) * κ / (2 * (√Real.pi * √(κ * a))) := by rw [k]; field_simp
  rw [k2]
  generalize erfcx √(κ * a) = X
  generalize √(2 * Real.pi * a) = R at *
  generalize √(κ * a) = Y at *
  generalize √Real.pi = W at *
  have e1 : 2 * Real.pi / (2 * R) = R / (2 * a) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination -2 * s1
  have e2 : κ / (2 * Y) * (2 * Y) = κ := by field_simp
  rw [e1]
  have : R / 2 * ((2 * Y * X - 2 / W) * (κ / (2 * Y))) = R / 2 * (X * (κ / (2 * Y) * (2 * Y))) - R / 2 * (2 / W * (κ / (2 * Y))) := by ring
  rw [this, e2]
  field_simp
  ring

/-- A solution with the inhomogeneous part at most `ρ`, from its value further right. -/
theorem ode_back {κ ρ a b M : ℝ} {δ r : ℝ → ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt δ ((κ + 1 / (2 * s)) * δ s + r s) s) (hr : ∀ s ∈ Icc a b, |r s| ≤ ρ) (hM : |δ b| ≤ M) :
    |δ a| ≤ ρ / κ + Real.exp (-(κ * (b - a))) * M := by
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hr a ⟨le_rfl, hab⟩)
  set W := fun s : ℝ => Real.exp (-(κ * s)) / √s with hW
  have W0 : ∀ s, 0 < s → 0 < W s := fun s hs => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 hs)
  have dW : ∀ s, 0 < s → HasDerivAt W (-(κ + 1 / (2 * s)) * W s) s := fun s hs => by
    have q := Real.sqrt_pos.2 hs
    have q2 := Real.sq_sqrt hs.le
    have h := (((hasDerivAt_id s).const_mul κ).neg.exp).div ((hasDerivAt_id s).sqrt hs.ne') q.ne'
    refine h.congr_deriv ?_
    simp only [hW, id, Pi.neg_apply, mul_one]
    generalize Real.exp (-(κ * s)) = E
    generalize √s = Q at *
    rw [← q2]
    field_simp
    ring
  have key : ∀ g : ℝ, |g| = 1 → W b * (ρ / κ + g * δ b) ≤ W a * (ρ / κ + g * δ a) := fun g hg => by
    have d : ∀ s ∈ Icc a b, HasDerivAt (fun s => W s * (ρ / κ + g * δ s)) (-(W s * (ρ + ρ / κ * (1 / (2 * s)) - g * r s))) s := fun s hs => by
      have s0 := ha.trans_le hs.1
      refine ((dW s s0).mul (((hd s hs).const_mul g).const_add (ρ / κ))).congr_deriv ?_
      field_simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hs' := interior_subset hs
    have s0 := ha.trans_le hs'.1
    rw [(d s hs').deriv]
    have h1 := le_abs_self (g * r s)
    rw [abs_mul, hg, one_mul] at h1
    have h2 : 0 ≤ ρ / κ * (1 / (2 * s)) := by positivity
    have := mul_nonneg (W0 s s0).le (by linarith only [h1, h2, hr s hs'] : 0 ≤ ρ + ρ / κ * (1 / (2 * s)) - g * r s)
    linarith only [this]
  have rat : W b ≤ Real.exp (-(κ * (b - a))) * W a := by
    simp only [hW]
    rw [← mul_div_assoc, ← Real.exp_add, show -(κ * (b - a)) + -(κ * a) = -(κ * b) by ring]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hab)
  have wa := W0 a ha
  have wb := W0 b (ha.trans_le hab)
  have one : ∀ g : ℝ, |g| = 1 → -(Real.exp (-(κ * (b - a))) * M) ≤ ρ / κ + g * δ a := fun g hg => by
    have k := key g hg
    have m0 := (abs_nonneg _).trans hM
    have h1 := neg_abs_le (g * δ b)
    rw [abs_mul, hg, one_mul] at h1
    have h3 : 0 ≤ ρ / κ := by positivity
    have h2 : W b * (-M) ≤ W b * (ρ / κ + g * δ b) := mul_le_mul_of_nonneg_left (by linarith only [h1, hM, h3]) wb.le
    have h4 := mul_le_mul_of_nonneg_right rat m0
    refine le_of_mul_le_mul_left ?_ wa
    linarith only [h2, h4, k]
  have h1 := one 1 abs_one
  have h2 := one (-1) (by rw [abs_neg, abs_one])
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- `B·2^(n+i+1+q)` times the residual of the differential equation for `j = p/2^q`, `κ = K/2^n`, `√(κ/2) = s/2^n`. -/
def jres (A B K s : Int) (i n q : ℕ) (p : Row) : Row :=
  radd (rsc (-2 ^ (n + 1)) (rprod (rprod [A, B] [A, B]) (rder p)))
    (radd (rsc (-(B * 2 ^ n)) (rprod [A, B] p)) (radd (rsc (-(B * 2 ^ (i + 1) * K)) p) [B * 2 ^ (i + 1 + q) * s]))

/-- **A cell of `J`**, `[a, b]` within it; `J` is within `M` of the polynomial at `b`. -/
theorem jcell {κ a b M d : ℝ} {A B K s : Int} {i n q R D : ℕ} {p : Row} (hB : 0 < B) (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b)
    (ht : ∀ y ∈ Icc a b, |(2 ^ i / y - A) / B| ≤ 2) (hK : |κ - K / 2 ^ n| ≤ d) (hs : |√(κ / 2) - s / 2 ^ n| ≤ d)
    (H : rmag (rE (jres A B K s i n q p)) ≤ R) (HD : rmag (rE p) ≤ D) (hM : |jj κ b - rv p ((2 ^ i / b - A) / B) / 2 ^ q| ≤ M) :
    |jj κ a - rv p ((2 ^ i / a - A) / B) / 2 ^ q| ≤
      (R / (B * 2 ^ (n + i + 1 + q)) + d * (1 + D / 2 ^ q)) / κ + Real.exp (-(κ * (b - a))) * M := by
  have q0 : (0 : ℝ) < 2 ^ q := by positivity
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine ode_back (δ := fun y => jj κ y - rv p ((2 ^ i / y - A) / B) / 2 ^ q) (r := fun y => -√(κ / 2) +
    ((κ + 1 / (2 * y)) * (rv p ((2 ^ i / y - A) / B) / 2 ^ q) + 2 ^ i / (B * y ^ 2) * (rv (rder p) ((2 ^ i / y - A) / B) / 2 ^ q))) hκ ha hab
    (fun y hy => ?_) (fun y hy => ?_) hM
  · have y0 := ha.trans_le hy.1
    have dt : HasDerivAt (fun y : ℝ => (2 ^ i / y - A) / B) (-2 ^ i / (B * y ^ 2)) y := by
      refine ((((hasDerivAt_id y).inv y0.ne').const_mul (2 ^ i : ℝ)).sub_const (A : ℝ)).div_const (B : ℝ) |>.congr_deriv ?_
      simp only [id]; field_simp
    refine ((hasDerivAt_jj hκ y0).sub (((hasDerivAt_rv p _).comp y dt).div_const (2 ^ q))).congr_deriv ?_
    ring
  · have y0 := ha.trans_le hy.1
    have t2 := ht y hy
    have h := (abs_rv_le t2 (jres A B K s i n q p)).trans (by exact_mod_cast H : _ ≤ (R : ℝ))
    have h' := (abs_rv_le t2 p).trans (by exact_mod_cast HD : _ ≤ (D : ℝ))
    have e : rv (jres A B K s i n q p) ((2 ^ i / y - A) / B) = -(B * 2 ^ (n + i + 1 + q)) * (-(s / 2 ^ n) +
        ((K / 2 ^ n + 1 / (2 * y)) * (rv p ((2 ^ i / y - A) / B) / 2 ^ q) + 2 ^ i / (B * y ^ 2) * (rv (rder p) ((2 ^ i / y - A) / B) / 2 ^ q))) := by
      simp only [jres, rv_radd, rv_rsc, rv_rprod, rv]
      push_cast
      rw [mul_zero, add_zero, show (A : ℝ) + (2 ^ i / y - A) / B * B = 2 ^ i / y by field_simp; ring]
      generalize rv p ((2 ^ i / y - A) / B) = P
      generalize rv (rder p) ((2 ^ i / y - A) / B) = P'
      simp only [pow_add, pow_one]
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < B * 2 ^ (n + i + 1 + q)), mul_comm, ← le_div_iff₀ (by positivity)] at h
    set P := rv p ((2 ^ i / y - A) / B)
    set Z := -((s : ℝ) / 2 ^ n) + ((K / 2 ^ n + 1 / (2 * y)) * (P / 2 ^ q) + 2 ^ i / (B * y ^ 2) * (rv (rder p) ((2 ^ i / y - A) / B) / 2 ^ q))
    have e2 : -√(κ / 2) + ((κ + 1 / (2 * y)) * (P / 2 ^ q) + 2 ^ i / (B * y ^ 2) * (rv (rder p) ((2 ^ i / y - A) / B) / 2 ^ q)) =
        Z - (√(κ / 2) - s / 2 ^ n) + (κ - K / 2 ^ n) * (P / 2 ^ q) := by simp only [Z]; ring
    rw [e2]
    have k1 := abs_add_le (Z - (√(κ / 2) - s / 2 ^ n)) ((κ - K / 2 ^ n) * (P / 2 ^ q))
    have k2 := abs_sub Z (√(κ / 2) - s / 2 ^ n)
    have k3 : |(κ - K / 2 ^ n) * (P / 2 ^ q)| ≤ d * (D / 2 ^ q) := by
      rw [abs_mul, abs_div, abs_of_pos q0]
      exact mul_le_mul hK (div_le_div_of_nonneg_right h' q0.le) (by positivity) ((abs_nonneg _).trans hK)
    linarith only [k1, k2, k3, h, hs]

/-- `J` is bounded, for the cell that reaches `∞`. -/
theorem jj_le {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) : 0 ≤ jj κ a ∧ jj κ a ≤ √(1 / (2 * κ)) := by
  have pi0 := Real.pi_pos
  have y0 : 0 < √(κ * a) := Real.sqrt_pos.2 (by positivity)
  have p0 : 0 < √Real.pi := Real.sqrt_pos.2 pi0
  refine ⟨mul_nonneg (by positivity) (erfcx_pos _).le, ?_⟩
  have h := le_sum_erfcxTerm y0 0
  have h1 : √Real.pi * √(κ * a) * erfcx √(κ * a) ≤ 1 := by simpa [erfcxTerm] using h
  have e : √(2 * Real.pi * a) = √(1 / (2 * κ)) * 2 * (√Real.pi * √(κ * a)) := by
    rw [← Real.sqrt_mul pi0.le, show √(1 / (2 * κ)) * 2 * √(Real.pi * (κ * a)) = 2 * (√(1 / (2 * κ)) * √(Real.pi * (κ * a))) by ring,
      ← Real.sqrt_mul (by positivity), show 2 * Real.pi * a = 2 ^ 2 * (1 / (2 * κ) * (Real.pi * (κ * a))) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  unfold jj
  rw [e]
  have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (1 / (2 * κ)))
  linarith only [this]

end Mathri.Special.GammaInc
