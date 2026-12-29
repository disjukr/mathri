/-
The Bessel functions `J_n` and `Y_n` of integer order `n ≥ 0`, by their series:

    J_n(x) = Σ (-1)^k·(x/2)^(2k+n)/(k!·(k+n)!)
    Y_n(x) = (2/π)·(log(x/2) + γ)·J_n(x) - (1/π)·Σ_{k<n} (n-k-1)!/k!·(x/2)^(2k-n)
             - (1/π)·Σ (-1)^k·(H_k + H_{k+n})·(x/2)^(2k+n)/(k!·(k+n)!)          x > 0

* `jR_eq`, `yR_zero`, `yR_one`: `J_0`, `J_1`, `Y_0`, `Y_1` by the entire series of `Mathri.Special.BesselI.Order` and
  `Mathri.Special.BesselK.Ser` at `-x²/4`;
* `Sol`, `sol_j`, `sol_y`: `f₀' = -f₁`, `(x·f₁)' = x·f₀` for both pairs.
-/
module

public import Mathri.Special.BesselJ.Euler
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.BesselJ

open Finset Mathri.Special.BesselI Mathri.Special.BesselK

/-- `J_n x`. -/
noncomputable def jR (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * (x / 2) ^ (2 * k + n) / ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

/-- `Y_n x`, for `x > 0`. -/
noncomputable def yR (n : ℕ) (x : ℝ) : ℝ :=
  2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * jR n x -
    1 / Real.pi * ∑ k ∈ range n, ((n - k - 1).factorial : ℝ) / k.factorial * ((x / 2) ^ (2 * k) / (x / 2) ^ n) -
    1 / Real.pi * ∑' k : ℕ, (-1) ^ k * ((harmonic k : ℝ) + (harmonic (k + n) : ℝ)) * (x / 2) ^ (2 * k + n) /
      ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

theorem hsum_eq (k : ℕ) : hsum k = (harmonic k : ℝ) := by
  induction k with
  | zero => simp [hsum]
  | succ k ih => rw [hsum, ih, harmonic_succ]; push_cast; rw [one_div]

theorem pow_neg_sq (x : ℝ) (k : ℕ) : (-(x ^ 2 / 4)) ^ k = (-1) ^ k * (x / 2) ^ (2 * k) := by
  rw [show -(x ^ 2 / 4) = -1 * (x / 2) ^ 2 by ring, mul_pow, ← pow_mul]

theorem jR_eq (n : ℕ) (x : ℝ) : jR n x = (x / 2) ^ n * E (ic n) (-(x ^ 2 / 4)) := by
  rw [jR, E, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ic, pow_neg_sq, pow_add]; ring

theorem jR_zero (x : ℝ) : jR 0 x = E (ic 0) (-(x ^ 2 / 4)) := by rw [jR_eq, pow_zero, one_mul]

theorem jR_one (x : ℝ) : jR 1 x = x / 2 * E (ic 1) (-(x ^ 2 / 4)) := by rw [jR_eq, pow_one]

private theorem log_half {x : ℝ} (hx : 0 < x) :
    Real.log (x / 2) + Real.eulerMascheroniConstant = Real.log x - gK := by
  rw [Real.log_div hx.ne' two_ne_zero, gK_eq]; ring

theorem yR_zero {x : ℝ} (hx : 0 < x) :
    yR 0 x = 2 / Real.pi * ((Real.log x - gK) * jR 0 x - E tc (-(x ^ 2 / 4))) := by
  have e : ∑' k : ℕ, (-1) ^ k * ((harmonic k : ℝ) + (harmonic (k + 0) : ℝ)) * (x / 2) ^ (2 * k + 0) /
      ((k.factorial : ℝ) * ((k + 0).factorial : ℝ)) = 2 * E tc (-(x ^ 2 / 4)) := by
    rw [E, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [tc, pow_neg_sq, hsum_eq, add_zero, add_zero]; ring
  rw [yR, e, log_half hx, range_zero, sum_empty]; ring

theorem yR_one {x : ℝ} (hx : 0 < x) :
    yR 1 x = 2 / Real.pi * ((Real.log x - gK) * jR 1 x - jR 0 x / x - x / 2 * E (der tc) (-(x ^ 2 / 4))) := by
  set s := -(x ^ 2 / 4) with hs
  have s0 : s ≠ 0 := by rw [hs]; have := pow_pos hx 2; exact (by linarith only [this] : -(x ^ 2 / 4) < 0).ne
  have a1 := tc_small.der.summable s
  have a2 := (summable_nat_add_iff 1).2 ((ic_small 0).summable s)
  -- `Σ s^k/(k+1)!² = (J₀ - 1)/s`
  have e0 : ∑' k : ℕ, ic 0 (k + 1) * s ^ (k + 1) = jR 0 x - 1 := by
    rw [jR_zero, ← hs, E, ((ic_small 0).summable s).tsum_eq_zero_add]; simp [ic]
  have e : ∑' k : ℕ, (-1) ^ k * ((harmonic k : ℝ) + (harmonic (k + 1) : ℝ)) * (x / 2) ^ (2 * k + 1) /
      ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) = x * E (der tc) s - x / 2 * (1 / s) * (jR 0 x - 1) := by
    rw [E, ← e0, ← tsum_mul_left, ← tsum_mul_left, ← (a1.mul_left x).tsum_sub (a2.mul_left _)]
    refine tsum_congr fun k => ?_
    have h1 : (harmonic (k + 1) : ℝ) = harmonic k + 1 / (k + 1) := by rw [harmonic_succ]; push_cast; rw [one_div]
    have h2 : (-1 : ℝ) ^ k * (x / 2) ^ (2 * k + 1) = x / 2 * s ^ k := by rw [hs, pow_neg_sq, pow_succ]; ring
    rw [der_tc, hsum_eq, h1, ic, add_zero, Nat.factorial_succ, pow_succ s k]
    rw [show (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic k + 1 / (k + 1))) * (x / 2) ^ (2 * k + 1) =
      ((harmonic k : ℝ) + (harmonic k + 1 / (k + 1))) * (x / 2 * s ^ k) by rw [← h2]; ring]
    push_cast; field_simp; ring
  rw [yR, e, log_half hx, sum_range_one]
  have hp := Real.pi_pos.ne'
  have e3 : x / 2 * (1 / s) * (jR 0 x - 1) = -(2 / x) * (jR 0 x - 1) := by rw [hs]; field_simp; ring
  rw [e3]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_zero, pow_zero, pow_one, div_one, one_mul]
  field_simp; ring

/-! ## The differential equations -/

/-- `f₀' = -f₁` and `(x·f₁)' = x·f₀` for `x > 0`. -/
structure Sol (f₀ f₁ : ℝ → ℝ) : Prop where
  d0 : ∀ x, 0 < x → HasDerivAt f₀ (-f₁ x) x
  d1 : ∀ x, 0 < x → HasDerivAt f₁ (f₀ x - f₁ x / x) x

private theorem dE {a : ℕ → ℝ} (h : Small a) (x : ℝ) :
    HasDerivAt (fun x => E a (-(x ^ 2 / 4))) (E (der a) (-(x ^ 2 / 4)) * -(x / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 4)) (-(x / 2)) x :=
    (((hasDerivAt_pow 2 x).div_const 4).neg).congr_deriv (by norm_num; ring)
  exact (hasDerivAt_E h (-(x ^ 2 / 4))).comp x h1

theorem hasDerivAt_j0 (x : ℝ) : HasDerivAt (jR 0) (-jR 1 x) x := by
  rw [show jR 0 = fun x => E (ic 0) (-(x ^ 2 / 4)) from funext jR_zero]
  refine (dE (ic_small 0) x).congr_deriv ?_
  rw [der_ic, jR_one]; ring

private theorem sq_arg (x : ℝ) : HasDerivAt (fun x : ℝ => -(x ^ 2 / 4)) (-(x / 2)) x :=
  (((hasDerivAt_pow 2 x).div_const 4).neg).congr_deriv (by norm_num; ring)

/-- `(x·J₁)' = x·J₀`. -/
theorem hasDerivAt_xj1 (x : ℝ) : HasDerivAt (fun x => x * jR 1 x) (x * jR 0 x) x := by
  have h := ((hasDerivAt_mul_E1 (-(x ^ 2 / 4))).comp x (sq_arg x)).const_mul (-2)
  have e : (fun x => x * jR 1 x) = fun x => -2 * ((fun s => s * E (ic 1) s) ∘ fun x => -(x ^ 2 / 4)) x := by
    funext x; rw [jR_one]; simp only [Function.comp]; ring
  rw [e]; refine h.congr_deriv ?_
  rw [jR_zero]; ring

private theorem of_x {f₀ f₁ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h : HasDerivAt (fun x => x * f₁ x) (x * f₀ x) x) :
    HasDerivAt f₁ (f₀ x - f₁ x / x) x := by
  refine ((h.div (hasDerivAt_id x) hx.ne').congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [Pi.div_apply, id]; rw [mul_div_cancel_left₀ _ (ne_of_gt hy)]
  · simp only [id]; field_simp

theorem sol_j : Sol (jR 0) (jR 1) := ⟨fun x _ => hasDerivAt_j0 x, fun x hx => of_x hx (hasDerivAt_xj1 x)⟩

theorem sol_y : Sol (yR 0) (yR 1) where
  d0 := fun x hx => by
    have h := (((((Real.hasDerivAt_log hx.ne').sub_const gK).mul (hasDerivAt_j0 x)).sub (dE tc_small x)).const_mul (2 / Real.pi))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy using yR_zero hy
    · rw [yR_one hx]; field_simp; ring
  d1 := fun x hx => of_x hx (by
    have ht := ((hasDerivAt_mul_t1 (-(x ^ 2 / 4))).comp x (sq_arg x)).const_mul 2
    have h := (((((Real.hasDerivAt_log hx.ne').sub_const gK).mul (hasDerivAt_xj1 x)).sub (hasDerivAt_j0 x)).add ht).const_mul (2 / Real.pi)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [yR_one hy]
      have : y ≠ 0 := ne_of_gt hy
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp]; field_simp; ring
    · rw [yR_zero hx, jR_one]; field_simp; ring)

end Mathri.Special.BesselJ
