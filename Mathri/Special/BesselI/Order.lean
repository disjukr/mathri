/-
The modified Bessel functions of the first kind of integer order, `iR n x = Σ (x/2)^(2k+n)/(k!·(k+n)!)`:

* the entire series `E a s = Σ a_k·s^k` with `|a_k| ≤ 1/k!` and their derivatives (`hasDerivAt_E`);
  `iR n x = (x/2)^n·E (ic n) (x²/4)`, `(E (ic n))' = E (ic (n + 1))`, `(s·E (ic 1))' = E (ic 0)`;
* `iR_eq_lap`: `iR n x = x^n·e^x·lapI n 0 x` with the Laplace transform
  `lapI n k x = c_n/π·∫₀^π (1 - cos θ)^k·sin^(2n) θ·e^(-x(1 - cos θ)) dθ`;
* `lapI_rec`: the recurrence of its moments.
-/
module

public import Mathri.Special.BesselI.Spec
public import Mathri.Special.Real.Laplace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Mathri.Special.BesselI

open MeasureTheory Finset Mathri.Special.Laplace

/-- `I_n x`. -/
noncomputable def iR (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + n) / ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

theorem iR_zero : iR 0 = i0R := by
  funext x; exact tsum_congr fun k => by rw [add_zero, add_zero, sq]

theorem iR_one : iR 1 = i1R := rfl

/-! ## Entire series -/

/-- `Σ a_k·s^k`. -/
noncomputable def E (a : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k : ℕ, a k * s ^ k

/-- The coefficients of the series here. -/
def Small (a : ℕ → ℝ) : Prop := ∀ k, |a k| ≤ 1 / k.factorial

/-- The coefficients of the derivative. -/
def der (a : ℕ → ℝ) (k : ℕ) : ℝ := (k + 1) * a (k + 1)

theorem Small.der {a : ℕ → ℝ} (h : Small a) : Small (der a) := fun k => by
  have := h (k + 1)
  rw [Nat.factorial_succ] at this
  rw [BesselI.der, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
  push_cast; field_simp

theorem Small.summable {a : ℕ → ℝ} (h : Small a) (s : ℝ) : Summable fun k => a k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k => |s| ^ k / k.factorial) (Real.summable_pow_div_factorial |s|) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (h k) (by positivity)

theorem hasDerivAt_E {a : ℕ → ℝ} (h : Small a) (s : ℝ) : HasDerivAt (E a) (E (der a) s) s := by
  have hd := h.der
  have k := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := fun k s => a k * s ^ k)
    (g' := fun k s => a k * (k * s ^ (k - 1))) (t := Metric.ball 0 (|s| + 1)) (y₀ := 0) (y := s)
    (u := fun k => (|s| + 1) ^ (k - 1) / (k - 1).factorial)
    ((summable_nat_add_iff 1).1 (by simpa using Real.summable_pow_div_factorial (|s| + 1))) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun k y _ => (hasDerivAt_pow k y).const_mul (a k))
    (fun k y hy => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      cases k with
      | zero => simp
      | succ k =>
        have h1 := hd k
        have h2 : a (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ (k + 1 - 1)) = der a k * y ^ k := by
          rw [Nat.add_sub_cancel, der]; push_cast; ring
        rw [h2, Real.norm_eq_abs, abs_mul, abs_pow, Nat.add_sub_cancel, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy.le k) h1 (abs_nonneg _) (by positivity))
    (Metric.mem_ball_self (by positivity)) (h.summable 0) (by simp)
  refine k.congr_deriv ?_
  rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).1 ((hd.summable s).congr fun k => by
    rw [Nat.add_sub_cancel, der]; push_cast; ring))]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, E, Nat.add_sub_cancel, der]
  exact tsum_congr fun k => by push_cast; ring

theorem hasDerivAt_E_sq {a : ℕ → ℝ} (h : Small a) (x : ℝ) :
    HasDerivAt (fun x => E a (x ^ 2 / 4)) (E (der a) (x ^ 2 / 4) * (x / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (x / 2) x :=
    ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by norm_num; ring)
  exact (hasDerivAt_E h (x ^ 2 / 4)).comp x h1

/-- The coefficients of `I_n`. -/
noncomputable def ic (n k : ℕ) : ℝ := 1 / ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

theorem ic_small (n : ℕ) : Small (ic n) := fun k => by
  have h1 : (1 : ℝ) ≤ (k + n).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < k.factorial := by positivity
  rw [ic, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le h2 (le_mul_of_one_le_right h2.le h1)

theorem der_ic (n : ℕ) : der (ic n) = ic (n + 1) := by
  funext k
  rw [der, ic, ic, Nat.factorial_succ k, show k + 1 + n = k + (n + 1) by ring]; push_cast; field_simp

theorem iR_eq (n : ℕ) (x : ℝ) : iR n x = (x / 2) ^ n * E (ic n) (x ^ 2 / 4) := by
  rw [iR, E, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ic, show x ^ 2 / 4 = (x / 2) ^ 2 by ring, ← pow_mul, pow_add]; ring

/-- `(s·E (ic 1))' = E (ic 0)`. -/
theorem hasDerivAt_mul_E1 (s : ℝ) : HasDerivAt (fun s => s * E (ic 1) s) (E (ic 0) s) s := by
  refine ((hasDerivAt_id s).mul (hasDerivAt_E (ic_small 1) s)).congr_deriv ?_
  rw [der_ic, one_mul, id]
  have s1 := (ic_small 1).summable s
  have s2 := ((ic_small 2).summable s).mul_left s
  have s0 := (ic_small 0).summable s
  rw [E, E, E, ← tsum_mul_left, s1.tsum_eq_zero_add, s0.tsum_eq_zero_add]
  have e : ∀ k, ic 0 (k + 1) * s ^ (k + 1) = ic 1 (k + 1) * s ^ (k + 1) + s * (ic 2 k * s ^ k) := fun k => by
    change 1 / (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) * s ^ (k + 1) =
      1 / (((k + 1).factorial : ℝ) * ((k + 1 + 1).factorial : ℝ)) * s ^ (k + 1) +
        s * (1 / ((k.factorial : ℝ) * ((k + 1 + 1).factorial : ℝ)) * s ^ k)
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast; field_simp; ring
  rw [tsum_congr e, ((summable_nat_add_iff 1).2 s1).tsum_add s2]
  simp [ic]; ring

/-! ## The integral -/

/-- `c_n/π`, `c_n = 2^n·n!/(2n)!`. -/
noncomputable def cI (n : ℕ) : ℝ := 2 ^ n * n.factorial / (2 * n).factorial / Real.pi

/-- The moments of `e^(-x)·I_n(x)/x^n`. -/
noncomputable def lapI (n k : ℕ) (x : ℝ) : ℝ :=
  mom (volume.restrict (Set.Ioc 0 Real.pi)) (fun t => 1 - Real.cos t) (fun t => cI n * Real.sin t ^ (2 * n)) k x

theorem cI_pos (n : ℕ) : 0 < cI n := by unfold cI; positivity

theorem lapI_ok (n : ℕ) (x : ℝ) :
    Ok (volume.restrict (Set.Ioc 0 Real.pi)) (fun t => 1 - Real.cos t) (fun t => cI n * Real.sin t ^ (2 * n)) x where
  mv := (by fun_prop : Continuous fun t : ℝ => 1 - Real.cos t).aestronglyMeasurable
  mw := (by fun_prop : Continuous fun t : ℝ => cI n * Real.sin t ^ (2 * n)).aestronglyMeasurable
  v0 := .of_forall fun t => sub_nonneg.2 (Real.cos_le_one t)
  w0 := .of_forall fun t => mul_nonneg (cI_pos n).le (by rw [pow_mul]; positivity)
  int := by
    have : Continuous fun t : ℝ => cI n * Real.sin t ^ (2 * n) * Real.exp (-x * (1 - Real.cos t)) := by fun_prop
    exact (this.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Set.Ioc_subset_Icc_self

theorem lapI_eq (n k : ℕ) (x : ℝ) : lapI n k x =
    ∫ t in (0 : ℝ)..Real.pi, (1 - Real.cos t) ^ k * (cI n * Real.sin t ^ (2 * n)) * Real.exp (-x * (1 - Real.cos t)) := by
  rw [lapI, mom, intervalIntegral.integral_of_le Real.pi_pos.le]

/-- `∫₀^π cos^j θ·sin^(2n) θ dθ`. -/
noncomputable def csInt (n j : ℕ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ j * Real.sin t ^ (2 * n)

private theorem zero_of_deriv {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') (h0 : f 0 = 0)
    (h1 : f Real.pi = 0) : ∫ t in (0 : ℝ)..Real.pi, f' t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _), h0, h1, sub_zero]

theorem csInt_rec (n j : ℕ) : (2 * n + j + 2) * csInt n (j + 2) = (j + 1) * csInt n j := by
  have h := zero_of_deriv (f := fun t => Real.sin t ^ (2 * n + 1) * Real.cos t ^ (j + 1))
    (f' := fun t => (2 * n + j + 2) * (Real.cos t ^ (j + 2) * Real.sin t ^ (2 * n)) -
      (j + 1) * (Real.cos t ^ j * Real.sin t ^ (2 * n)))
    (fun t => by
      refine (((Real.hasDerivAt_sin t).pow (2 * n + 1)).mul ((Real.hasDerivAt_cos t).pow (j + 1))).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq t
      have e : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith only [this]
      simp only [Nat.add_sub_cancel, Pi.pow_apply]
      push_cast
      linear_combination (-(j + 1) * Real.cos t ^ j * Real.sin t ^ (2 * n)) * e)
    (by fun_prop) (by simp) (by simp)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  exact sub_eq_zero.1 h

theorem csInt_odd (n k : ℕ) : csInt n (2 * k + 1) = 0 := by
  induction k with
  | zero =>
    have h := zero_of_deriv (f := fun t => Real.sin t ^ (2 * n + 1))
      (f' := fun t => (2 * n + 1) * (Real.cos t ^ 1 * Real.sin t ^ (2 * n)))
      (fun t => ((Real.hasDerivAt_sin t).pow (2 * n + 1)).congr_deriv (by
        simp only [Nat.add_sub_cancel]; push_cast; ring)) (by fun_prop) (by simp) (by simp)
    rw [intervalIntegral.integral_const_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  | succ k ih =>
    have h := csInt_rec n (2 * k + 1)
    rw [ih, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

theorem csInt_zero (n : ℕ) : csInt n 0 = Real.pi * (2 * n).factorial / (4 ^ n * n.factorial ^ 2) := by
  simp only [csInt, pow_zero, one_mul]
  rw [integral_sin_pow_even, mul_div_assoc]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ n, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast; field_simp; ring

theorem csInt_even (n k : ℕ) : cI n * csInt n (2 * k) / (2 * k).factorial = ic n k / 2 ^ (2 * k + n) := by
  induction k with
  | zero =>
    rw [mul_zero, csInt_zero, cI, ic, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one]
    field_simp
  | succ k ih =>
    have h := csInt_rec n (2 * k)
    have e : csInt n (2 * (k + 1)) = (2 * k + 1) * csInt n (2 * k) / (2 * n + 2 * k + 2) := by
      rw [eq_div_iff (by positivity), mul_comm]; push_cast at h; exact h
    have e2 : ic n (k + 1) = ic n k / ((k + 1) * (k + 1 + n)) := by
      rw [ic, ic, Nat.factorial_succ k, show k + 1 + n = k + n + 1 by ring, Nat.factorial_succ (k + n)]
      push_cast; field_simp; ring
    rw [e, e2, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      show 2 * k + 1 + 1 + n = (2 * k + n) + 2 by ring, pow_add]
    have e3 : csInt n (2 * k) = ic n k / 2 ^ (2 * k + n) * (2 * k).factorial / cI n := by
      rw [← ih]; have := (cI_pos n).ne'; field_simp
    have := (cI_pos n).ne'
    rw [e3]; push_cast; field_simp; ring

theorem hasSum_cs (n : ℕ) (x : ℝ) : HasSum (fun j : ℕ => csInt n j / j.factorial * x ^ j)
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n) * Real.exp (x * Real.cos t)) := by
  have sm : Summable fun j : ℕ => |x| ^ j / (j.factorial : ℝ) := Real.summable_pow_div_factorial |x|
  have key : ∀ t : ℝ, HasSum (fun j : ℕ => Real.cos t ^ j * Real.sin t ^ (2 * n) * (x ^ j / j.factorial))
      (Real.sin t ^ (2 * n) * Real.exp (x * Real.cos t)) := fun t => by
    have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (x * Real.cos t)).mul_left (Real.sin t ^ (2 * n))
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 1
    funext j; rw [mul_pow]; ring
  have bd : ∀ (j : ℕ) (t : ℝ),
      ‖Real.cos t ^ j * Real.sin t ^ (2 * n) * (x ^ j / (j.factorial : ℝ))‖ ≤ |x| ^ j / (j.factorial : ℝ) := fun j t => by
    have a1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one t) (n := j)
    have a2 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t) (n := 2 * n)
    have a3 := (mul_le_mul a1 a2 (by positivity) zero_le_one).trans (mul_one (1 : ℝ)).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_pow, Nat.abs_cast]
    exact mul_le_of_le_one_left (by positivity) a3
  have hc : ∀ j : ℕ, Continuous fun t : ℝ => Real.cos t ^ j * Real.sin t ^ (2 * n) * (x ^ j / (j.factorial : ℝ)) :=
    fun j => by fun_prop
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := Real.pi)
    (fun j _ => |x| ^ j / (j.factorial : ℝ)) (fun j => (hc j).aestronglyMeasurable)
    (fun j => .of_forall fun t _ => bd j t) (.of_forall fun _ _ => sm) intervalIntegrable_const
    (.of_forall fun t _ => key t)
  convert hs using 1
  funext j
  rw [intervalIntegral.integral_mul_const, csInt]; ring

/-- **The integral.** -/
theorem iR_eq_lap (n : ℕ) (x : ℝ) : iR n x = x ^ n * (Real.exp x * lapI n 0 x) := by
  have h1 : Real.exp x * lapI n 0 x =
      ∫ t in (0 : ℝ)..Real.pi, cI n * Real.sin t ^ (2 * n) * Real.exp (x * Real.cos t) := by
    rw [lapI_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show x * Real.cos t = x + -x * (1 - Real.cos t) by ring, Real.exp_add]; ring
  have h2 : HasSum (fun j : ℕ => cI n * csInt n j / j.factorial * x ^ j) (Real.exp x * lapI n 0 x) := by
    rw [h1]
    have := (hasSum_cs n x).mul_left (cI n)
    rw [← intervalIntegral.integral_const_mul] at this
    convert this using 1
    · funext j; ring
    · exact intervalIntegral.integral_congr fun t _ => mul_assoc _ _ _
  have h3 : HasSum (fun k : ℕ => cI n * csInt n (2 * k) / (2 * k).factorial * x ^ (2 * k)) (Real.exp x * lapI n 0 x) :=
    (Function.Injective.hasSum_iff (g := fun k : ℕ => 2 * k) (fun a b h => by simpa using h) (fun j hj => by
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := by
        rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
        · exact absurd ⟨k, rfl⟩ hj
        · exact ⟨k, rfl⟩
      rw [csInt_odd]; simp)).2 h2
  rw [← h3.tsum_eq, iR, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [csInt_even, ic, div_pow, pow_add x]; ring

theorem lapI_zero_eq (n : ℕ) (x : ℝ) : lapI n 0 x = Real.exp (-x) * (E (ic n) (x ^ 2 / 4) / 2 ^ n) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h := csInt_even n 0
    rw [lapI_eq]
    simp only [pow_zero, one_mul, neg_zero, zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const_mul]
    have e : csInt n 0 = ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n) := by simp [csInt]
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add] at h
    rw [← e, h, E, tsum_eq_single 0 (fun k hk => by simp [hk])]; simp
  · have h := iR_eq_lap n x
    rw [iR_eq, div_pow] at h
    have hp : x ^ n ≠ 0 := pow_ne_zero n hx
    have h' : E (ic n) (x ^ 2 / 4) / 2 ^ n = Real.exp x * lapI n 0 x := by
      apply mul_left_cancel₀ hp; rw [← h]; ring
    rw [h', ← mul_assoc, ← Real.exp_add]; simp

theorem lapI_one_eq (n : ℕ) (x : ℝ) : lapI n 1 x = lapI n 0 x - x * lapI (n + 1) 0 x := by
  have h1 := hasDerivAt_mom (lapI_ok n (x - 1)) (sub_one_lt x) 0
  have h2 : HasDerivAt (fun x => Real.exp (-x) * (E (ic n) (x ^ 2 / 4) / 2 ^ n))
      (-(lapI n 0 x - x * lapI (n + 1) 0 x)) x := by
    have a1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x :=
      (hasDerivAt_neg x).exp.congr_deriv (by ring)
    refine (a1.mul ((hasDerivAt_E_sq (ic_small n) x).div_const (2 ^ n))).congr_deriv ?_
    rw [lapI_zero_eq, lapI_zero_eq, der_ic, pow_succ]
    field_simp; ring
  have e : mom (volume.restrict (Set.Ioc 0 Real.pi)) (fun t => 1 - Real.cos t) (fun t => cI n * Real.sin t ^ (2 * n)) 0 =
      fun x => Real.exp (-x) * (E (ic n) (x ^ 2 / 4) / 2 ^ n) := funext (lapI_zero_eq n)
  rw [e] at h1
  exact neg_injective (h1.unique h2)

/-- **The recurrence of the moments.** -/
theorem lapI_rec (n k : ℕ) (x : ℝ) :
    x * lapI n (k + 2) x = (k + 2 * n + 1 + 2 * x) * lapI n (k + 1) x - (2 * k + 2 * n + 1) * lapI n k x := by
  let g : ℕ → ℝ → ℝ := fun k t =>
    (1 - Real.cos t) ^ k * (cI n * Real.sin t ^ (2 * n)) * Real.exp (-x * (1 - Real.cos t))
  have hg : ∀ k, Continuous (g k) := fun k => by fun_prop
  have h := zero_of_deriv
    (f := fun t => (1 - Real.cos t) ^ k * (cI n * Real.sin t ^ (2 * n + 1)) * Real.exp (-x * (1 - Real.cos t)))
    (f' := fun t => (2 * k + 2 * n + 1) * g k t - (k + 2 * n + 1 + 2 * x) * g (k + 1) t + x * g (k + 2) t)
    (fun t => by
      have hv : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 1
      have a := ((hv.pow k).mul (((Real.hasDerivAt_sin t).pow (2 * n + 1)).const_mul (cI n))).mul (hv.const_mul (-x)).exp
      refine a.congr_deriv ?_
      have e : Real.sin t ^ 2 = 2 * (1 - Real.cos t) - (1 - Real.cos t) ^ 2 := by
        have := Real.sin_sq_add_cos_sq t; linarith only [this]
      have ec : Real.cos t = 1 - (1 - Real.cos t) := by ring
      simp only [g, Nat.add_sub_cancel, Pi.mul_apply, Pi.pow_apply]
      push_cast
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, zero_add]
        linear_combination (-x * cI n * Real.sin t ^ (2 * n) * Real.exp (-x * (1 - Real.cos t))) * e
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        linear_combination ((k + 1 - x * (1 - Real.cos t)) * (1 - Real.cos t) ^ k * cI n * Real.sin t ^ (2 * n) *
          Real.exp (-x * (1 - Real.cos t))) * e)
    (by fun_prop) (by simp) (by simp)
  have i := fun k => (hg k).intervalIntegrable (μ := volume) 0 Real.pi
  rw [intervalIntegral.integral_add (((i _).const_mul _).sub ((i _).const_mul _)) ((i _).const_mul _),
    intervalIntegral.integral_sub ((i _).const_mul _) ((i _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  rw [lapI_eq, lapI_eq, lapI_eq]
  linarith only [h]

end Mathri.Special.BesselI
