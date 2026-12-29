/-
The continued fraction of `Q(a, x)` (Legendre): its convergents `A_n/B_n`, `y_(n+2) = (x + 2n + 3 - a)·y_(n+1) -
(n+1)(n+1-a)·y_n`, with `x·p(x)`, `p` the density. In closed form (`resid`)

    x·(A_n/B_n)' - (x - a)·A_n/B_n + 1 = c_n/B_n²,     c_n = Π_{k ≤ n} k(k - a),

so that `1 - x·p·A_n/B_n` has the derivative `p·(1 - c_n/B_n²)`. For `x ≥ a`, `B_n` increases, and the convergent is within
the largest `|c_n|/B_n²`, the one at `x`, relatively (`frac_near`).
-/
module

public import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology

/-- The recurrence, from `y0` and `y1`. -/
def fr (a x y0 y1 : ℝ) : ℕ → ℝ
  | 0 => y0
  | 1 => y1
  | n + 2 => (x + 2 * (n + 1) + 1 - a) * fr a x y0 y1 (n + 1) - (n + 1) * (n + 1 - a) * fr a x y0 y1 n

/-- The denominators and the numerators. -/
def fB (a x : ℝ) : ℕ → ℝ := fr a x 1 (x + 1 - a)
def fA (a x : ℝ) : ℕ → ℝ := fr a x 0 1
/-- `c_n`. -/
def fc (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (n + 1) * (n + 1 - a) * fc a n

theorem fB_two (a x : ℝ) (n : ℕ) : fB a x (n + 2) = (x + 2 * (n + 1) + 1 - a) * fB a x (n + 1) - (n + 1) * (n + 1 - a) * fB a x n := rfl
theorem fA_two (a x : ℝ) (n : ℕ) : fA a x (n + 2) = (x + 2 * (n + 1) + 1 - a) * fA a x (n + 1) - (n + 1) * (n + 1 - a) * fA a x n := rfl
theorem fB_one (a x : ℝ) : fB a x 1 = x + 1 - a := rfl
theorem fA_one (a x : ℝ) : fA a x 1 = 1 := rfl
theorem fB_zero (a x : ℝ) : fB a x 0 = 1 := rfl
theorem fA_zero (a x : ℝ) : fA a x 0 = 0 := rfl

/-- The derivative of `B_n`, times `x`. -/
theorem fB_der (a x : ℝ) : ∀ n, ∃ d, HasDerivAt (fun x => fB a x n) d x ∧ x * d = fB a x (n + 1) - (x + n + 1 - a) * fB a x n
  | 0 => ⟨0, hasDerivAt_const x 1, by rw [fB_one, fB_zero]; push_cast; ring⟩
  | 1 => ⟨1, ((hasDerivAt_id x).add_const 1).sub_const a, by rw [fB_two, fB_one, fB_zero]; push_cast; ring⟩
  | n + 2 => by
    obtain ⟨d0, h0, e0⟩ := fB_der a x n
    obtain ⟨d1, h1, e1⟩ := fB_der a x (n + 1)
    have hb : HasDerivAt (fun x => x + 2 * ((n : ℝ) + 1) + 1 - a) 1 x :=
      (((hasDerivAt_id x).add_const _).add_const 1).sub_const a
    refine ⟨_, (hb.mul h1).sub (h0.const_mul (((n : ℝ) + 1) * (n + 1 - a))), ?_⟩
    have r1 := fB_two a x n
    have r2 := fB_two a x (n + 1)
    push_cast at e0 e1 r2 ⊢
    linear_combination (x + 2 * ((n : ℝ) + 1) + 1 - a) * e1 - ((n : ℝ) + 1) * (n + 1 - a) * e0 - r2 + (x + n + 1 - a) * r1

theorem fA_der (a x : ℝ) : ∀ n, ∃ d, HasDerivAt (fun x => fA a x n) d x ∧ x * d = fA a x (n + 1) - (n + 1) * fA a x n - fB a x n
  | 0 => ⟨0, hasDerivAt_const x 0, by rw [fA_one, fA_zero, fB_zero]; ring⟩
  | 1 => ⟨0, hasDerivAt_const x 1, by rw [fA_two, fA_one, fA_zero, fB_one]; push_cast; ring⟩
  | n + 2 => by
    obtain ⟨d0, h0, e0⟩ := fA_der a x n
    obtain ⟨d1, h1, e1⟩ := fA_der a x (n + 1)
    have hb : HasDerivAt (fun x => x + 2 * ((n : ℝ) + 1) + 1 - a) 1 x :=
      (((hasDerivAt_id x).add_const _).add_const 1).sub_const a
    refine ⟨_, (hb.mul h1).sub (h0.const_mul (((n : ℝ) + 1) * (n + 1 - a))), ?_⟩
    have r1 := fA_two a x n
    have r2 := fA_two a x (n + 1)
    have r3 := fB_two a x n
    push_cast at e0 e1 r2 ⊢
    linear_combination (x + 2 * ((n : ℝ) + 1) + 1 - a) * e1 - ((n : ℝ) + 1) * (n + 1 - a) * e0 - r2 + (n + 1) * r1 + r3

/-- The determinant. -/
theorem fr_det (a x : ℝ) : ∀ n, fA a x (n + 1) * fB a x n - fA a x n * fB a x (n + 1) = fc a n
  | 0 => by rw [fA_one, fA_zero, fB_zero]; simp [fc]
  | n + 1 => by
    have ih := fr_det a x n
    rw [fA_two, fB_two, fc]
    linear_combination ((n : ℝ) + 1) * (n + 1 - a) * ih

/-- For `x ≥ a > 0`, `B_(n+1) ≥ (n+1)·B_n > 0`. -/
theorem fB_grow {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) : ∀ n, 1 ≤ fB a x n ∧ (n + 1) * fB a x n ≤ fB a x (n + 1)
  | 0 => by rw [fB_one, fB_zero]; push_cast; exact ⟨le_rfl, by linarith only [hx]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := fB_grow ha hx n
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have p1 : 1 ≤ fB a x (n + 1) := by nlinarith only [h1, h2, n0]
    refine ⟨p1, ?_⟩
    rw [fB_two]
    push_cast
    rcases le_total ((n : ℝ) + 1) a with h | h
    · have k1 : 0 ≤ ((n : ℝ) + 1) * (a - (n + 1)) * fB a x n :=
        mul_nonneg (mul_nonneg (by linarith only [n0]) (by linarith only [h])) (by linarith only [h1])
      have k2 : 0 ≤ (x - a + n + 1) * fB a x (n + 1) := mul_nonneg (by linarith only [hx, n0]) (by linarith only [p1])
      linarith only [k1, k2]
    · have k1 := mul_le_mul_of_nonneg_left h2 (by linarith only [h] : 0 ≤ (n : ℝ) + 1 - a)
      have k2 : 0 ≤ x * fB a x (n + 1) := mul_nonneg (by linarith only [ha, hx]) (by linarith only [p1])
      linarith only [k1, k2]

theorem fB_mono {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y) (n : ℕ) : fB a x n ≤ fB a y n := by
  have hd := fun t => fB_der a t n
  choose d hd1 hd2 using hd
  have key : MonotoneOn (fun t => fB a t n) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd1 t).deriv]
    have t0 : 0 < t := ha.trans ht
    refine nonneg_of_mul_nonneg_right ?_ t0
    rw [hd2 t]
    cases n with
    | zero => rw [fB_one, fB_zero]; push_cast; linarith only []
    | succ n =>
      obtain ⟨h1, h2⟩ := fB_grow ha (le_of_lt ht) n
      rw [fB_two]
      push_cast
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have k : ((n : ℝ) + 1 - a) * fB a t n ≤ fB a t (n + 1) := by nlinarith only [h1, h2, ha]
      have := mul_le_mul_of_nonneg_left k (by linarith only [n0] : 0 ≤ (n : ℝ) + 1)
      linarith only [this]
  exact key hx (hx.trans hxy) hxy

private theorem fA_lim (a : ℝ) : ∀ n (b : ℝ), Tendsto (fun x => x ^ b * Real.exp (-x) * fA a x n) atTop (𝓝 0)
  | 0, b => by simp only [fA_zero, mul_zero]; exact tendsto_const_nhds
  | 1, b => by simpa only [fA_one, mul_one] using tendsto_rpow_exp b
  | n + 2, b => by
    have h1 := fA_lim a (n + 1) (b + 1)
    have h2 := (fA_lim a (n + 1) b).const_mul (2 * ((n : ℝ) + 1) + 1 - a)
    have h3 := (fA_lim a n b).const_mul (((n : ℝ) + 1) * (n + 1 - a))
    have h := (h1.add h2).sub h3
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [fA_two, Real.rpow_add_one hx.ne']
    ring

/-- **The convergents.** -/
theorem frac_near {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (n : ℕ) :
    |x * dens a x * (fA a x n / fB a x n) - igammac a x| ≤ |fc a n| / fB a x n ^ 2 * igammac a x := by
  have x0 : 0 < x := ha.trans_le hx
  have hda := fun t => fA_der a t n
  have hdb := fun t => fB_der a t n
  choose da ha1 ha2 using hda
  choose db hb1 hb2 using hdb
  have hB : ∀ t ∈ Ici x, 1 ≤ fB a t n := fun t ht => (fB_grow ha (hx.trans ht) n).1
  have hd : ∀ t ∈ Ici x, HasDerivAt (fun t => 1 - t * dens a t * (fA a t n / fB a t n))
      (dens a t * (1 - fc a n / fB a t n ^ 2)) t := fun t ht => by
    have t0 : 0 < t := x0.trans_le ht
    have b0 : 0 < fB a t n := zero_lt_one.trans_le (hB t ht)
    refine (((hasDerivAt_xdens t0).mul ((ha1 t).div (hb1 t) b0.ne')).const_sub 1).congr_deriv ?_
    have e1 := ha2 t
    have e2 := hb2 t
    have e3 := fr_det a t n
    have e4 : t * (da t * fB a t n - fA a t n * db t) = fc a n + (t - a) * fA a t n * fB a t n - fB a t n ^ 2 := by
      linear_combination fB a t n * e1 - fA a t n * e2 + e3
    have e5 : t * dens a t * ((da t * fB a t n - fA a t n * db t) / fB a t n ^ 2) =
        dens a t * ((fc a n + (t - a) * fA a t n * fB a t n - fB a t n ^ 2) / fB a t n ^ 2) := by rw [← e4]; ring
    simp only [Pi.div_apply]
    rw [e5]
    field_simp
    ring
  have h := cmp_top (ε := |fc a n| / fB a x n ^ 2) ha x0 hd (fun t ht => by
    have p := dens_pos ha (x0.trans_le ht)
    have b1 := hB x self_mem_Ici
    have b2 := fB_mono ha hx ht n
    rw [show dens a t * (1 - fc a n / fB a t n ^ 2) - dens a t = -(fc a n / fB a t n ^ 2 * dens a t) by ring, abs_neg,
      abs_mul, abs_of_pos p, abs_div, abs_of_nonneg (sq_nonneg (fB a t n))]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ (by linarith only [b1]) b2 2)) (by
    -- the limit
    have h1 := ((fA_lim a n a).div_const (Real.Gamma a)).norm
    rw [zero_div, norm_zero] at h1
    have h2 : Tendsto (fun t => t * dens a t * (fA a t n / fB a t n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop x] with t ht
      have t0 : 0 < t := x0.trans_le ht
      have b1 := hB t ht
      rw [xdens_eq t0, show t ^ a * Real.exp (-t) * fA a t n / Real.Gamma a =
        t ^ a * Real.exp (-t) / Real.Gamma a * fA a t n by ring, norm_mul, norm_mul, norm_div]
      refine mul_le_mul_of_nonneg_left ((norm_div _ _).trans_le (div_le_self (norm_nonneg _) ?_)) (by positivity)
      rw [Real.norm_eq_abs]; exact b1.trans (le_abs_self _)
    simpa using h2.const_sub 1)
  rw [show x * dens a x * (fA a x n / fB a x n) - igammac a x =
    igamma a x - (1 - x * dens a x * (fA a x n / fB a x n)) by unfold igammac; ring]
  exact h

end Mathri.Special.GammaInc
