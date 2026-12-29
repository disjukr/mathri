/-
`I_x(a, b)` for `0 < a < 1` by the series of `(1-t)^(b-1)`: with `T = x^a/(a·B(a, b))` and `c_k = Π_{j ≤ k} (j-b)/j`,

    I_x(a, b) = T·(1 + g),     g = a·Σ_{1 ≤ k < N} c_k·x^k/(a+k),     within T·a·|c_N|·x^N·M/(a+N)     (`ser_near`),

and the lower bound `1 - I_x(a, b) ≥ D/(b·x + (1-a)·(1-x))` (`co_low1`), `D = a·T·(1-x)^b`. Both have the factor `a·T`, so that
`1 - T·(1+g)` keeps a relative accuracy as `a → 0`.
-/
module

public import Mathri.Special.BetaincReg.Cmp
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BetaincReg

open FloatLib.Numerics Set

/-- `c_k`. -/
noncomputable def cb (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => cb b k * ((k + 1 - b) / (k + 1))

/-- `Σ_{k < n} c_k·t^k`, `Σ_{k < n} c_k·t^k/(a+k)`. -/
noncomputable def sb (b t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sb b t n + cb b n * t ^ n
noncomputable def ib (a b t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ib a b t n + cb b n * t ^ n / (a + n)

/-- `T`. -/
noncomputable def tT (a b x : ℝ) : ℝ := x ^ a / (a * ProbabilityTheory.beta a b)

section
variable {a b x : ℝ}

private theorem sb_der (b t : ℝ) : ∀ n : ℕ, ∃ d, HasDerivAt (fun t => sb b t n) d t ∧
    (1 - t) * d - (1 - b) * sb b t n = -(n * cb b n * t ^ (n - 1))
  | 0 => ⟨0, by simpa [sb] using hasDerivAt_const t (0 : ℝ), by simp [sb]⟩
  | n + 1 => by
    obtain ⟨d, h1, h2⟩ := sb_der b t n
    refine ⟨_, h1.add ((hasDerivAt_pow n t).const_mul (cb b n)), ?_⟩
    have e : ((n + 1 : ℕ) : ℝ) * cb b (n + 1) = cb b n * (n + 1 - b) := by
      rw [cb]; push_cast; field_simp
    rw [e, sb, Nat.add_sub_cancel]
    cases n with
    | zero => simp only [Nat.cast_zero, pow_zero] at h2 ⊢; linear_combination h2
    | succ n =>
      rw [Nat.add_sub_cancel] at h2 ⊢
      rw [pow_succ]; push_cast at h2 ⊢; linear_combination h2

private theorem sb_zero (b : ℝ) : ∀ n : ℕ, sb b 0 (n + 1) = 1
  | 0 => by simp [sb, cb]
  | n + 1 => by rw [sb, sb_zero b n]; simp

/-- The binomial series, relatively. -/
private theorem sb_near (hb : 0 < b) (h1 : x < 1) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc 0 x) :
    |sb b t n * (1 - t) ^ (1 - b) - 1| ≤ |cb b n| * t ^ n * (1 - x) ^ (-b) := by
  have x0 : 0 ≤ x := ht.1.trans ht.2
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ |cb b n| * t ^ n * (1 - x) ^ (-b) - s * (sb b t n * (1 - t) ^ (1 - b) - 1) := by
    intro s hs
    choose d hd hr using fun t => sb_der b t n
    have D : ∀ u ∈ Icc 0 x, HasDerivAt (fun t => |cb b n| * t ^ n * (1 - x) ^ (-b) - s * (sb b t n * (1 - t) ^ (1 - b) - 1))
        (n * u ^ (n - 1) * (|cb b n| * (1 - x) ^ (-b) + s * cb b n * (1 - u) ^ (-b))) u := fun u hu => by
      have y0 : 0 < 1 - u := by linarith only [hu.2, h1]
      have p := ((hasDerivAt_id u).const_sub 1).rpow_const (p := 1 - b) (.inl y0.ne')
      have h := (((hasDerivAt_pow n u).const_mul |cb b n|).mul_const ((1 - x) ^ (-b))).sub ((((hd u).mul p).sub_const 1).const_mul s)
      refine h.congr_deriv ?_
      simp only [id]
      have e1 : (1 - u) ^ (1 - b - 1) = (1 - u) ^ (-b) := by congr 1; ring
      have e2 : (1 - u) ^ (1 - b) = (1 - u) * (1 - u) ^ (-b) := by
        rw [sub_eq_add_neg 1 b, Real.rpow_add y0, Real.rpow_one]
      rw [e1, e2]
      linear_combination (-(s * (1 - u) ^ (-b))) * hr u
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (fun u hu => (D u hu).continuousAt.continuousWithinAt)
      (fun u hu => (D u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu := interior_subset hu
        rw [(D u hu).deriv]
        have y0 : 0 < 1 - u := by linarith only [hu.2, h1]
        have x1 : 0 < 1 - x := by linarith only [h1]
        have k1 : (1 - u) ^ (-b) ≤ (1 - x) ^ (-b) := Real.rpow_le_rpow_of_nonpos x1 (by linarith only [hu.2]) (by linarith only [hb])
        have k2 := neg_abs_le (s * cb b n)
        rw [abs_mul, hs, one_mul] at k2
        have k3 := mul_le_mul_of_nonneg_left k1 (abs_nonneg (cb b n))
        have k4 := mul_le_mul_of_nonneg_right k2 (Real.rpow_nonneg y0.le (-b))
        exact mul_nonneg (mul_nonneg n.cast_nonneg (pow_nonneg hu.1 _)) (by linarith only [k3, k4]))
    have m := mono (left_mem_Icc.2 x0) ht ht.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa [sb_zero] using m
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith only [k1, k2]

private theorem ib_der (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : 0 < t) : ∀ n : ℕ,
    HasDerivAt (fun t => t ^ a * ib a b t n) (t ^ (a - 1) * sb b t n) t
  | 0 => by simpa [ib, sb] using hasDerivAt_const t (0 : ℝ)
  | n + 1 => by
    have p := Real.hasDerivAt_rpow_const (x := t) (p := a) (.inl ht.ne')
    have q := ((hasDerivAt_pow n t).const_mul (cb b n)).div_const (a + n)
    have h := (ib_der ha b ht n).add (p.mul q)
    have e : (fun t => t ^ a * ib a b t (n + 1)) = (fun t => t ^ a * ib a b t n) + (fun t => t ^ a) * fun t => cb b n * t ^ n / (a + n) := by
      funext t; simp only [Pi.add_apply, Pi.mul_apply, ib]; ring
    rw [e]
    refine h.congr_deriv ?_
    rw [sb, Real.rpow_sub_one ht.ne']
    have an : a + n ≠ 0 := by positivity
    cases n with
    | zero => simp only [Nat.cast_zero, pow_zero, add_zero] at an ⊢; field_simp; ring
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; field_simp

private theorem ib_cont (ha : 0 < a) (b : ℝ) : ∀ n : ℕ, Continuous fun t => t ^ a * ib a b t n
  | 0 => by simpa [ib] using continuous_const
  | n + 1 => by
    have e : (fun t => t ^ a * ib a b t (n + 1)) = fun t => t ^ a * ib a b t n + t ^ a * (cb b n * t ^ n / (a + n)) := by
      funext t; simp only [ib]; ring
    rw [e]
    exact (ib_cont ha b n).add ((Real.continuous_rpow_const ha.le).mul (by fun_prop))

/-- **The series**, `M ≥ (1-t)^(b-1)·(1-x)^(-b)` on `[0, x]`. -/
theorem ser_near (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {n : ℕ} (hn : 0 < n) {M : ℝ}
    (hM : ∀ t ∈ Ioo 0 x, (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ M) :
    |betainc a b x - tT a b x * (a * ib a b x n)| ≤ tT a b x * (a * (|cb b n| * x ^ n * M / (a + n))) := by
  have B0 := ProbabilityTheory.beta_pos ha hb
  set β := ProbabilityTheory.beta a b with hβ
  have an : 0 < a + n := by positivity
  have key : ∀ s : ℝ, |s| = 1 → 0 ≤ |cb b n| * M / (β * (a + n)) * x ^ (a + n) - s * (betainc a b x - x ^ a * ib a b x n / β) := by
    intro s hs
    have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun x => |cb b n| * M / (β * (a + n)) * x ^ (a + n) - s * (betainc a b x - x ^ a * ib a b x n / β))
        (t ^ (a - 1) / β * (|cb b n| * t ^ n * M + s * ((1 - t) ^ (b - 1) * (sb b t n * (1 - t) ^ (1 - b) - 1)))) t := fun t ht => by
      have y0 : 0 < 1 - t := by linarith only [ht.2, h1]
      have p := (Real.hasDerivAt_rpow_const (x := t) (p := a + n) (.inl ht.1.ne')).const_mul (|cb b n| * M / (β * (a + n)))
      have q := ((hasDerivAt_betainc_right (b := b) ha ht.1 (ht.2.trans h1)).sub ((ib_der ha b ht.1 n).div_const β)).const_mul s
      refine (p.sub q).congr_deriv ?_
      have e1 : t ^ (a + n - 1) = t ^ (a - 1) * t ^ n := by
        rw [show a + n - 1 = a - 1 + n by ring, Real.rpow_add ht.1, Real.rpow_natCast]
      have e2 : (1 - t) ^ (b - 1) * (1 - t) ^ (1 - b) = 1 := by rw [← Real.rpow_add y0]; simp
      rw [e1, ← hβ]
      field_simp
      linear_combination (-(s * t ^ (a - 1) * sb b t n)) * e2
    have cont : ContinuousOn (fun x => |cb b n| * M / (β * (a + n)) * x ^ (a + n) - s * (betainc a b x - x ^ a * ib a b x n / β)) (Icc 0 x) :=
      ((Real.continuous_rpow_const an.le).const_mul _).continuousOn.sub
        (((inc_cont ha h0.le h1).sub ((ib_cont ha b n).div_const β).continuousOn).const_mul s)
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) cont
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have y0 : 0 < 1 - t := by linarith only [ht.2, h1]
        have t0 := ht.1
        have yp : 0 ≤ (1 - t) ^ (b - 1) := Real.rpow_nonneg y0.le _
        have k1 := sb_near hb h1 hn (t := t) ⟨t0.le, ht.2.le⟩
        have k2 := mul_le_mul_of_nonneg_left k1 yp
        have k3 := mul_le_mul_of_nonneg_left (hM t ht) (by positivity : 0 ≤ |cb b n| * t ^ n)
        have k4 := neg_abs_le (s * ((1 - t) ^ (b - 1) * (sb b t n * (1 - t) ^ (1 - b) - 1)))
        rw [abs_mul, hs, one_mul, abs_mul, abs_of_nonneg yp] at k4
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg t0.le _) B0.le) (by linarith only [k2, k3, k4]))
    have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
    simpa only [betainc_zero, Real.zero_rpow ha.ne', Real.zero_rpow an.ne', zero_mul, mul_zero, zero_div, sub_zero] using m
  have k1 := key 1 abs_one
  have k2 := key (-1) (by simp)
  have e1 : tT a b x * (a * ib a b x n) = x ^ a * ib a b x n / β := by unfold tT; rw [← hβ]; field_simp
  have e2 : tT a b x * (a * (|cb b n| * x ^ n * M / (a + n))) = |cb b n| * M / (β * (a + n)) * x ^ (a + n) := by
    unfold tT; rw [← hβ, Real.rpow_add h0, Real.rpow_natCast]; field_simp
  rw [e1, e2, abs_le]; constructor <;> linarith only [k1, k2]

/-- **The other side from below**, `a ≤ 1`. -/
theorem co_low1 (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) :
    dn a b x / (b * x + (1 - a) * (1 - x)) ≤ 1 - betainc a b x := by
  have a1 : 0 ≤ 1 - a := by linarith only [ha1]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have y1 : 1 - x < 1 := by linarith only [h0]
  have w0 : ∀ t ∈ Icc 0 (1 - x), 0 < b * (1 - t) + (1 - a) * t := fun t ht => by
    have : 0 < 1 - t := by linarith only [ht.2, h0]
    have := mul_nonneg a1 ht.1
    positivity
  have key : 0 ≤ betainc b a (1 - x) - dn b a (1 - x) / (b * (1 - (1 - x)) + (1 - a) * (1 - x)) := by
    have hd : ∀ t ∈ Ioo 0 (1 - x), HasDerivAt (fun t => betainc b a t - dn b a t / (b * (1 - t) + (1 - a) * t))
        (dn b a t * ((1 - a) * t) / (t * (1 - t)) / (b * (1 - t) + (1 - a) * t) ^ 2) t := fun t ht => by
      have t1 : t < 1 := ht.2.trans y1
      have z0 : 0 < 1 - t := by linarith only [t1]
      have t0 := ht.1
      have w := w0 t ⟨ht.1.le, ht.2.le⟩
      have dw : HasDerivAt (fun t => b * (1 - t) + (1 - a) * t) (b * (-1) + (1 - a) * 1) t :=
        (((hasDerivAt_id t).const_sub 1).const_mul b).add ((hasDerivAt_id t).const_mul (1 - a))
      have d := (inc_der (b := a) hb t0 t1).sub ((dn_der (a := b) (b := a) t0 t1).div dw w.ne')
      refine d.congr_deriv ?_
      field_simp; ring
    have cont : ContinuousOn (fun t => betainc b a t - dn b a t / (b * (1 - t) + (1 - a) * t)) (Icc 0 (1 - x)) :=
      (inc_cont hb y0.le y1).sub ((dn_cont hb y1).div (by fun_prop) fun t ht => (w0 t ht).ne')
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - x)) cont
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        have z0 : 0 < 1 - t := by linarith only [ht.2, y1]
        have t0 := ht.1
        have := dn_pos hb ha t0 (by linarith only [z0])
        positivity)
    have m := mono (left_mem_Icc.2 y0.le) (right_mem_Icc.2 y0.le) y0.le
    simpa only [betainc_zero, dn_zero hb, zero_div, sub_zero] using m
  have e := betainc_add_betainc ha hb h0.le h1.le
  rw [dn_symm, sub_sub_cancel] at key
  linarith only [key, e]

theorem dn_tT (ha : 0 < a) (hb : 0 < b) (x : ℝ) : dn a b x = a * tT a b x * (1 - x) ^ b := by
  have := ProbabilityTheory.beta_pos ha hb
  unfold dn tT; field_simp
end

end Mathri.Special.BetaincReg
