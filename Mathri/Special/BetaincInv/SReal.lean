/-
The small form of the inverses, `0 < a ≤ 2`, `x ≤ 1/2` and `x (a+b+2) ≤ 3` with a slack, in real numbers: `I_x(a, b) = T J`,
`T = x^a Γ(a+b)/(Γ(b) Γ(1+a))`, and `J` against the 25 terms `G` of its series (`ser_log`: `log G - log J` within `0.79·2^-32 a` for `b ≥ 1`, `0.26·2^-32 a` for `b ≥ 2` and
`0.65·2^-29 a` for every `b`, where the tail after them is as large as that near `x = 1/2`); `J (1-x)^-b`, that is `a` times `I` over
its derivative in `log(x/(1-x))`, is between 1 and 20.3, and at most 4.01 for `b < 1` (`qr_bd`).
-/
module

public import Mathri.Special.BetaincReg.Small
public import Mathri.Special.BetaincReg.SmallErr
import Mathri.Special.BetaincReg.Cmp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincInv

open Set FloatLib.Numerics Mathri.Special.BetaincReg

/-- `J`. -/
noncomputable def jr (a b x : ℝ) : ℝ := betainc a b x / tT a b x

/-- `a I` over the derivative of `I`. -/
noncomputable def qr (a b x : ℝ) : ℝ := a * betainc a b x / dn a b x

section
variable {a b x : ℝ}

theorem tT_pos (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) : 0 < tT a b x :=
  div_pos (Real.rpow_pos_of_pos h0 a) (mul_pos ha (ProbabilityTheory.beta_pos ha hb))

/-- `s (c T - I)` grows where `s (c - (1-t)^(b-1)) ≥ 0`. -/
private theorem inc_cmp (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (s c : ℝ)
    (h : ∀ t ∈ Ioo 0 x, 0 ≤ s * (c - (1 - t) ^ (b - 1))) : 0 ≤ s * (c * tT a b x - betainc a b x) := by
  have dT : ∀ t, 0 < t → HasDerivAt (fun t => tT a b t) (a / t * tT a b t) t := fun t ht => by
    unfold tT
    refine ((Real.hasDerivAt_rpow_const (p := a) (.inl ht.ne')).div_const _).congr_deriv ?_
    rw [Real.rpow_sub_one ht.ne']; field_simp
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => s * (c * tT a b t - betainc a b t))
      (a * tT a b t / t * (s * (c - (1 - t) ^ (b - 1)))) t := fun t ht => by
    have t1 : t < 1 := ht.2.trans h1
    have t0 := ht.1
    have z0 : 0 < 1 - t := by linarith only [t1]
    refine ((((dT t ht.1).const_mul c).sub (inc_der (b := b) ha ht.1 t1)).const_mul s).congr_deriv ?_
    rw [dn_tT ha hb, Real.rpow_sub_one z0.ne']
    field_simp
  have cont : ContinuousOn (fun t => s * (c * tT a b t - betainc a b t)) (Icc 0 x) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub (ContinuousOn.mul continuousOn_const ?_) (inc_cont (b := b) ha h0.le h1))
    unfold tT
    exact ContinuousOn.div_const (fun t _ => (Real.continuousAt_rpow_const t a (.inr ha.le)).continuousWithinAt) _
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) cont
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      have T0 := tT_pos ha hb ht.1
      have t0 := ht.1
      exact mul_nonneg (by positivity) (h t ht))
  have m := mono (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0.le
  simpa only [betainc_zero, tT, Real.zero_rpow ha.ne', zero_div, mul_zero, sub_zero] using m

theorem jr_ge (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {c : ℝ} (h : ∀ t ∈ Ioo 0 x, c ≤ (1 - t) ^ (b - 1)) : c ≤ jr a b x := by
  have := inc_cmp ha hb h0 h1 (-1) c fun t ht => by linarith only [h t ht]
  rw [jr, le_div_iff₀ (tT_pos ha hb h0)]; linarith only [this]

theorem jr_le (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) {c : ℝ} (h : ∀ t ∈ Ioo 0 x, (1 - t) ^ (b - 1) ≤ c) : jr a b x ≤ c := by
  have := inc_cmp ha hb h0 h1 1 c fun t ht => by linarith only [h t ht]
  rw [jr, div_le_iff₀ (tT_pos ha hb h0)]; linarith only [this]

theorem jr_ge1 (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < x) (h1 : x < 1) : (1 - x) ^ (b - 1) ≤ jr a b x :=
  jr_ge ha (by linarith only [hb]) h0 h1 fun t ht =>
    Real.rpow_le_rpow (by linarith only [h1]) (by linarith only [ht.2]) (by linarith only [hb])

theorem jr_ge2 (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) (h0 : 0 < x) (h1 : x < 1) : 1 ≤ jr a b x :=
  jr_ge ha hb h0 h1 fun t ht =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [hb1])

theorem jr_le1 (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < x) (h1 : x < 1) : jr a b x ≤ 1 :=
  jr_le ha (by linarith only [hb]) h0 h1 fun t ht =>
    Real.rpow_le_one (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [hb])

private theorem pow_neg_le (hx : x ≤ 1025 / 2048) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ x) {e : ℝ} (he : -1 ≤ e) :
    (1 - t) ^ e ≤ 2048 / 1023 := by
  have z0 : 0 < 1 - t := by linarith only [ht, hx]
  refine (Real.rpow_le_rpow_of_exponent_ge z0 (by linarith only [h0]) he).trans ?_
  rw [Real.rpow_neg_one, inv_le_comm₀ z0 (by norm_num)]; norm_num; linarith only [ht, hx]

theorem jr_le2 (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) : jr a b x ≤ 2048 / 1023 :=
  jr_le ha hb h0 (by linarith only [hx]) fun _ ht =>
    pow_neg_le hx ht.1.le ht.2.le (by linarith only [hb])

theorem qr_eq (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) : qr a b x = jr a b x * (1 - x) ^ (-b) := by
  have y0 : 0 < 1 - x := by linarith only [h1]
  have := tT_pos ha hb h0
  have := Real.rpow_pos_of_pos y0 b
  rw [qr, jr, dn_tT ha hb, Real.rpow_neg y0.le]; field_simp

/-- `-b log(1-x)`. -/
theorem blog_le (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    0 ≤ -(b * Real.log (1 - x)) ∧ -(b * Real.log (1 - x)) ≤ 301 / 100 := by
  have y0 : 0 < 1 - x := by linarith only [hx]
  refine ⟨by
    have := mul_nonpos_of_nonneg_of_nonpos hb.le (Real.log_nonpos y0.le (by linarith only [h0]) : Real.log (1 - x) ≤ 0)
    linarith only [this], ?_⟩
  have s := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos h0]; linarith only [hx]) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [abs_of_pos h0] at s
  have s1 := (abs_le.1 s).1
  have q : x ^ (4 + 1) / (1 - x) ≤ 201 / 100 * x ^ 5 := by
    rw [show 4 + 1 = 5 from rfl, div_le_iff₀ y0]
    have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x ^ 5)
    linarith only [this, pow_pos h0 5]
  have bx : b * x ≤ 3075 / 1024 - 2 * x := by have := mul_pos h0 ha; linarith only [hr, this]
  have l : -(x * (1 + x / 2 + x ^ 2 / 3 + x ^ 3 / 4 + 201 / 100 * x ^ 4)) ≤ Real.log (1 - x) := by norm_num at s1; linarith only [s1, q]
  have k1 := mul_le_mul_of_nonneg_left l hb.le
  have m := mul_le_mul_of_nonneg_right bx (by positivity : 0 ≤ 1 + x / 2 + x ^ 2 / 3 + x ^ 3 / 4 + 201 / 100 * x ^ 4)
  have e1 : x * (56 / 10 - 402 / 100 * x) ≤ 181 / 100 := by
    have : 0 ≤ (1025 / 2048 - x) * (56 / 10 - 402 / 100 * (1025 / 2048 + x)) := mul_nonneg (by linarith only [hx]) (by linarith only [hx])
    linarith only [this]
  have x2 : x ^ 2 ≤ 251 / 1000 := (pow_le_pow_left₀ h0.le hx 2).trans (by norm_num)
  have e2 : x ^ 2 * (x * (56 / 10 - 402 / 100 * x)) ≤ 251 / 1000 * (181 / 100) :=
    mul_le_mul x2 e1 (mul_nonneg h0.le (by linarith only [hx])) (by norm_num)
  have e3 := mul_le_mul_of_nonneg_left e2 h0.le
  have e4 := mul_le_mul_of_nonneg_left hx h0.le
  have e5 := mul_le_mul_of_nonneg_left x2 h0.le
  have e6 : 0 ≤ x ^ 4 := by positivity
  linarith only [k1, m, e3, e4, e5, e6, h0]

theorem pow_eq (h1 : x < 1) (b : ℝ) : (1 - x) ^ (-b) = Real.exp (-(b * Real.log (1 - x))) := by
  rw [Real.rpow_def_of_pos (by linarith only [h1])]; congr 1; ring

theorem pow_bd (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    1 ≤ (1 - x) ^ (-b) ∧ (1 - x) ^ (-b) ≤ 203 / 10 := by
  obtain ⟨l0, l1⟩ := blog_le ha hb h0 hx hr
  rw [pow_eq (by linarith only [hx])]
  refine ⟨Real.one_le_exp l0, (Real.exp_le_exp.2 l1).trans ?_⟩
  have e1 := Real.exp_one_lt_d9
  have e2 : Real.exp (301 / 100) = Real.exp 1 ^ 3 * Real.exp (1 / 100) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have e3 : Real.exp (1 / 100) ≤ 100 / 99 := by
    have := Real.add_one_le_exp (-(1 / 100) : ℝ)
    rw [Real.exp_neg] at this
    rw [← inv_inv (Real.exp (1 / 100))]
    exact (inv_anti₀ (by norm_num) (by linarith only [this] : (99 : ℝ) / 100 ≤ _)).trans (by norm_num)
  rw [e2]
  have e4 := pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 3
  exact (mul_le_mul e4 e3 (Real.exp_pos _).le (by positivity)).trans (by norm_num)

theorem jr_bd (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    10 / 203 ≤ jr a b x ∧ jr a b x ≤ 2048 / 1023 := by
  have h1 : x < 1 := by linarith only [hx]
  have y0 : 0 < 1 - x := by linarith only [h1]
  rcases le_total 1 b with b1 | b1
  · refine ⟨le_trans ?_ (jr_ge1 ha b1 h0 h1), (jr_le1 ha b1 h0 h1).trans (by norm_num)⟩
    have p := (pow_bd ha hb h0 hx hr).2
    have k : (1 - x) ^ b ≤ (1 - x) ^ (b - 1) := Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) (by linarith only)
    rw [Real.rpow_neg y0.le, inv_le_comm₀ (Real.rpow_pos_of_pos y0 b) (by norm_num)] at p
    norm_num at p ⊢; linarith only [p, k]
  · exact ⟨(by norm_num : (10 : ℝ) / 203 ≤ 1).trans (jr_ge2 ha hb b1 h0 h1), jr_le2 ha hb h0 hx⟩

/-- **The slope.** -/
theorem qr_bd (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    1 ≤ qr a b x ∧ qr a b x ≤ 203 / 10 ∧ (b < 1 → qr a b x ≤ 401 / 100) := by
  have h1 : x < 1 := by linarith only [hx]
  have y0 : 0 < 1 - x := by linarith only [h1]
  obtain ⟨p1, p2⟩ := pow_bd ha hb h0 hx hr
  have p0 : 0 < (1 - x) ^ (-b) := by linarith only [p1]
  rw [qr_eq ha hb h0 h1]
  rcases le_or_gt 1 b with b1 | b1
  · refine ⟨?_, ?_, fun h => absurd h (not_lt.2 b1)⟩
    · have := mul_le_mul_of_nonneg_right (jr_ge1 ha b1 h0 h1) p0.le
      refine le_trans ?_ this
      rw [← Real.rpow_add y0, show b - 1 + -b = (-1 : ℝ) by ring, Real.rpow_neg_one]
      exact (one_le_inv₀ y0).2 (by linarith only [h0])
    · have := mul_le_mul_of_nonneg_right (jr_le1 ha b1 h0 h1) p0.le
      linarith only [this, p2]
  · have q := pow_neg_le (e := -b) hx h0.le le_rfl (by linarith only [b1])
    have q1 := jr_ge2 ha hb b1.le h0 h1
    have q2 := jr_le2 ha hb h0 hx
    have r : jr a b x * (1 - x) ^ (-b) ≤ 2048 / 1023 * (2048 / 1023) := mul_le_mul q2 q p0.le (by norm_num)
    exact ⟨one_le_mul_of_one_le_of_one_le q1 p1, r.trans (by norm_num), fun _ => r.trans (by norm_num)⟩

/-! ## The series -/

/-- The bound, in `2^-32`. -/
private def tr (m : ℕ) : ℚ := if m < 2 then 785 / 1000 else 1 / 4

private def tab (m : ℕ) : Bool := decide (cq m 26 * xq m ^ 26 * 2 ^ 32 ≤ tr m * 26 * (1 - xq m) ^ (2 * m + 1))

private theorem tabOK : ∀ m < 26, 1 ≤ m → tab m = true := by decide +kernel

/-- `|c_26| x^26 (1-x)^(1-2b)` for `b ≥ 1`. -/
private theorem big_le (ha : 0 < a) (hb : 1 ≤ b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    |cb b 26| * x ^ 26 * 2 ^ 32 ≤ (if b < 2 then 785 / 1000 else 1 / 4) * 26 * (1 - x) ^ (2 * b - 1) := by
  have b0 : 0 < b := by linarith only [hb]
  have y0 : 0 < 1 - x := by linarith only [hx]
  rcases lt_or_ge b 26 with h | h
  · obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ b ∧ b < m + 1 := ⟨⌊b⌋₊, Nat.floor_le b0.le, Nat.lt_floor_add_one b⟩
    have hm : m < 26 := by exact_mod_cast m1.trans_lt h
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < m + 1 := hb.trans_lt m2
      have : (0 : ℝ) < m := by linarith only [this]
      exact_mod_cast this
    have t := of_decide_eq_true (tabOK m hm hm1)
    have t' := (Rat.cast_le (K := ℝ)).2 t
    push_cast at t'
    have tm : ((tr m : ℚ) : ℝ) = if b < 2 then 785 / 1000 else 1 / 4 := by
      unfold tr
      by_cases h2 : m < 2
      · have : (m : ℝ) + 1 ≤ 2 := by exact_mod_cast h2
        rw [ite_eq_left h2, ite_eq_left (by linarith only [this, m2])]; norm_num
      · have : (2 : ℝ) ≤ m := by exact_mod_cast not_lt.1 h2
        rw [ite_eq_right h2, ite_eq_right (by linarith only [this, m1])]; norm_num
    have t0 : (0 : ℝ) ≤ if b < 2 then 785 / 1000 else 1 / 4 := by split_ifs <;> norm_num
    rw [tm] at t'
    have xm : x ≤ (xq m : ℝ) := by
      unfold xq; push_cast
      refine le_min hx ?_
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by linarith only [m1, ha]) h0.le).trans hr
    have x1 : (xq m : ℝ) ≤ 1025 / 2048 := by unfold xq; push_cast; exact min_le_left _ _
    have c0 : (0 : ℝ) ≤ cq m 26 := by exact_mod_cast cq_nonneg m 26
    have k1 : |cb b 26| * x ^ 26 ≤ cq m 26 * (xq m : ℝ) ^ 26 :=
      mul_le_mul (cb_le m1 m2 26) (pow_le_pow_left₀ h0.le xm 26) (by positivity) c0
    have k2 : (1 - (xq m : ℝ)) ^ (2 * m + 1) ≤ (1 - x) ^ (2 * m + 1) :=
      pow_le_pow_left₀ (by linarith only [x1]) (by linarith only [xm]) _
    have k3 : (1 - x) ^ (2 * m + 1) ≤ (1 - x) ^ (2 * b - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) (by push_cast; linarith only [m2])
    have k4 := mul_le_mul_of_nonneg_left (k2.trans k3) (by linarith only [t0] : 0 ≤ (if b < 2 then 785 / 1000 else 1 / 4) * (26 : ℝ))
    linarith only [t', k1, k4]
  · have xa : 0 ≤ x * a := by positivity
    have bx : b * x ≤ 3075 / 1024 := by linarith only [hr, xa, h0]
    have x2 : x ≤ 11 / 100 := by linarith only [hr, mul_le_mul_of_nonneg_left h h0.le, xa]
    have k1 : |cb b 26| * x ^ 26 ≤ (3075 / 1024) ^ 26 / (Nat.factorial 26 : ℕ) := by
      refine (mul_le_mul_of_nonneg_right (cb_big h 26 le_rfl) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) bx 26) (by positivity)
    have k2 : (10 / 203 : ℝ) ^ 2 ≤ (1 - x) ^ (2 * b - 1) := by
      have p := (pow_bd ha b0 h0 hx hr).2
      rw [Real.rpow_neg y0.le, inv_le_comm₀ (Real.rpow_pos_of_pos y0 b) (by norm_num)] at p
      have q := pow_le_pow_left₀ (by norm_num) p 2
      have e : ((1 - x) ^ b) ^ 2 = (1 - x) ^ (2 * b) := by
        rw [mul_comm 2 b, Real.rpow_mul y0.le, Real.rpow_two]
      rw [e] at q
      have r : (1 - x) ^ (2 * b) ≤ (1 - x) ^ (2 * b - 1) := Real.rpow_le_rpow_of_exponent_ge y0 (by linarith only [h0]) (by linarith only)
      norm_num at q ⊢; linarith only [q, r]
    rw [ite_eq_right (by linarith only [h])]
    have k3 : (3075 / 1024 : ℝ) ^ 26 / (Nat.factorial 26 : ℕ) * 2 ^ 32 ≤ 1 / 4 * 26 * (10 / 203) ^ 2 := by
      rw [show Nat.factorial 26 = 403291461126605635584000000 by decide +kernel]; norm_num
    linarith only [k1, k2, k3]

/-- The truncation, in proportion. -/
theorem ser_rel (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    |jr a b x - a * ib a b x 26| ≤ a * (64 / 100 / 2 ^ 29) * jr a b x ∧
      (1 ≤ b → |jr a b x - a * ib a b x 26| ≤ a * ((if b < 2 then 785 / 1000 else 1 / 4) / 2 ^ 32) * jr a b x) := by
  have h1 : x < 1 := by linarith only [hx]
  have y0 : 0 < 1 - x := by linarith only [h1]
  have T0 := tT_pos ha hb h0
  have k : ∀ M : ℝ, (∀ t ∈ Ioo 0 x, (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ M) → 0 ≤ M →
      |jr a b x - a * ib a b x 26| ≤ a * (|cb b 26| * x ^ 26 * M / 26) := fun M hM M0 => by
    have s := ser_near ha hb h0 h1 (n := 26) (by norm_num) hM
    have e : jr a b x - a * ib a b x 26 = (betainc a b x - tT a b x * (a * ib a b x 26)) / tT a b x := by unfold jr; field_simp
    rw [e, abs_div, abs_of_pos T0, div_le_iff₀ T0]
    refine s.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha.le) T0.le
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by push_cast; linarith only [ha])
  have c0 : (0 : ℝ) ≤ if b < 2 then 785 / 1000 else 1 / 4 := by split_ifs <;> norm_num
  have c1 : (if b < 2 then 785 / 1000 else 1 / 4 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  have big : 1 ≤ b → |jr a b x - a * ib a b x 26| ≤ a * ((if b < 2 then 785 / 1000 else 1 / 4) / 2 ^ 32) * jr a b x := fun b1 => by
    refine (k ((1 - x) ^ (-b)) (fun t ht => ?_) (Real.rpow_nonneg y0.le _)).trans ?_
    · have t1 : 0 ≤ 1 - t := by linarith only [ht.2, h1]
      exact mul_le_of_le_one_left (Real.rpow_nonneg y0.le _) (Real.rpow_le_one t1 (by linarith only [ht.1]) (by linarith only [b1]))
    · rw [mul_assoc a]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left (jr_ge1 ha b1 h0 h1) (by positivity))) ha.le
      have l := mul_le_mul_of_nonneg_right (big_le ha b1 h0 hx hr) (Real.rpow_nonneg y0.le (-b))
      have e : (1 - x) ^ (2 * b - 1) * (1 - x) ^ (-b) = (1 - x) ^ (b - 1) := by rw [← Real.rpow_add y0]; congr 1; ring
      rw [mul_assoc (_ * 26 : ℝ), e] at l
      rw [div_le_iff₀ (by norm_num)]
      split_ifs at l ⊢ <;> norm_num at l ⊢ <;> linarith only [l]
  refine ⟨?_, big⟩
  have J0 : 0 < jr a b x := lt_of_lt_of_le (by norm_num) (jr_bd ha hb h0 hx hr).1
  rcases le_or_gt 1 b with b1 | b1
  · exact (big b1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num; linarith only [c1]) ha.le) J0.le)
  · refine (k (2048 / 1023) (fun t ht => ?_) (by norm_num)).trans ?_
    · have t1 : 1 - x ≤ 1 - t := by linarith only [ht.2]
      calc (1 - t) ^ (b - 1) * (1 - x) ^ (-b) ≤ (1 - x) ^ (b - 1) * (1 - x) ^ (-b) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos y0 t1 (by linarith only [b1])) (Real.rpow_nonneg y0.le _)
        _ = (1 - x)⁻¹ := by rw [← Real.rpow_add y0, ← Real.rpow_neg_one]; congr 1; ring
        _ ≤ 2048 / 1023 := by rw [inv_le_comm₀ y0 (by norm_num)]; norm_num; linarith only [hx]
    · have k2 : |cb b 26| * x ^ 26 ≤ 1 * (1025 / 2048) ^ 26 :=
        mul_le_mul (cb_one hb b1.le 26) (pow_le_pow_left₀ h0.le hx 26) (by positivity) one_pos.le
      rw [mul_assoc a]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      have k3 : (1 : ℝ) * (1025 / 2048) ^ 26 * (2048 / 1023) / 26 ≤ 64 / 100 / 2 ^ 29 := by norm_num
      have k4 := mul_le_mul_of_nonneg_left (jr_ge2 ha hb b1.le h0 h1) (by norm_num : (0 : ℝ) ≤ 64 / 100 / 2 ^ 29)
      linarith only [k2, k3, k4]

/-- **The series**, its logarithm over `a`. -/
theorem ser_log (ha : 0 < a) (ha2 : a ≤ 2) (hb : 0 < b) (h0 : 0 < x) (hx : x ≤ 1025 / 2048) (hr : x * (a + b + 2) ≤ 3075 / 1024) :
    0 < a * ib a b x 26 ∧ |Real.log (a * ib a b x 26) - Real.log (jr a b x)| ≤ a * (65 / 100 / 2 ^ 29) ∧
      (1 ≤ b → |Real.log (a * ib a b x 26) - Real.log (jr a b x)| ≤ a * ((if b < 2 then 787 / 1000 else 26 / 100) / 2 ^ 32)) := by
  have J0 : 0 < jr a b x := lt_of_lt_of_le (by norm_num) (jr_bd ha hb h0 hx hr).1
  obtain ⟨k1, k2⟩ := ser_rel ha hb h0 hx hr
  set J := jr a b x
  set G := a * ib a b x 26
  -- `|G - J| ≤ δ J` gives `|log G - log J| ≤ 1.01 δ`
  have key : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 1000 → |J - G| ≤ δ * J → 0 < G ∧ |Real.log G - Real.log J| ≤ 1002 / 1000 * δ := fun δ d0 d1 h => by
    obtain ⟨g1, g2⟩ := abs_le.1 h
    have dJ := mul_le_mul_of_nonneg_right d1 J0.le
    have dd := mul_nonneg d0 J0.le
    have G0 : 0 < G := by linarith only [g2, dJ, J0]
    refine ⟨G0, ?_⟩
    have l1 := Real.log_le_sub_one_of_pos (div_pos G0 J0)
    have l2 := Real.log_le_sub_one_of_pos (div_pos J0 G0)
    rw [Real.log_div G0.ne' J0.ne'] at l1
    rw [Real.log_div J0.ne' G0.ne'] at l2
    have r1 : G / J ≤ 1 + δ := by rw [div_le_iff₀ J0]; linarith only [g1]
    have r2 : J / G ≤ 1 + 1002 / 1000 * δ := by
      rw [div_le_iff₀ G0]
      have := mul_le_mul_of_nonneg_left (by linarith only [g2, dJ] : 999 / 1000 * J ≤ G) d0
      linarith only [this, g2, dd]
    rw [abs_le]; constructor <;> linarith only [l1, l2, r1, r2, d0]
  obtain ⟨G0, l1⟩ := key _ (by positivity) (by norm_num; linarith only [ha2]) k1
  refine ⟨G0, l1.trans (by norm_num; linarith only [ha]), fun b1 => ?_⟩
  refine (key _ ?_ ?_ (k2 b1)).2.trans ?_ <;> split_ifs <;> norm_num <;> linarith only [ha, ha2]
end

end Mathri.Special.BetaincInv
