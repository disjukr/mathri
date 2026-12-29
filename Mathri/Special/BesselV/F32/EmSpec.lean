/-
`emF` is `-Φ = (e^(2μL) - 1)/(2μ)`, for `L ≤ 0` with a computed value (`em_ok`).
-/
module

public import Mathri.Special.BesselV.F32.EmReal
public import Mathri.Special.BesselV.F32.Fn
import Mathri.Special.BesselV.F32.ExSpec
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem big : (2 : ℝ) ^ 900 ≤ 2 ^ (1023 : ℤ) := by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact p2_le (by norm_num)
private theorem eta' : η ≤ 1 / 2 ^ 1000 := by
  rw [show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]; exact i2_le (by norm_num)

theorem mulA {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 900) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 1000 := by
  have f := mul_fin fa fb (h.trans big)
  have e := roundAt_err (val a * val b)
  rw [← mul_val f, u_eq] at e
  exact ⟨f, e.trans (by have := eta'; norm_num at this ⊢)⟩

private theorem k1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem kh : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

theorem mulE {a A b B α β δ K : ℝ} (ha : |a - A| ≤ α * |A| + δ) (hb : |b - B| ≤ β * |B| + δ) (α0 : 0 ≤ α) (α1 : α ≤ 1 / 1000)
    (β1 : β ≤ 1 / 1000) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 100) (hA : |A| ≤ K) (hB : |B| ≤ K) (K1 : 1 ≤ K) :
    |a * b - A * B| ≤ (α + β + α * β) * (|A| * |B|) + 4 * K * δ := by
  have t := abs_add_le ((a - A) * b) (A * (b - B))
  rw [show (a - A) * b + A * (b - B) = a * b - A * B by ring, abs_mul, abs_mul] at t
  have a0 := abs_nonneg A
  have b0 := abs_nonneg B
  have h1 : |b| ≤ (1 + β) * |B| + δ := by have := abs_sub_abs_le_abs_sub b B; linarith only [this, hb]
  have h2 := mul_le_mul ha h1 (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hb a0
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul α1 hA a0 (by norm_num)) δ0
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [β1] : 1 + β ≤ 1001 / 1000) hB b0 (by norm_num)) δ0
  have h6 := mul_le_mul_of_nonneg_right hA δ0
  have h7 := mul_le_mul_of_nonneg_right δ1 δ0
  have h8 := mul_le_mul_of_nonneg_right K1 δ0
  linarith only [t, h2, h3, h4, h5, h6, h7, h8, δ0]

/-- The products and the sum, with the rounding errors. -/
private theorem round_sum {s r q i i0 d p1 p2 p3 : ℝ} (hd : |d - (s - 1)| ≤ 1 / 2 ^ 53 * |s - 1| + 1 / 2 ^ 1000)
    (hi : |i - i0| ≤ 101 / 100 / 2 ^ 53 * |i0|) (h1 : |p1 - s * q| ≤ 1 / 2 ^ 53 * |s * q| + 1 / 2 ^ 1000)
    (h2 : |p2 - r * i| ≤ 1 / 2 ^ 53 * |r * i| + 1 / 2 ^ 1000) (h3 : |p3 - p1 * p2| ≤ 1 / 2 ^ 53 * |p1 * p2| + 1 / 2 ^ 1000)
    (b1 : |i0| ≤ 2 ^ 201) (b2 : |s * q| ≤ 2 ^ 160) (b3 : |r| ≤ 1) (b4 : |s - 1| ≤ 2 ^ 160) :
    |d * i - (s - 1) * i0| ≤ 21 / 10 / 2 ^ 53 * (|s - 1| * |i0|) + 1 / 2 ^ 700 ∧
      |p3 - s * q * (r * i0)| ≤ 42 / 10 / 2 ^ 53 * (|s * q| * (|r| * |i0|)) + 1 / 2 ^ 700 := by
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 799 / 2 ^ 201 := by rw [div_div, ← pow_add]
  have n0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have n2 : (4 : ℝ) * 2 ^ 201 * (1 / 2 ^ 1000) = 4 * (1 / 2 ^ 799) := by
    rw [show (2 : ℝ) ^ 1000 = 2 ^ 799 * 2 ^ 201 by rw [← pow_add]]; field_simp
  have n3 : (1 : ℝ) / 2 ^ 799 ≤ 1 / 1024 * (1 / 2 ^ 700) := by
    rw [show (1 : ℝ) / 1024 * (1 / 2 ^ 700) = 1 / 2 ^ 710 by rw [show 710 = 10 + 700 by rfl, pow_add]; norm_num]; exact i2_le (by norm_num)
  have n4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 799 := i2_le (by norm_num)
  have n5 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := (i2_le (by norm_num : 10 ≤ 1000)).trans (by norm_num)
  have K1 : (1 : ℝ) ≤ 2 ^ 201 := one_le_pow₀ (by norm_num)
  have K2 : (2 : ℝ) ^ 160 ≤ 2 ^ 201 := p2_le (by norm_num)
  constructor
  · have := mulE hd (hi.trans (le_add_of_nonneg_right n0.le)) (by norm_num) (by norm_num) (by norm_num) n0.le n5 (b4.trans K2) b1 K1
    rw [n2] at this
    refine this.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) ?_)
    linarith only [n3, n0]
  · have e1 : |r * i - r * i0| ≤ 101 / 100 / 2 ^ 53 * |r * i0| := by
      rw [← mul_sub, abs_mul, abs_mul]; linarith only [mul_le_mul_of_nonneg_left hi (abs_nonneg r)]
    have e2 : |p2 - r * i0| ≤ 202 / 100 / 2 ^ 53 * |r * i0| + 1 / 2 ^ 1000 := by
      have t := abs_sub_le p2 (r * i) (r * i0)
      have a := abs_sub_abs_le_abs_sub (r * i) (r * i0)
      linarith only [t, a, e1, h2, abs_nonneg (r * i0)]
    have b5 : |r * i0| ≤ 2 ^ 201 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) b3).trans b1
    have := mulE h1 e2 (by norm_num) (by norm_num) (by norm_num) n0.le n5 (b2.trans K2) b5 K1
    rw [n2] at this
    have t := abs_sub_le p3 (p1 * p2) (s * q * (r * i0))
    have a := abs_sub_abs_le_abs_sub (p1 * p2) (s * q * (r * i0))
    rw [abs_mul (s * q)] at a
    rw [← abs_mul r]
    have M : 0 ≤ |s * q| * |r * i0| := by positivity
    generalize |s * q| * |r * i0| = M' at *
    linarith only [t, a, h3, this, n3, n4, M]

/-- **`emF`.** -/
theorem em_ok (fma : Bool) {mu l : Binary64} (fm : Fin64 mu) (fl : Fin64 l) {L : ℝ} (h0 : 1 / 2 ^ 200 ≤ |val mu|) (h1 : |val mu| ≤ 1 / 2)
    (L0 : L ≤ 0) (L1 : -105 ≤ L) (hl : |val l - L| ≤ 110 / 2 ^ 53) :
    Fin64 (emF fma mu l) ∧ |val (emF fma mu l) + Phe (2 * val mu) L| ≤ 1 / 2 ^ 37 * Phe (2 * val mu) L + 1 / 2 ^ 43 := by
  have i199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  have i700 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 60 := i2_le (by norm_num)
  obtain ⟨f2, v2⟩ : Fin64 (mu + mu) ∧ val (mu + mu) = 2 * val mu := by
    have f := add_fin fm fm (by rw [← two_mul, abs_mul, abs_two]; exact (by linarith only [h1] : 2 * |val mu| ≤ 1).trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)))
    exact ⟨f, by rw [add_val f, ← two_mul, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fm))]⟩
  have am : |2 * val mu| = 2 * |val mu| := by rw [abs_mul]; norm_num
  have m1 : |2 * val mu| ≤ 1 := by rw [am]; linarith only [h1]
  have m2 : 1 / 2 ^ 199 ≤ |2 * val mu| := by
    rw [am, show (1 : ℝ) / 2 ^ 199 = 2 * (1 / 2 ^ 200) by rw [show (2 : ℝ) ^ 200 = 2 * 2 ^ 199 by rw [← pow_succ']]; field_simp]
    linarith only [h0]
  set m := 2 * val mu
  have a0 : 0 < |m| := lt_of_lt_of_le (by positivity) m2
  have m0 : m ≠ 0 := abs_pos.1 a0
  have mu0 : val mu ≠ 0 := fun h => m0 (by simp only [m, h, mul_zero])
  have l1 : |val l| ≤ 106 := abs_le.2 ⟨by linarith only [(abs_le.1 hl).1, L1], by linarith only [(abs_le.1 hl).2, L0]⟩
  -- `z`
  have b1 : |val (mu + mu) * val l| ≤ 106 := by rw [v2, abs_mul]; linarith only [mul_le_mul m1 l1 (abs_nonneg _) zero_le_one]
  obtain ⟨fz, ez⟩ := mulA f2 fl (b1.trans (le_trans (by norm_num) (p2_le (m := 7) (by norm_num))))
  rw [v2] at ez
  have hZ : |val ((mu + mu) * l) - m * L| ≤ |m| * (220 / 2 ^ 53) := by
    have t := abs_sub_le (val ((mu + mu) * l)) (m * val l) (m * L)
    rw [← mul_sub, abs_mul m] at t
    rw [abs_mul m] at ez
    have a := mul_le_mul_of_nonneg_left hl a0.le
    have b := mul_le_mul_of_nonneg_left l1 a0.le
    have c : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 199) := by rw [div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
    linarith only [t, a, b, c, ez, m2]
  set z := (mu + mu) * l
  have Z1 : |val z| ≤ 107 := by
    have t := abs_sub_abs_le_abs_sub (val z) (m * L)
    have : |m * L| ≤ 105 := by
      rw [abs_mul, abs_of_nonpos L0]; linarith only [mul_le_mul m1 (by linarith only [L1] : -L ≤ 105) (by linarith only [L0]) zero_le_one]
    linarith only [t, this, hZ, m1]
  obtain ⟨fs, fr, r1, s0, hs, hc⟩ := exS_ok fz (Z1.trans (by norm_num))
  obtain ⟨fq, q1, hq⟩ := exQ_ok fma fr r1
  obtain ⟨R1, R2⟩ := em_real m0 m1 L0 hZ s0 r1 hs hc q1 hq
  have P0 := phe_nonneg m0 L0
  -- sizes
  have s1 : val (exS z) ≤ 2 ^ 158 := by
    have e1 : Real.exp (val z) ≤ 2 ^ 156 := by
      refine (Real.exp_le_exp.2 ((le_abs_self _).trans Z1)).trans ?_
      have : Real.exp 107 = Real.exp 1 ^ 107 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (272 / 100 : ℝ))) 107).trans (by norm_num)
    have r2 := Real.add_one_le_exp (val (exR z))
    have := mul_le_mul_of_nonneg_left (by linarith only [r2, (abs_le.1 r1).1] : 1 / 2 ≤ Real.exp (val (exR z))) s0.le
    have e2 := (abs_le.1 hs).2
    have : (2 : ℝ) ^ 158 = 4 * 2 ^ 156 := by rw [show 158 = 2 + 156 by rfl, pow_add]; norm_num
    linarith
  obtain ⟨fh, vh⟩ := kh
  obtain ⟨fo, vo⟩ := k1
  have hm : val (f64w 0x3fe0000000000000) / val mu = m⁻¹ := by rw [vh]; simp only [m]; field_simp
  have aI : |m⁻¹| ≤ 2 ^ 201 ∧ 1 / 2 ≤ |m⁻¹| := by
    rw [abs_inv]
    constructor
    · refine (inv_le_comm₀ a0 (by positivity)).2 (le_trans ?_ m2)
      rw [← one_div]; exact i2_le (by norm_num)
    · refine (le_inv_comm₀ (by norm_num) a0).2 (m1.trans (by norm_num))
  obtain ⟨fi, ei⟩ := rl_div fh fm (Rl.refl _) (Rl.refl _) le_rfl le_rfl (by norm_num) (by norm_num) mu0 (by
    rw [hm]; exact .inr ⟨(i2_le (by norm_num : 1 ≤ 990)).trans (by linarith only [aI.2]), aI.1.trans (p2_le (by norm_num))⟩)
  rw [hm, Rl, show (0 + 0 + 101 / 100 : ℝ) = 101 / 100 by norm_num] at ei
  set i := f64w 0x3fe0000000000000 / mu
  set s := exS z
  set r := exR z
  set q := exQ fma r
  have aq : |val s * val q| ≤ 2 ^ 160 := by
    rw [abs_mul, abs_of_pos s0]
    have := mul_le_mul s1 q1 (abs_nonneg _) (by positivity)
    have : (2 : ℝ) ^ 160 = 4 * 2 ^ 158 := by rw [show 160 = 2 + 158 by rfl, pow_add]; norm_num
    have : (0 : ℝ) < 2 ^ 158 := by positivity
    linarith
  have as : |val s - 1| ≤ 2 ^ 159 := by
    have h1 : (1 : ℝ) ≤ 2 ^ 158 := one_le_pow₀ (by norm_num)
    have : (2 : ℝ) ^ 159 = 2 * 2 ^ 158 := by rw [show 159 = 1 + 158 by rfl, pow_add]; norm_num
    exact abs_le.2 ⟨by linarith only [s0, this, h1], by linarith only [s1, this, h1]⟩
  have fd := sub_fin fs fo (by rw [vo]; exact as.trans ((p2_le (by norm_num)).trans big))
  have ed := roundAt_err (val s - val (f64w 0x3ff0000000000000))
  rw [← sub_val fd, vo, u_eq] at ed
  have ed' : |val (s - f64w 0x3ff0000000000000) - (val s - 1)| ≤ 1 / 2 ^ 53 * |val s - 1| + 1 / 2 ^ 1000 := by
    have := eta'; norm_num at ed this ⊢; linarith only [ed, this]
  have ai : |val i| ≤ 2 ^ 202 := by
    have t := abs_sub_abs_le_abs_sub (val i) m⁻¹
    have : (2 : ℝ) ^ 202 = 2 * 2 ^ 201 := by rw [show 202 = 1 + 201 by rfl, pow_add]; norm_num
    linarith only [t, ei, aI.1, this, abs_nonneg m⁻¹]
  obtain ⟨g1, h1⟩ := mulA fs fq (aq.trans (p2_le (by norm_num)))
  have ar : |val r * val i| ≤ 2 ^ 202 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (r1.trans (by norm_num))).trans ai
  obtain ⟨g2, h2⟩ := mulA fr fi (ar.trans (p2_le (by norm_num)))
  have i1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := (i2_le (by norm_num : 0 ≤ 1000)).trans (by norm_num)
  have o1 : (1 : ℝ) ≤ 2 ^ 160 := one_le_pow₀ (by norm_num)
  have o2 : (1 : ℝ) ≤ 2 ^ 202 := one_le_pow₀ (by norm_num)
  have p1 : |val (s * q)| ≤ 2 ^ 162 := by
    have t := abs_sub_abs_le_abs_sub (val (s * q)) (val s * val q)
    have : (2 : ℝ) ^ 162 = 4 * 2 ^ 160 := by rw [show 162 = 2 + 160 by rfl, pow_add]; norm_num
    linarith only [t, h1, aq, this, i1000, o1]
  have p2 : |val (r * i)| ≤ 2 ^ 204 := by
    have t := abs_sub_abs_le_abs_sub (val (r * i)) (val r * val i)
    have : (2 : ℝ) ^ 204 = 4 * 2 ^ 202 := by rw [show 204 = 2 + 202 by rfl, pow_add]; norm_num
    linarith only [t, h2, ar, this, i1000, o2]
  obtain ⟨g3, h3⟩ := mulA g1 g2 (by
    rw [abs_mul]; refine (mul_le_mul p1 p2 (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact p2_le (by norm_num))
  obtain ⟨T1, T2⟩ := round_sum ed' ei h1 h2 h3 aI.1 aq (r1.trans (by norm_num)) (as.trans (p2_le (by norm_num)))
  have eS : |val s - 1| * |m⁻¹| + |val s * val q| * (|val r| * |m⁻¹|) ≤ 400 * Phe m L + 1 := by
    have e5 : |val s * val q| = val s * |val q| := by rw [abs_mul, abs_of_pos s0]
    rw [abs_inv, e5]; linarith only [R2]
  have S0 : 0 ≤ |val s - 1| * |m⁻¹| := by positivity
  have Q0 : 0 ≤ |val s * val q| * (|val r| * |m⁻¹|) := by positivity
  have aS : |(val s - 1) * m⁻¹| = |val s - 1| * |m⁻¹| := abs_mul _ _
  have aQ : |val s * val q * (val r * m⁻¹)| = |val s * val q| * (|val r| * |m⁻¹|) := by rw [abs_mul, abs_mul (val r)]
  have u1 := abs_sub_abs_le_abs_sub (val (s - f64w 0x3ff0000000000000) * val i) ((val s - 1) * m⁻¹)
  have u2 := abs_sub_abs_le_abs_sub (val (s * q * (r * i))) (val s * val q * (val r * m⁻¹))
  rw [aS] at u1
  rw [aQ] at u2
  have S1 := mul_le_mul as aI.1 (abs_nonneg _) (by positivity)
  have Q1 := mul_le_mul aq (mul_le_mul (r1.trans (by norm_num : (11 : ℝ) / 1000 ≤ 1)) aI.1 (abs_nonneg _) zero_le_one) (by positivity) (by positivity)
  rw [← pow_add] at S1
  rw [one_mul, ← pow_add] at Q1
  generalize |val s - 1| * |m⁻¹| = S at *
  generalize |val s * val q| * (|val r| * |m⁻¹|) = Q at *
  have c1 : (2 : ℝ) ^ (159 + 201) ≤ 2 ^ 898 := p2_le (by norm_num)
  have c2 : (2 : ℝ) ^ (160 + 201) ≤ 2 ^ 898 := p2_le (by norm_num)
  have c3 : (2 : ℝ) ^ 900 = 4 * 2 ^ 898 := by rw [show 900 = 2 + 898 by rfl, pow_add]; norm_num
  have c4 : (1 : ℝ) ≤ 2 ^ 898 := one_le_pow₀ (by norm_num)
  obtain ⟨f, e⟩ := mas_ok fma fd fi g3 (by linarith only [u1, T1, S0, S1, c1, c3, c4, i700]) (by linarith only [u2, T2, Q0, Q1, c2, c3, c4, i700])
  refine ⟨f, ?_⟩
  change |val (maM .nearest fma (s - f64w 0x3ff0000000000000) i (s * q * (r * i))) + Phe m L| ≤ _
  set v := val (maM .nearest fma (s - f64w 0x3ff0000000000000) i (s * q * (r * i)))
  generalize val (s - f64w 0x3ff0000000000000) * val i = X at *
  generalize val (s * q * (r * i)) = Y at *
  have w1 := abs_add_le X Y
  have w2 := abs_add_three (v - (X + Y)) ((X - (val s - 1) * m⁻¹) + (Y - val s * val q * (val r * m⁻¹)))
    ((val s - 1) * m⁻¹ + val s * val q * (val r * m⁻¹) + Phe m L)
  rw [show v - (X + Y) + ((X - (val s - 1) * m⁻¹) + (Y - val s * val q * (val r * m⁻¹))) +
    ((val s - 1) * m⁻¹ + val s * val q * (val r * m⁻¹) + Phe m L) = v + Phe m L by ring] at w2
  have w3 := abs_add_le (X - (val s - 1) * m⁻¹) (Y - val s * val q * (val r * m⁻¹))
  linarith only [w1, w2, w3, e, u1, u2, T1, T2, S0, Q0, eS, R1, P0, i199, i700]

end Mathri.Special.BesselV.F32
