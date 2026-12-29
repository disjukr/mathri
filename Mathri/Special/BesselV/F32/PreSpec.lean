/-
The errors of `h`, `R`, `1/R`, `1/(1 + R)` (relative, `Rl`) and of `E = R - a·log((h + R)/x)`, whose terms cancel (`eV_ok`): at most
`(5.06·R + 2.19·a + 3.04·|E|)/2^53`.
-/
module

public import Mathri.Special.BesselV.F32.Fn
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.Special.BesselV.Pre
import Mathri.Special.BesselV.F32.LnSpec
import Mathri.F64.Err
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the programs have of `a = |v|` and `x`. -/
structure Ar (a x : Binary64) : Prop where
  fa : Fin64 a
  fx : Fin64 x
  a0 : 0 ≤ val a
  a1 : val a ≤ 2 ^ 128
  x0 : 1 / 2 ^ 149 ≤ val x
  x1 : val x ≤ 2 ^ 128

theorem Ar.xp {a x : Binary64} (h : Ar a x) : 0 < val x := lt_of_lt_of_le (by positivity) h.x0

/-! ## A sum of products -/

theorem p2_le {m n : ℕ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
theorem i2_le {m n : ℕ} (h : m ≤ n) : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ m := one_div_le_one_div_of_le (by positivity) (p2_le h)

theorem mid_of {V : ℝ} {m n : ℕ} (h0 : 1 / 2 ^ m ≤ V) (h1 : V ≤ 2 ^ n) (hm : m ≤ 990) (hn : n ≤ 1000) : Mid V := by
  have p : 0 < V := lt_of_lt_of_le (by positivity) h0
  exact .inr ⟨by rw [abs_of_pos p]; exact (i2_le hm).trans h0, by rw [abs_of_pos p]; exact h1.trans (p2_le hn)⟩

/-- `x² + c`. -/
theorem xx_ok (fma : Bool) {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) (x0 : 1 / 2 ^ 149 ≤ val x) (x1 : val x ≤ 2 ^ 128) {C k : ℝ}
    (hc : Rl (val c) C k) (k0 : 101 / 100 ≤ k) (k1 : k ≤ 400) (C0 : 1 / 2 ^ 20 ≤ C) (C1 : C ≤ 2 ^ 300) :
    Fin64 (maM .nearest fma x x c) ∧ Rl (val (maM .nearest fma x x c)) (val x ^ 2 + C) (k + 101 / 100) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have q0 : 1 / 2 ^ 298 ≤ val x ^ 2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) x0 2)
    rw [div_pow, one_pow, ← pow_mul]
  have q1 : val x ^ 2 ≤ 2 ^ 256 := (pow_le_pow_left₀ xp.le x1 2).trans (le_of_eq (by rw [← pow_mul]))
  have C0' : 0 ≤ C := le_trans (by positivity) C0
  have mS : Mid (val x ^ 2 + C) := by
    refine mid_of (m := 20) (n := 301) (by linarith only [C0, sq_nonneg (val x)]) ?_ (by norm_num) (by norm_num)
    have := p2_le (m := 256) (n := 300) (by norm_num)
    rw [pow_succ]; linarith only [this, q1, C1]
  cases fma with
  | false =>
    obtain ⟨f1, h1⟩ := rl_mul fx fx (Rl.refl _) (Rl.refl _) le_rfl (by norm_num) (by norm_num)
      (by rw [← sq]; exact mid_of q0 q1 (by norm_num) (by norm_num))
    rw [← sq] at h1
    exact rl_add f1 fc (h1.mono (by linarith only [k0])) hc (k1.trans (by norm_num)) (sq_nonneg _) C0' mS
  | true =>
    have h : Rl (val x * val x + val c) (val x ^ 2 + C) k := by
      rw [Rl] at hc ⊢
      rw [show val x * val x + val c - (val x ^ 2 + C) = val c - C by ring]
      refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_of_nonneg C0', abs_of_nonneg (by positivity)]; linarith only [sq_nonneg (val x)]
    obtain ⟨s1, s2⟩ := h.size (k1.trans (by norm_num))
    have sp : 0 < val x ^ 2 + C := by positivity
    rw [abs_of_pos sp] at s1 s2
    have big : |val x * val x + val c| ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
      have := p2_le (m := 256) (n := 300) (by norm_num)
      exact s2.trans ((by rw [pow_succ, pow_succ]; linarith only [this, q1, C1] : 2 * (val x ^ 2 + C) ≤ 2 ^ 302).trans (p2_le (by norm_num)))
    have f := fma_fin fx fx fc big
    refine ⟨f, ?_⟩
    change Rl (val (ExecFloat.Binary.fma x x c)) _ _
    rw [fma_val f]
    refine ((rl_rn (.inr ?_)).trans h (by norm_num) (by norm_num) (k1.trans (by norm_num))).mono (by linarith only [])
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 21 := i2_le (by norm_num)
    linarith only [s1, this, C0, sq_nonneg (val x)]

/-- `a·b + c` with an error relative to the result and, without FMA, to the product. -/
theorem mas_ok (fma : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) (h1 : |val a * val b| ≤ 2 ^ 900) (h2 : |val c| ≤ 2 ^ 900) :
    Fin64 (maM .nearest fma a b c) ∧ |val (maM .nearest fma a b c) - (val a * val b + val c)| ≤
      1001 / 1000 / 2 ^ 53 * (|val a * val b| + |val a * val b + val c|) + 1 / 2 ^ 199 := by
  have e9 : (4 : ℝ) * 2 ^ 900 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact p2_le (by norm_num)
  have η0 : η ≤ 1 / 2 ^ 201 := by
    rw [show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]; exact i2_le (by norm_num)
  have n1 := abs_nonneg (val a * val b)
  have n2 := abs_nonneg (val a * val b + val c)
  have t := abs_add_le (val a * val b) (val c)
  cases fma with
  | true =>
    have f := fma_fin fa fb fc (by linarith only [t, h1, h2, e9, n1])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val f]
    refine (roundAt_err _).trans ?_
    rw [u_eq]; linarith only [η0, n1, n2]
  | false =>
    have o1 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
    have f1 := mul_fin fa fb (by linarith only [h1, e9, n1])
    have r1 := roundAt_err (val a * val b)
    rw [← mul_val f1, u_eq] at r1
    have t1 := abs_add_le (val (a * b) - val a * val b) (val a * val b + val c)
    rw [show val (a * b) - val a * val b + (val a * val b + val c) = val (a * b) + val c by ring] at t1
    have f2 := add_fin f1 fc (by linarith only [t1, r1, η0, t, h1, h2, e9, n1, o1])
    refine ⟨f2, ?_⟩
    change |val (a * b + c) - _| ≤ _
    have r2 := roundAt_err (val (a * b) + val c)
    rw [← add_val f2, u_eq] at r2
    have t2 := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at t2
    linarith only [t2, r1, r2, t1, η0, n1, n2]

/-! ## `h` and `R` -/

private theorem ch : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem c1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

variable {a x : Binary64}

theorem hV_ok (h : Ar a x) : Fin64 (hV a) ∧ Rl (val (hV a)) (val a + 1 / 2) (101 / 100) := by
  have := h.a0
  have r := rl_add h.fa ch.1 (Rl.refl _) (by rw [ch.2]; exact Rl.refl _) (by norm_num) h.a0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (mid_of (m := 1) (n := 129) (by linarith only [this]) (by linarith only [h.a1]) (by norm_num) (by norm_num))
  exact ⟨r.1, r.2.mono (by norm_num)⟩

theorem aR_bd (h : Ar a x) : 1 / 2 ≤ aR (val a) (val x) ∧ aR (val a) (val x) ≤ 2 ^ 129 := by
  have a0 := h.a0
  have x0 := h.xp
  have b := b_lt_aR (val a) x0
  refine ⟨by linarith only [a0, b], Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have p1 := pow_le_pow_left₀ x0.le h.x1 2
  have p2 := pow_le_pow_left₀ (by linarith only [a0] : 0 ≤ val a + 1 / 2) (add_le_add_left h.a1 (1 / 2)) 2
  linarith only [p1, p2]

theorem rV_ok (fma : Bool) (h : Ar a x) : Fin64 (rV fma a x) ∧ Rl (val (rV fma a x)) (aR (val a) (val x)) (304 / 100) := by
  obtain ⟨fh, eh⟩ := hV_ok h
  have a0 := h.a0
  have H1 : 1 / 2 ≤ val a + 1 / 2 := by linarith only [a0]
  have H2 : val a + 1 / 2 ≤ 2 ^ 129 := by linarith only [h.a1]
  have m1 : (1 : ℝ) / 2 ^ 2 ≤ (val a + 1 / 2) * (val a + 1 / 2) := by
    refine le_trans (by norm_num) (mul_le_mul H1 H1 (by norm_num) (by linarith only [a0]))
  have m2 : (val a + 1 / 2) * (val a + 1 / 2) ≤ 2 ^ 258 := (mul_le_mul H2 H2 (by linarith only [a0]) (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  obtain ⟨f2, e2⟩ := rl_mul fh fh eh eh (by norm_num) (by norm_num) (by norm_num) (mid_of m1 m2 (by norm_num) (by norm_num))
  obtain ⟨f3, e3⟩ := xx_ok fma h.fx f2 h.x0 h.x1 e2 (by norm_num) (by norm_num) (le_trans (i2_le (by norm_num)) m1) (m2.trans (p2_le (by norm_num)))
  obtain ⟨b1, b2⟩ := aR_bd h
  rw [← sq] at e3
  obtain ⟨f4, e4⟩ := rl_sqrt f3 e3 (by norm_num) (by have := h.xp; positivity) (by
    change Mid (aR (val a) (val x)); exact mid_of (m := 1) (by linarith only [b1]) b2 (by norm_num) (by norm_num))
  exact ⟨f4, e4.mono (by norm_num)⟩

/-- `1/R` and `1/(1 + R)`. -/
theorem ws_ok (fma : Bool) (h : Ar a x) : (Fin64 (wV (rV fma a x)) ∧ Rl (val (wV (rV fma a x))) (1 / aR (val a) (val x)) 15) ∧
    Fin64 (sV (rV fma a x)) ∧ Rl (val (sV (rV fma a x))) (aS (val a) (val x)) 15 := by
  obtain ⟨fR, eR⟩ := rV_ok fma h
  obtain ⟨b1, b2⟩ := aR_bd h
  set R := aR (val a) (val x)
  have R0 : 0 < R := by linarith only [b1]
  obtain ⟨f1, e1⟩ := rl_add fR c1.1 eR ((by rw [c1.2]; exact Rl.refl _ : Rl _ 1 0).mono (by norm_num)) (by norm_num) R0.le zero_le_one
    (mid_of (m := 1) (n := 130) (by linarith only [R0]) (by linarith only [b2]) (by norm_num) (by norm_num))
  have R1 : 0 < R + 1 := by linarith only [R0]
  have m1 : (1 : ℝ) / 2 ^ 1 ≤ R * (R + 1) := by nlinarith only [b1]
  have m2 : R * (R + 1) ≤ 2 ^ 260 := by
    refine (mul_le_mul b2 (by linarith only [b2] : R + 1 ≤ 2 ^ 130) R1.le (by positivity)).trans ?_
    rw [← pow_add]; exact p2_le (by norm_num)
  obtain ⟨f2, e2⟩ := rl_mul fR f1 eR e1 (by norm_num) (by norm_num) (by norm_num) (mid_of m1 m2 (by norm_num) (by norm_num))
  have inv : ∀ {V : ℝ} {m n : ℕ}, 1 / 2 ^ m ≤ V → V ≤ 2 ^ n → m ≤ 1000 → n ≤ 990 → Mid (1 / V) := fun {V m n} v1 v2 hm hn => by
    have V0 : 0 < V := lt_of_lt_of_le (by positivity) v1
    refine mid_of (m := n) (n := m) (one_div_le_one_div_of_le V0 v2) ?_ hn hm
    have := one_div_le_one_div_of_le (by positivity) v1
    rwa [one_div_one_div] at this
  obtain ⟨f3, e3⟩ := rl_div c1.1 f2 (by rw [c1.2]; exact Rl.refl _ : Rl _ 1 0) e2 le_rfl (by norm_num) (by norm_num) (by norm_num)
    (mul_pos R0 R1).ne' (inv m1 m2 (by norm_num) (by norm_num))
  have w1 : 1 / (R * (R + 1)) * (R + 1) = 1 / R := by field_simp
  have s1 : 1 / (R * (R + 1)) * R = aS (val a) (val x) := by change _ = 1 / (1 + R); rw [add_comm 1 R]; field_simp
  obtain ⟨f4, e4⟩ := rl_mul f3 f1 e3 e1 (by norm_num) (by norm_num) (by norm_num) (by
    rw [w1]; exact inv (m := 1) (by linarith only [b1]) b2 (by norm_num) (by norm_num))
  obtain ⟨f5, e5⟩ := rl_mul f3 fR e3 eR (by norm_num) (by norm_num) (by norm_num) (by
    rw [s1, aS]; exact inv (m := 0) (n := 130) (by linarith only [R0]) (by linarith only [b2]) (by norm_num) (by norm_num))
  rw [w1] at e4
  rw [s1] at e5
  exact ⟨⟨f4, e4.mono (by norm_num)⟩, f5, e5.mono (by norm_num)⟩

/-! ## `E` -/

/-- The effect of the relative errors of `h` and `R` on `R - a·log(h + R)`. -/
private theorem log_step {a H R H' R' : ℝ} (a0 : 0 ≤ a) (h1 : H = a + 1 / 2) (h2 : H ≤ R) (e1 : |H' - H| ≤ 101 / 100 / 2 ^ 53 * H)
    (e2 : |R' - R| ≤ 304 / 100 / 2 ^ 53 * R) :
    0 < H' + R' ∧ |R' - a * Real.log (H' + R') - (R - a * Real.log (H + R))| ≤ (305 / 100 * R - a) / 2 ^ 53 := by
  have H0 : 0 < H := by linarith only [h1, a0]
  have R0 : 0 < R := H0.trans_le h2
  have N0 : 0 < H + R := add_pos H0 R0
  set δ := (H' + R' - (H + R)) / (H + R) with hδ
  have eN : H' + R' = (H + R) * (1 + δ) := by rw [hδ]; field_simp; ring
  have δ1 : |δ| ≤ 304 / 100 / 2 ^ 53 := by
    rw [hδ, abs_div, abs_of_pos N0, div_le_iff₀ N0, show H' + R' - (H + R) = H' - H + (R' - R) by ring]
    exact (abs_add_le _ _).trans (by linarith only [e1, e2, H0])
  obtain ⟨d1, d2⟩ := abs_le.1 δ1
  have p1 : 0 < 1 + δ := by linarith only [d1]
  refine ⟨by rw [eN]; exact mul_pos N0 p1, ?_⟩
  have l1 : |Real.log (1 + δ) - δ| ≤ 1 / 2 ^ 90 := by
    have := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; exact δ1.trans_lt (by norm_num)) 1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg, sub_neg_eq_add] at this
    rw [show -δ + Real.log (1 + δ) = Real.log (1 + δ) - δ by ring] at this
    refine this.trans ((div_le_iff₀ (by linarith only [δ1])).2 ?_)
    have : |δ| ^ (1 + 1) ≤ (304 / 100 / 2 ^ 53) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) δ1 2
    linarith only [this, δ1]
  rw [eN, Real.log_mul N0.ne' p1.ne']
  set θ := a / (H + R) with hθ
  have θ0 : 0 ≤ θ := div_nonneg a0 N0.le
  have θ1 : θ ≤ 1 := (div_le_one N0).2 (by linarith only [h1, R0])
  have hδ' : a * δ = θ * (H' - H) + θ * (R' - R) := by rw [hθ, hδ]; field_simp; ring
  have t := abs_add_three ((1 - θ) * (R' - R)) (-(θ * (H' - H))) (-(a * (Real.log (1 + δ) - δ)))
  rw [show (1 - θ) * (R' - R) + -(θ * (H' - H)) + -(a * (Real.log (1 + δ) - δ)) =
    R' - a * (Real.log (H + R) + Real.log (1 + δ)) - (R - a * Real.log (H + R)) by linear_combination hδ', abs_neg, abs_neg, abs_mul, abs_mul,
    abs_mul, abs_of_nonneg θ0, abs_of_nonneg (sub_nonneg.2 θ1), abs_of_nonneg a0] at t
  have m1 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 θ1)
  have m2 := mul_le_mul_of_nonneg_left e1 θ0
  have m3 := mul_le_mul_of_nonneg_left l1 a0
  -- `θ·R ≥ a/2` and `θ·H ≤ a/2`
  have k1 : θ * H + θ * R = a := by rw [hθ]; field_simp
  have k2 := mul_le_mul_of_nonneg_left h2 θ0
  linarith only [t, m1, m2, m3, k1, k2, h1, h2, a0]

theorem eV_ok (fma : Bool) (h : Ar a x) : Fin64 (eV fma a x (rV fma a x)) ∧
    |val (eV fma a x (rV fma a x)) - aE (val a) (val x)| ≤
      (506 / 100 * aR (val a) (val x) + 219 / 100 * val a + 304 / 100 * |aE (val a) (val x)|) / 2 ^ 53 := by
  obtain ⟨fh, eh⟩ := hV_ok h
  obtain ⟨fR, eR⟩ := rV_ok fma h
  obtain ⟨b1, b2⟩ := aR_bd h
  have a0 := h.a0
  have xp := h.xp
  have hHR := (b_lt_aR (val a) xp).le
  have hxR := x_le_aR (val a) (val x)
  have hE : aE (val a) (val x) = aR (val a) (val x) - val a * Real.log ((val a + 1 / 2 + aR (val a) (val x)) / val x) := rfl
  rw [hE]
  set R := aR (val a) (val x)
  set H := val a + 1 / 2 with hH
  have H0 : 0 < H := by linarith only [a0, hH]
  have R0 : 0 < R := by linarith only [b1]
  have ph := eh.pos H0 (by norm_num)
  have pR := eR.pos R0 (by norm_num)
  have h0 : 0 < val (hV a) := (mul_pos H0 (by norm_num)).trans_le ph.1
  have r0 : 0 < val (rV fma a x) := (mul_pos R0 (by norm_num)).trans_le pR.1
  rw [Rl, abs_of_pos H0] at eh
  rw [Rl, abs_of_pos R0] at eR
  obtain ⟨N0, s1⟩ := log_step a0 hH hHR eh eR
  have hr2 : val (rV fma a x) ≤ 2 ^ 130 := by linarith only [pR.2, b2]
  have hh2 : val (hV a) ≤ 2 ^ 130 := by linarith only [ph.2, b2, hHR]
  have hr1 : 1 / 4 ≤ val (rV fma a x) := by linarith only [pR.1, b1]
  have hrx : val x / 2 ≤ val (rV fma a x) := by linarith only [pR.1, hxR, R0]
  generalize rV fma a x = r at *
  unfold eV
  generalize hV a = k at *
  -- the argument of the logarithm
  obtain ⟨f1, e1⟩ := rl_add fh fR (Rl.refl _) (Rl.refl _) (by norm_num) h0.le r0.le
    (mid_of (m := 2) (n := 131) (by linarith only [h0, hr1]) (by linarith only [hh2, hr2]) (by norm_num) (by norm_num))
  have q1 : 1 / 2 ^ 1 ≤ (val k + val r) / val x := by
    rw [le_div_iff₀ xp]; linarith only [h0, hrx]
  have q2 : (val k + val r) / val x ≤ 2 ^ 280 := by
    rw [div_le_iff₀ xp]
    have := mul_le_mul_of_nonneg_left h.x0 (by positivity : (0 : ℝ) ≤ 2 ^ 280)
    rw [show (2 : ℝ) ^ 280 * (1 / 2 ^ 149) = 2 ^ 131 by rw [show (2 : ℝ) ^ 280 = 2 ^ 131 * 2 ^ 149 by rw [← pow_add]]; field_simp] at this
    linarith only [this, hh2, hr2]
  obtain ⟨f2, e2⟩ := rl_div f1 h.fx e1 (Rl.refl _) (by norm_num) le_rfl (by norm_num) (by norm_num) xp.ne'
    (mid_of q1 q2 (by norm_num) (by norm_num))
  have Q0 : 0 < (val k + val r) / val x := lt_of_lt_of_le (by norm_num) q1
  have pq := e2.pos Q0 (by norm_num)
  have q0 : 0 < val ((k + r) / x) := (mul_pos Q0 (by norm_num)).trans_le pq.1
  have l2 : |Real.log (val ((k + r) / x)) - Real.log ((val k + val r) / val x)| ≤ 203 / 100 / 2 ^ 53 := by
    rw [Rl, abs_of_pos Q0] at e2
    set z := val ((k + r) / x) with hz
    set Q := (val k + val r) / val x
    have e : |z / Q - 1| ≤ 202 / 100 / 2 ^ 53 := by
      rw [show z / Q - 1 = (z - Q) / Q by field_simp, abs_div, abs_of_pos Q0, div_le_iff₀ Q0]; exact e2.trans (by linarith only [Q0])
    obtain ⟨g1, g2⟩ := abs_le.1 e
    have zq : 0 < z / Q := div_pos q0 Q0
    rw [← Real.log_div q0.ne' Q0.ne', abs_le]
    constructor
    · have i := Real.one_sub_inv_le_log_of_pos zq
      have : (z / Q)⁻¹ ≤ 1 + 203 / 100 / 2 ^ 53 := by
        rw [inv_le_comm₀ zq (by positivity)]
        refine le_trans ?_ (by linarith only [g1] : 1 - 202 / 100 / 2 ^ 53 ≤ z / Q)
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num
      linarith only [i, this]
    · have := Real.log_le_sub_one_of_pos zq
      linarith only [this, g2]
  have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ((k + r) / x) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this q1 pq ⊢; linarith only [this, q1, pq.1]
  obtain ⟨f3, e3⟩ := lnV_ok fma f2 hge
  set L := Real.log (val ((k + r) / x)) with hL
  -- `L` is between `-1` and 200
  have L1 : -1 ≤ L := by
    have i := Real.one_sub_inv_le_log_of_pos q0
    have : (val ((k + r) / x))⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [pq.1, q1])
    have t := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 2 ^ 40) (by linarith only [pq.1, q1] : _ ≤ val ((k + r) / x))
    refine le_trans ?_ t
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_neg_one_lt_d9
    linarith only [this]
  have L2 : L ≤ 200 := by
    rw [hL, Real.log_le_iff_le_exp q0]
    refine le_trans (by linarith only [pq.2, q2] : _ ≤ (2 : ℝ) * 2 ^ 280) ?_
    have e : Real.exp 200 = Real.exp 1 ^ 200 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num : (2.718 : ℝ) ≤ 2.7182818283)) 200)
    norm_num
  have L3 : |L| ≤ 200 := abs_le.2 ⟨by linarith only [L1], L2⟩
  have l3 : |val (lnV fma ((k + r) / x))| ≤ 201 := by
    have := abs_sub_abs_le_abs_sub (val (lnV fma ((k + r) / x))) L
    linarith only [this, e3, L3]
  have a129 : val a ≤ 2 ^ 128 := h.a1
  have n1 : |val (-a) * val (lnV fma ((k + r) / x))| = val a * |val (lnV fma ((k + r) / x))| := by
    rw [val_neg h.fa, abs_mul, abs_neg, abs_of_nonneg a0]
  have big : (2 : ℝ) ^ 140 ≤ 2 ^ 900 := p2_le (by norm_num)
  obtain ⟨f4, e4⟩ := mas_ok fma (neg_fin h.fa) f3 fR (by
      rw [n1]
      have := mul_le_mul a129 l3 (abs_nonneg _) (by positivity)
      linarith only [this, big])
    (by rw [abs_of_pos r0]; linarith only [hr2, big])
  refine ⟨f4, ?_⟩
  rw [n1, val_neg h.fa] at e4
  set l := val (lnV fma ((k + r) / x)) with hl
  set z := val (maM .nearest fma (-a) (lnV fma ((k + r) / x)) r)
  -- the whole
  have g1 : |-val a * l + val r - (R - val a * Real.log ((H + R) / val x))| ≤
      (305 / 100 * R - val a) / 2 ^ 53 + val a * (203 / 100 / 2 ^ 53) + val a * ((23 / 20 + (1 + 1 / 1000) * |L|) / 2 ^ 53) := by
    have t := abs_add_three (val r - val a * Real.log (val k + val r) - (R - val a * Real.log (H + R)))
      (-(val a * (L - Real.log ((val k + val r) / val x)))) (-(val a * (l - L)))
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg a0] at t
    have w1 := mul_le_mul_of_nonneg_left l2 a0
    have w2 := mul_le_mul_of_nonneg_left e3 a0
    refine le_trans (le_of_eq ?_) (t.trans (add_le_add (add_le_add s1 w1) w2))
    rw [Real.log_div N0.ne' xp.ne', Real.log_div (add_pos H0 R0).ne' xp.ne']
    congr 1; ring
  set E := R - val a * Real.log ((H + R) / val x) with hEE
  have g2 := abs_sub_abs_le_abs_sub (-val a * l + val r) E
  -- `a·|L|` by `R` and `E`
  have g3 : val a * |L| ≤ (1 + 1 / 2 ^ 40) * R + |E| := by
    have w1 := mul_le_mul_of_nonneg_left l2 a0
    have t := abs_add_three (val a * (L - Real.log ((val k + val r) / val x)))
      (-(val r - val a * Real.log (val k + val r) - (R - val a * Real.log (H + R)))) (val r + -E)
    have t' := abs_add_le (val r) (-E)
    have e : val a * (L - Real.log ((val k + val r) / val x)) +
      -(val r - val a * Real.log (val k + val r) - (R - val a * Real.log (H + R))) + (val r + -E) = val a * L := by
      rw [hEE, Real.log_div N0.ne' xp.ne', Real.log_div (add_pos H0 R0).ne' xp.ne']; ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_nonneg a0] at t
    rw [abs_neg, abs_of_pos r0] at t'
    linarith only [t, t', w1, s1, pR.2, hHR, hH, a0, R0]
  have g4 : val a * |l| ≤ val a * |L| + val a / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub l L
    rw [← mul_one_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [this, e3, L3]) a0
  have g5 := abs_sub_le z (-val a * l + val r) E
  have g6 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 80 * R := by
    have := i2_le (m := 81) (n := 199) (by norm_num); linarith only [this, b1]
  have E0 := abs_nonneg E
  rw [show (-val a * l + val r : ℝ) = -val a * l + val r from rfl] at e4
  linarith only [e4, g1, g2, g3, g4, g5, g6, E0, a0, R0, hHR, hH]

end Mathri.Special.BesselV.F32
