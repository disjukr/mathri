/-
Path U of the program: `x = a·R(η, 1/a)`, `η = Z(r)/√a` from `Q` where `P ≥ Q` (`big_q`); `x = a·R(-η, 1/a)^4` from `P` where `P < Q` (`big_p`).
-/
module

public import Mathri.Special.GammaIncInv.F32.RatCert
public import Mathri.Special.GammaIncInv.F32.Rnd
public import Mathri.Special.GammaIncInv.F32.Arg
import Mathri.Special.GammaIncInv.F32.RatAt
import Mathri.Special.GammaIncInv.F32.ZErr
import Mathri.Special.GammaIncInv.SqCert
import Mathri.Special.GammaIncInv.URat
import Mathri.Special.GammaInc.F32.BigE
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

private theorem sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
private theorem big : (2 : ℝ) ^ 300 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- A product of two near values. -/
private theorem mul_near {X Y : Binary64} {x y c d : ℝ} (fX : Fin64 X) (fY : Fin64 Y) (x0 : 1 / 2 ^ 160 ≤ x) (x1 : x ≤ 2 ^ 160) (y0 : 1 / 2 ^ 120 ≤ y)
    (y1 : y ≤ 2 ^ 120) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (c1 : c ≤ 1 / 2 ^ 24) (d1 : d ≤ 1 / 2 ^ 24) (hX : |val X - x| ≤ c * x) (hY : |val Y - y| ≤ d * y) :
    Fin64 (X * Y) ∧ |val (X * Y) - x * y| ≤ (c + d + 1 / 2 ^ 46) * (x * y) := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have xy := mul_pos xp yp
  have e : val X * val Y - x * y = (val X - x) * (val Y - y) + (val X - x) * y + x * (val Y - y) := by ring
  have a1 := abs_add_le ((val X - x) * (val Y - y) + (val X - x) * y) (x * (val Y - y))
  have a2 := abs_add_le ((val X - x) * (val Y - y)) ((val X - x) * y)
  rw [← e, abs_mul x, abs_of_pos xp] at a1
  rw [abs_mul, abs_mul, abs_of_pos yp] at a2
  have b1 := mul_le_mul hX hY (abs_nonneg _) (by positivity)
  have b2 := mul_le_mul_of_nonneg_right hX yp.le
  have b3 := mul_le_mul_of_nonneg_left hY xp.le
  have b4 : c * d ≤ 1 / 2 ^ 48 := by have := mul_le_mul c1 d1 d0 (by positivity); norm_num at this ⊢; linarith only [this]
  have b5 := mul_le_mul_of_nonneg_right b4 xy.le
  have k : |val X * val Y - x * y| ≤ (c + d + 1 / 2 ^ 48) * (x * y) := by linarith only [a1, a2, b1, b2, b3, b5]
  have m1 : x * y ≤ 2 ^ 280 := by have := mul_le_mul x1 y1 yp.le (by positivity); norm_num at this ⊢; linarith only [this]
  have m0 : 1 / 2 ^ 280 ≤ x * y := by have := mul_le_mul x0 y0 (by positivity) xp.le; norm_num at this ⊢; linarith only [this]
  have k2 : |val X * val Y| ≤ 2 * (x * y) := by
    have := abs_add_le (val X * val Y - x * y) (x * y)
    rw [sub_add_cancel, abs_of_pos xy] at this
    have : (c + d) * (x * y) ≤ 1 / 2 ^ 23 * (x * y) := mul_le_mul_of_nonneg_right (by linarith only [c1, d1]) xy.le
    linarith only [‹|val X * val Y| ≤ _›, k, this, xy]
  obtain ⟨f, g⟩ := mul_r fX fY (k2.trans (by have := big; norm_num at m1 this ⊢; linarith only [m1, this]))
  refine ⟨f, ?_⟩
  have t := abs_sub_le (val (X * Y)) (val X * val Y) (x * y)
  have s : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 280) := by norm_num
  have s2 := mul_le_mul_of_nonneg_left m0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  have s3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (x * y) := by
    refine le_trans ?_ s2
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [t, k, k2, g, s3]

/-- The end: `val X` near `y`, `x` near `y`. -/
private theorem fin_close {X : Binary64} {x y c d : ℝ} (fX : Fin64 X) (x0 : 0 < x) (y0 : 0 < y) (hX : |val X - y| ≤ c * y) (hx : |x - y| ≤ d * y)
    (h : c + d ≤ 63 / 2 ^ 32) (c0 : 0 ≤ c) : Close X x := by
  refine ⟨fX, ?_⟩
  have t := abs_sub_le (val X) y x
  rw [abs_sub_comm y x] at t
  have d1 : d ≤ 63 / 2 ^ 32 := by linarith only [h, c0]
  have k1 := mul_le_mul_of_nonneg_right h y0.le
  have k2 := mul_le_mul_of_nonneg_right d1 y0.le
  have e0 : (0 : ℝ) < 1 / 2 ^ 152 := by positivity
  linarith only [t, hX, hx, k1, k2, (abs_le.1 hx).1, (abs_le.1 hx).2, e0, y0]

section
variable {A P Q : Binary64} {a p q x : ℝ}

/-- `1/A`. -/
private theorem inv_near (h : In A P Q a p q) (h1 : 1 ≤ a) (h2 : a ≤ 2 ^ 128) :
    Fin64 (cN 1 / A) ∧ |val (cN 1 / A) - 1 / a| ≤ 1 / 2 ^ 52 * |1 / a| := by
  obtain ⟨f1, v1⟩ := one64
  have a0 : 0 < a := by linarith only [h1]
  have i0 : 0 < 1 / a := by positivity
  have i1 : 1 / a ≤ 1 := (div_le_one a0).2 h1
  have i2 : 1 / 2 ^ 128 ≤ 1 / a := one_div_le_one_div_of_le a0 h2
  have k := div_r f1 h.fA (by rw [h.eA]; exact a0.ne') (by
    rw [v1, h.eA, abs_of_pos i0]; exact i1.trans (one_le_pow₀ (by norm_num)))
  rw [v1, h.eA, abs_of_pos i0] at k
  refine ⟨k.1, k.2.trans ?_⟩
  rw [abs_of_pos i0]
  have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left i2 (by positivity))
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [this, i0]

/-- The smaller of the two. -/
private theorem half_le {M N : Binary64} {m n : ℝ} (e : m + n = 1) (n0 : 0 < n) (hM : |val M - m| ≤ 1 / 2 ^ 52 * m) (hN : |val N - n| ≤ 1 / 2 ^ 52 * n)
    (h : val M ≤ val N) : m ≤ 1 / 2 + 1 / 2 ^ 40 := by
  have a1 := (abs_le.1 hM).1
  have a2 := (abs_le.1 hN).2
  linarith only [a1, a2, h, e, n0]

theorem big_q {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (h1 : 1 ≤ a) (h2 : a ≤ 2 ^ 128) (hPQ : ¬ P < Q) (hx : 0 < x) (e : igammac a x = q) :
    Close (bigF K A P Q) x := by
  have a0 : 0 < a := by linarith only [h1]
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) h.p0
  rw [lt_iff h.fP h.fQ] at hPQ
  have hq := half_le (by rw [add_comm]; exact h.pq) p0 h.hQ h.hP (not_lt.1 hPQ)
  obtain ⟨z, ez, z0, z1, fE, hz⟩ := eta_near hK h.fA h.eA h1 h2 h.fQ h.hQ h.q0 hq
  obtain ⟨fU, hU⟩ := inv_near h h1 h2
  have s0 : 0 < √a := Real.sqrt_pos.2 a0
  have G := up_rat h1 z0 z1 hz hx (by rw [e, ez])
  rw [mul_div_cancel_right₀ _ s0.ne'] at G
  have az : |z| ≤ 15 := abs_le.2 ⟨by linarith only [z0], by linarith only [z1]⟩
  obtain ⟨y0, y1⟩ := abs_le.1 (show |val (etaF K A Q) * √a - z| ≤ 1 / 1000 from le_trans hz (by linarith only [az]))
  set t := val (etaF K A Q)
  have s1 : 1 ≤ √a := Real.one_le_sqrt.2 h1
  have t0 : -(1 / 40) ≤ t := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) s0
    linarith only [this, y0, z0, s1]
  have i0 : 0 < 1 / a := by positivity
  have i1 : 1 / a ≤ 1 := (div_le_one a0).2 h1
  rw [bigF, ite_eq_right (by rw [lt_iff h.fP h.fQ]; exact hPQ)]
  have a128 : a ≤ 2 ^ 160 := h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have fin : ∀ {F : RatP} {r : BitVec 32}, (0 < F.den (F.argx t) (F.argv (1 / a)) ∧ Fin64 (ratF (etaF K A Q) (cN 1 / A) r) ∧
      |val (ratF (etaF K A Q) (cN 1 / A) r) - F.num (F.argx t) (F.argv (1 / a)) / F.den (F.argx t) (F.argv (1 / a))| ≤
        ((104 : ℕ) * 40000 + 1) / 2 ^ 52 * (F.num (F.argx t) (F.argv (1 / a)) / F.den (F.argx t) (F.argv (1 / a))) ∧
      1 / 2 ^ 25 ≤ F.num (F.argx t) (F.argv (1 / a)) / F.den (F.argx t) (F.argv (1 / a)) ∧
      F.num (F.argx t) (F.argv (1 / a)) / F.den (F.argx t) (F.argv (1 / a)) ≤ 2 ^ 25) →
      UGood F t (1 / a) (fun R => |x - a * R| ≤ 53 / 2 ^ 32 * (a * R)) → Close (A * ratF (etaF K A Q) (cN 1 / A) r) x := fun {F r} H G => by
    obtain ⟨-, fR, eR, l, u⟩ := H
    have G3 := G.2.2
    set g := F.num (F.argx t) (F.argv (1 / a)) / F.den (F.argx t) (F.argv (1 / a))
    have g0 : 0 < g := lt_of_lt_of_le (by positivity) l
    obtain ⟨f, k⟩ := mul_near (c := 0) (d := ((104 : ℕ) * 40000 + 1) / 2 ^ 52) h.fA fR (le_trans (by norm_num) h1) a128 (le_trans (by norm_num) l)
      (u.trans (by norm_num)) le_rfl (by positivity) (by positivity) (by norm_num) (by rw [h.eA]; simp) eR
    exact fin_close f hx (mul_pos a0 g0) k G3 (by norm_num) (by positivity)
  by_cases h3 : a < 2
  · have h3' : A < cN 2 := by rw [lt_iff h.fA (cN_spec (by norm_num)).1, (cN_spec (n := 2) (by norm_num)).2, h.eA]; exact_mod_cast h3
    rw [ite_eq_left h3']
    rw [ite_eq_left h3] at G
    have t1 : t ≤ 57 / 4 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) s0
      linarith only [this, y1, z1, s1]
    exact fin (rat_at row7 rb7 sq7 (B := 2) (Bv := 4) (e := 0) (lo := -(1 / 40)) (hi := 57 / 4) (lo' := 1 / 2) (hi' := 1) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) fE fU (by simp [t]) hU (by push_cast; exact t0) (by push_cast; exact t1)
      (by push_cast; exact one_div_le_one_div_of_le a0 h3.le) (by push_cast; exact i1)) G
  · have h3' : ¬ A < cN 2 := by rw [lt_iff h.fA (cN_spec (by norm_num)).1, (cN_spec (n := 2) (by norm_num)).2, h.eA]; exact_mod_cast h3
    rw [ite_eq_right h3']
    rw [ite_eq_right h3] at G
    have h3 := not_lt.1 h3
    have s2 : 1414 / 1000 ≤ √a := Real.le_sqrt_of_sq_le (by linarith only [h3])
    have t1 : t ≤ 645 / 64 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) s0
      linarith only [this, y1, z1, s2]
    exact fin (rat_at row8 rb8 sq8 (B := 2) (Bv := 4) (e := 0) (lo := -(1 / 40)) (hi := 645 / 64) (lo' := 0) (hi' := 1 / 2) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) fE fU (by simp [t]) hU (by push_cast; exact t0) (by push_cast; exact t1)
      (by push_cast; exact i0.le) (by push_cast; exact one_div_le_one_div_of_le (by norm_num) h3)) G

theorem big_p {K : Ker} (hK : KerOK K) (h : In A P Q a p q) (h1 : 16 ≤ a) (h2 : a ≤ 2 ^ 128) (hPQ : P < Q) (hx : 0 < x) (e : igamma a x = p) :
    Close (bigF K A P Q) x := by
  have a0 : 0 < a := by linarith only [h1]
  have a1 : 1 ≤ a := by linarith only [h1]
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h.q0
  have hPQ' := hPQ
  rw [lt_iff h.fP h.fQ] at hPQ'
  have hp := half_le h.pq q0 h.hP h.hQ hPQ'.le
  obtain ⟨z, ez, z0, z1, fE, hz⟩ := eta_near hK h.fA h.eA a1 h2 h.fP h.hP h.p0 hp
  obtain ⟨fU, hU⟩ := inv_near h a1 h2
  have s0 : 0 < √a := Real.sqrt_pos.2 a0
  have hz' : ZN (-z) (-(val (etaF K A P) * √a)) := by
    unfold ZN at hz ⊢; rw [abs_neg, neg_sub_neg, abs_sub_comm]; exact hz
  have G := un_rat h1 (by linarith only [z1]) (by linarith only [z0]) hz' hx (by rw [e, ez])
  rw [← neg_mul, mul_div_cancel_right₀ _ s0.ne', ← val_neg fE] at G
  have az : |z| ≤ 15 := abs_le.2 ⟨by linarith only [z0], by linarith only [z1]⟩
  obtain ⟨y0, y1⟩ := abs_le.1 (show |val (etaF K A P) * √a - z| ≤ 1 / 1000 from le_trans hz (by linarith only [az]))
  have fN := neg_fin fE
  have vN := val_neg fE
  set t := val (-etaF K A P) with ht
  have s1 : 4 ≤ √a := Real.le_sqrt_of_sq_le (by linarith only [h1])
  have t0 : -(57 / 16) ≤ t := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) s0
    rw [vN] at this
    linarith only [this, y1, z1, s1]
  have t1 : t ≤ 1 / 64 := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) s0
    rw [vN] at this
    linarith only [this, y0, z0, s1]
  have i0 : 0 < 1 / a := by positivity
  have i1 : 1 / a ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h1
  rw [bigF, ite_eq_left hPQ]
  obtain ⟨-, fR, eR, l, u⟩ := rat_at row6 rb6 sq6 (B := 2) (Bv := 2) (e := 0) (lo := -(57 / 16)) (hi := 1 / 64) (lo' := 0) (hi' := 1 / 16) (n := 76)
    (S := -etaF K A P) (W := cN 1 / A) (s := t) (i := 1 / a) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) fN fU (by simp [ht]) hU (by push_cast; exact t0) (by push_cast; exact t1)
    (by push_cast; exact i0.le) (by push_cast; exact i1)
  have G3 := G.2.2
  set g := RatDataU.F6.num (RatDataU.F6.argx t) (RatDataU.F6.argv (1 / a)) / RatDataU.F6.den (RatDataU.F6.argx t) (RatDataU.F6.argv (1 / a))
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) l
  have l2 := mul_le_mul l l (by positivity) g0.le
  have u2 := mul_le_mul u u g0.le (by positivity)
  have l4 := mul_le_mul l2 l2 (by positivity) (mul_pos g0 g0).le
  have u4 := mul_le_mul u2 u2 (mul_pos g0 g0).le (by positivity)
  obtain ⟨f2, k2⟩ := mul_near fR fR (le_trans (by norm_num) l) (u.trans (by norm_num)) (le_trans (by norm_num) l) (u.trans (by norm_num)) (by positivity)
    (by positivity) (by norm_num) (by norm_num) eR eR
  obtain ⟨f4, k4⟩ := mul_near f2 f2 (le_trans (by norm_num) l2) (u2.trans (by norm_num)) (le_trans (by norm_num) l2) (u2.trans (by norm_num)) (by positivity)
    (by positivity) (by norm_num) (by norm_num) k2 k2
  have a128 : a ≤ 2 ^ 160 := h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f, k⟩ := mul_near (c := 0) h.fA f4 (le_trans (by norm_num) a1) a128 (le_trans (by norm_num) l4) (u4.trans (by norm_num)) le_rfl
    (by positivity) (by positivity) (by norm_num) (by rw [h.eA]; simp) k4
  have G4 : |x - a * (g * g * (g * g))| ≤ 499 / 10 / 2 ^ 32 * (a * (g * g * (g * g))) := by
    have e : a * (g * g * (g * g)) = a * g ^ 4 := by ring
    rw [e]; exact G3
  exact fin_close f hx (by positivity) k G4 (by norm_num) (by positivity)

end

end Mathri.Special.GammaIncInv.F32
