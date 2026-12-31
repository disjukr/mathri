/-
Where the fraction is used, `a ≥ 2` (`FarOk`, the program's rule for the side with some slack): its truncation and `1.8·2^-30 I`, both over the
derivative of `I_x(a, b)` in `log(x/(1-x))`, are together at most `0.9·2^-26` (`far_real`).
-/
module

public import Mathri.Special.BetaincReg.Expo
import Mathri.Special.BetaincReg.Boxes
import Mathri.Special.BetaincInv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Numerics Mathri.Special.BetaincReg

variable {a b x : ℝ}

/-- The side of `x`, for `a ≥ 2`. -/
inductive FarOk (a b x : ℝ) : Prop
  | uni (ha : 8 ≤ a) (hb : 8 ≤ b) (h : 2 * b * x ≤ 1025 / 1024 * a * (1 - x))
  | lo (ha : a < 8) (hab : a ≤ b) (h : x * (a + b + 2) ≤ 1025 / 1024 * (a + 1))
  | hi (hb : 2 ≤ b) (hb8 : b < 8) (hab : b ≤ a) (h : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2))
  | sm (hb : b < 2) (h : 3 * (1023 / 1024) ≤ (1 - x) * max (a + b + 2) 6)

/-- What is to be shown. -/
def Bnd (a b x : ℝ) : Prop := |betainc a b x - ap a b x| + 18 / 10 / 2 ^ 30 * betainc a b x ≤ 9 / 10 / 2 ^ 26 * dn a b x

private theorem mk {e c : ℝ} (D : 0 < dn a b x) (h1 : |betainc a b x - ap a b x| ≤ e * betainc a b x) (e0 : 0 ≤ e)
    (h2 : betainc a b x ≤ dn a b x * c) (h : (e + 18 / 10 / 2 ^ 30) * c ≤ 9 / 10 / 2 ^ 26) : Bnd a b x := by
  have a := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ e + 18 / 10 / 2 ^ 30)
  have b := mul_le_mul_of_nonneg_left h D.le
  unfold Bnd
  linarith only [a, b, h1]

private theorem exp201 : Real.exp (201 / 100) ≤ 38 / 5 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (201 / 100) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 100) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)
  have p := Real.exp_pos 1
  rw [e]
  have q : Real.exp 1 * Real.exp 1 ≤ 739 / 100 := (mul_le_mul h.le h.le p.le (by norm_num)).trans (by norm_num)
  exact (mul_le_mul q h2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

private theorem uni_ok (ha : 8 ≤ a) (hb : 8 ≤ b) (h0 : 0 < x) (h1 : x < 1) (h : 2 * b * x ≤ 1025 / 1024 * a * (1 - x)) : Bnd a b x := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  have k0 : 16 * x ≤ 1025 / 1024 * a * (1 - x) := by
    have := mul_le_mul_of_nonneg_right hb h0.le; linarith only [this, h]
  have aw : 8 * (1 - x) ≤ a * (1 - x) := mul_le_mul_of_nonneg_right ha w0.le
  have k := frN (a := a) (b := b) (M := 37 / 100 * a) (by linarith only [ha]) (by linarith only [hb]) h0 h1 (by linarith only [ha])
    (by linarith only [h, h0, aw])
  refine mk (c := 3 / 5) (dn_pos (by linarith only [ha]) (by linarith only [hb]) h0 h1) (acc_A ha hb h0 h1 h) (by positivity) (k.trans ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (dn_pos (by linarith only [ha]) (by linarith only [hb]) h0 h1).le
  have : 0 < a := by linarith only [ha]
  rw [div_le_iff₀ (by positivity)]
  linarith only [k0, aw]

private theorem lo_ok (ha2 : 2 ≤ a) (ha : a < 8) (hab : a ≤ b) (h0 : 0 < x) (h1 : x < 1) (h : x * (a + b + 2) ≤ 1025 / 1024 * (a + 1)) : Bnd a b x := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  have w1 : 499 / 1000 ≤ 1 - x := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hab] : 2 * a + 2 ≤ a + b + 2) h0.le
    by_contra hc
    have := mul_lt_mul_of_pos_right (by linarith only [hc] : 501 / 1000 < x) (by linarith only [ha2] : 0 < 2 * a + 2)
    linarith only [this, ‹x * (2 * a + 2) ≤ _›, h, ha2]
  have hm : (b - 1) * x ≤ (a - 1 + 201 / 100) * (1 - x) := by
    have p : 0 < a + b + 2 := by linarith only [ha2, hab]
    have q := mul_le_mul_of_nonneg_left h (by linarith only [ha2, hab] : 0 ≤ a + b + 1 / 100)
    have q2 : (a + b + 1 / 100) * (1025 / 1024 * (a + 1)) ≤ (a + 101 / 100) * (a + b + 2) := by
      have := mul_nonneg (by linarith only [ha2, hab] : 0 ≤ a + b) (by linarith only [ha] : 0 ≤ 1 / 100 - (a + 1) / 1024)
      linarith only [this, ha2, ha]
    have q3 : (a + b + 2) * ((a + b + 1 / 100) * x) ≤ (a + b + 2) * (a + 101 / 100) := by linarith only [q, q2]
    have := le_of_mul_le_mul_left q3 p
    linarith only [this]
  have k := frM (a := a) (b := b) (by linarith only [ha2]) (by linarith only [ha2, hab]) h0 h1 (by norm_num : (201 / 100 : ℝ) ≠ 0) hm
  have D := dn_pos (by linarith only [ha2]) (by linarith only [ha2, hab]) h0 h1 (a := a) (b := b)
  refine mk (c := 67 / 10) D (acc_B1 (by linarith only [ha2]) ha (by linarith only [ha2, hab]) h0 h1 h) (by positivity) (k.trans ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ D.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [exp201, w1]

private theorem hi_ok (hb : 2 ≤ b) (hb8 : b < 8) (hab : b ≤ a) (h0 : 0 < x) (h1 : x < 1) (h : 1023 / 1024 * (b + 1) ≤ (1 - x) * (a + b + 2)) :
    Bnd a b x := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  have a1 : 1 ≤ a := by linarith only [hb, hab]
  have b1 : 1 ≤ b := by linarith only [hb]
  have D := dn_pos (by linarith only [a1]) (by linarith only [b1]) h0 h1 (a := a) (b := b)
  have acc : |betainc a b x - ap a b x| ≤ 1 / 2 ^ 30 * betainc a b x := by
    rcases lt_or_ge a 8 with a8 | a8
    · refine (acc_B1 a1 a8 b1 h0 h1 (by linarith only [h, hab])).trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)
      exact (betainc_pos (by linarith only [a1]) (by linarith only [b1]) h0 h1.le).le
    · exact (acc_B2 a8 b1 hb8 h0 h1 h).2 hb
  refine mk (c := 41 / 10) D acc (by positivity) ?_ (by norm_num)
  rcases le_total a (2 * b) with q | q
  · have hm : (b - 1) * x ≤ (a - 1 + 1 / 40) * (1 - x) := by
      have p : 0 < a + b + 2 := by linarith only [a1, b1]
      have r := mul_le_mul_of_nonneg_left h (by linarith only [a1, b1] : 0 ≤ a + b - 79 / 40)
      have r2 : (a + b + 2) * (b - 1) ≤ (a + b - 79 / 40) * (1023 / 1024 * (b + 1)) := by
        have s := mul_nonneg (by linarith only [b1] : 0 ≤ b + 1) (by linarith only [q, hb8] : 0 ≤ 24 - (a + b))
        linarith only [s, hab, hb]
      have r3 : (a + b + 2) * (b - 1) ≤ (a + b + 2) * ((a + b - 79 / 40) * (1 - x)) := by linarith only [r, r2]
      have := le_of_mul_le_mul_left r3 p
      linarith only [this]
    refine (frM a1 b1 h0 h1 (by norm_num : (1 / 40 : ℝ) ≠ 0) hm).trans (mul_le_mul_of_nonneg_left ?_ D.le)
    have e := Real.exp_bound_div_one_sub_of_interval (x := 1 / 40) (by norm_num) (by norm_num)
    have w1 : 3 / 10 ≤ 1 - x := by
      have := mul_le_mul_of_nonneg_left (by linarith only [q] : a + b + 2 ≤ 3 * b + 2) w0.le
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) (by linarith only [hb] : 0 < 3 * b + 2)
      linarith only [this, h, ‹(1 - x) * (a + b + 2) ≤ _›, hb]
    rw [div_le_iff₀ (by positivity)]
    norm_num at e; linarith only [e, w1]
  · set c := (a - 1) * (1 - x) - (b - 1) * x with hc
    have hc0 : 2 / 5 ≤ c := by
      -- `(1-x)(a+b-2) - (b-1)`
      have p : 0 < a + b + 2 := by linarith only [a1, b1]
      have r := mul_le_mul_of_nonneg_left h (by linarith only [q, hb] : 0 ≤ a + b - 2)
      have s : (a + b + 2) * (b - 1 + 2 / 5) ≤ (a + b - 2) * (1023 / 1024 * (b + 1)) := by
        have t1 := mul_nonneg (by linarith only [q] : 0 ≤ a - 2 * b) (by linarith only [hb8] : 0 ≤ 8 - b)
        have t2 := mul_nonneg (by linarith only [hb] : 0 ≤ b - 2) (by linarith only [hb8] : 0 ≤ 8 - b)
        linarith only [t1, t2, q, hb, hb8]
      have r3 : (a + b + 2) * (b - 1 + 2 / 5) ≤ (a + b + 2) * ((a + b - 2) * (1 - x)) := by linarith only [r, s]
      have := le_of_mul_le_mul_left r3 p
      rw [hc]; linarith only [this]
    refine (frN a1 b1 h0 h1 (M := c / (1 - x)) (by positivity) (by rw [div_mul_cancel₀ _ w0.ne']; rw [hc]; linarith only [])).trans
      (mul_le_mul_of_nonneg_left ?_ D.le)
    rw [div_mul_cancel₀ _ w0.ne', div_le_iff₀ (by linarith only [hc0])]
    linarith only [hc0]

private theorem sm_ok (ha : 2 ≤ a) (hb0 : 0 < b) (hb : b < 2) (h0 : 0 < x) (h1 : x < 1) (h : 3 * (1023 / 1024) ≤ (1 - x) * max (a + b + 2) 6) :
    Bnd a b x := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  have a0 : 0 < a := by linarith only [ha]
  have D := dn_pos a0 hb0 h0 h1 (a := a) (b := b)
  rcases lt_or_ge (a + b) 4 with r4 | r4
  · rw [max_eq_right (by linarith only [r4])] at h
    have w1 : 1023 / 2048 ≤ 1 - x := by linarith only [h]
    have hx : x ≤ 1025 / 2048 := by linarith only [w1]
    have aw : 2 * (1023 / 2048) ≤ a * (1 - x) := mul_le_mul ha w1 (by norm_num) a0.le
    have i1 : 1 / (a * (1 - x)) ≤ 101 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith only [aw]
    rcases le_total b 1 with b1 | b1
    · rcases b1.eq_or_lt with rfl | b1
      · refine mk (c := 101 / 100) D (acc_B1 (by linarith only [ha]) (by linarith only [r4]) le_rfl h0 h1 ?_) (by positivity)
          ((frA a0 hb0 le_rfl h0 h1).trans (mul_le_mul_of_nonneg_left i1 D.le)) (by norm_num)
        have := mul_le_mul_of_nonneg_right hx (by linarith only [ha] : 0 ≤ a + 1 + 2)
        linarith only [this, ha]
      · exact mk (c := 101 / 100) D (acc_E ha (by linarith only [r4, hb0]) hb0 b1 h0 hx) (by positivity)
          ((frA a0 hb0 b1.le h0 h1).trans (mul_le_mul_of_nonneg_left i1 D.le)) (by norm_num)
    · refine mk (c := 3 / 2) D (acc_B1 (by linarith only [ha]) (by linarith only [r4, hb0]) b1 h0 h1 ?_) (by positivity)
        ((frB a0 b1 hb.le h0 h1).trans (mul_le_mul_of_nonneg_left ?_ D.le)) (by norm_num)
      · have := mul_le_mul_of_nonneg_right hx (by linarith only [ha, b1] : 0 ≤ a + b + 2)
        linarith only [this, ha, hb]
      · have a6 : 6 ≤ a * (a + 1) := (by norm_num : (6 : ℝ) = 2 * 3).le.trans (mul_le_mul ha (by linarith only [ha]) (by norm_num) a0.le)
        have t1 : (b - 1) / (a * (a + 1)) ≤ 1 / 6 := div_le_div₀ zero_le_one (by linarith only [hb]) (by norm_num) a6
        have t2 : x / (1 - x) ^ 2 ≤ 21 / 10 := by
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul w1 w1 (by norm_num) w0.le
          rw [sq]; linarith only [this, hx]
        have t3 := mul_le_mul t1 t2 (by positivity) (by norm_num)
        linarith only [i1, t3]
  · rw [max_eq_left (by linarith only [r4])] at h
    -- `1/(1-x) ≤ (a+b+2)/2.997`
    have hu : 1 / (1 - x) ≤ (a + 4) * (1024 / 3069) := by
      rw [div_le_iff₀ w0]
      have := mul_le_mul_of_nonneg_left (by linarith only [hb] : a + b + 2 ≤ a + 4) w0.le
      linarith only [this, h]
    have ia : 1 / (a * (1 - x)) = 1 / a * (1 / (1 - x)) := by field_simp
    rcases lt_or_ge b 1 with b1 | b1
    · have a3 : 3 ≤ a := by linarith only [r4, b1]
      have hu' : 1 / (1 - x) ≤ (a + 3) * (1024 / 3069) := by
        rw [div_le_iff₀ w0]
        have := mul_le_mul_of_nonneg_left (by linarith only [b1] : a + b + 2 ≤ a + 3) w0.le
        linarith only [this, h]
      refine mk (c := 67 / 100) D (acc_C (by linarith only [ha]) hb0 b1 h0 h1 h) (by positivity)
        ((frA a0 hb0 b1.le h0 h1).trans (mul_le_mul_of_nonneg_left ?_ D.le)) (by norm_num)
      rw [ia, one_div_mul_eq_div, div_le_iff₀ a0]; linarith only [hu', a3]
    · have fb := frB a0 b1 hb.le h0 h1
      set u := 1 / (1 - x) with hu0
      have u0 : 0 < u := by positivity
      have ex : x / (1 - x) ^ 2 = u * (u - 1) := by rw [hu0]; field_simp; ring
      have u1 : 0 ≤ u - 1 := by
        have : 0 ≤ x / (1 - x) := by positivity
        have e : u - 1 = x / (1 - x) := by rw [hu0]; field_simp; ring
        rw [e]; exact this
      have key : ∀ {c : ℝ}, (a + 1) * u + u * (u - 1) ≤ c * (a * (a + 1)) → betainc a b x ≤ dn a b x * c := fun {c} hc => by
        refine fb.trans (mul_le_mul_of_nonneg_left ?_ D.le)
        rw [ia, ex]
        have t := mul_le_mul_of_nonneg_right (by linarith only [hb] : b - 1 ≤ 1) (mul_nonneg u0.le u1)
        have e : 1 / a * u + (b - 1) / (a * (a + 1)) * (u * (u - 1)) = ((a + 1) * u + (b - 1) * (u * (u - 1))) / (a * (a + 1)) := by field_simp
        rw [e, div_le_iff₀ (by positivity)]
        linarith only [t, hc]
      have m1 := mul_le_mul_of_nonneg_left hu (by linarith only [ha] : 0 ≤ a + 1)
      have m2 := mul_le_mul hu (by linarith only [hu] : u - 1 ≤ (a + 4) * (1024 / 3069) - 1) u1 (by positivity)
      rcases lt_or_ge a 8 with a8 | a8
      · refine mk (c := 3 / 2) D (acc_B1 (by linarith only [ha]) a8 b1 h0 h1 (by linarith only [h, hb, ha])) (by positivity) (key ?_) (by norm_num)
        have := mul_nonneg (by linarith only [ha] : 0 ≤ a - 2) a0.le
        linarith only [m1, m2, this, ha]
      · refine mk (c := 7 / 10) D (acc_B2 a8 b1 (by linarith only [hb]) h0 h1 (by linarith only [h, hb])).1 (by positivity) (key ?_) (by norm_num)
        have := mul_nonneg (by linarith only [a8] : 0 ≤ a - 8) a0.le
        linarith only [m1, m2, this, a8]

/-- **The truncation, and `2^-30` of the value, as moves of the root.** -/
theorem far_real (ha : 2 ≤ a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (h : FarOk a b x) : Bnd a b x := by
  rcases h with ⟨h, h', q⟩ | ⟨h, h', q⟩ | ⟨h, h', h'', q⟩ | ⟨h, q⟩
  · exact uni_ok h h' h0 h1 q
  · exact lo_ok ha h h' h0 h1 q
  · exact hi_ok h h' h'' h0 h1 q
  · exact sm_ok ha hb h h0 h1 q

/-- They are sides of the forward function. -/
theorem FarOk.reg (ha : 2 ≤ a) (h1 : x < 1) (h : FarOk a b x) : Reg a b x := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  rcases h with ⟨h, h', q⟩ | ⟨h, h', q⟩ | ⟨h, h', h'', q⟩ | ⟨h, q⟩
  · exact .inl ⟨h, h', q⟩
  · refine .inr ⟨fun hh => absurd h (not_lt.2 hh.1), .big (by linarith only [ha]) (by linarith only [ha, h']) ?_⟩
    rw [min_eq_left h']; linarith only [q]
  · refine .inr ⟨fun hh => absurd h' (not_lt.2 hh.2), .big (by linarith only [ha]) (by linarith only [h]) ?_⟩
    rw [min_eq_right h'']; linarith only [q]
  · refine .inr ⟨fun hh => by linarith only [hh.2, h], ?_⟩
    rcases lt_or_ge b 1 with b1 | b1
    · exact .hi b1 (by linarith only [b1, ha]) q
    · refine .big (by linarith only [ha]) b1 ?_
      rw [min_eq_right (by linarith only [ha, h])]
      rcases le_total (a + b + 2) 6 with r | r
      · rw [max_eq_right r] at q
        have := mul_le_mul_of_nonneg_right (by linarith only [q] : x ≤ 1025 / 2048) (by linarith only [ha, b1] : 0 ≤ a + b + 2)
        linarith only [this, ha, h]
      · rw [max_eq_left r] at q; linarith only [q, h, ha]

end Mathri.Special.BetaincInv
