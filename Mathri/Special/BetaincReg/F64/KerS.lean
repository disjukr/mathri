/-
What all paths of the kernel with one parameter `A ≥ 8` and the other `B ≤ 8` start with: `l = A + (B-1)/2` (`lamP`), `S = l·y` and the two logarithms.
-/
module

public import Mathri.Special.BetaincReg.F64.Mid
public import Mathri.Special.BetaincReg.F64.LogExp
public import Mathri.Special.BetaincReg.F64.Log1m
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.Special.F64.NearU
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {A : ℝ}

/-- `(B - 1)/2`, exactly. -/
def hbP (B : Binary64) : Pair := t2s (B * d64 0x3fe0000000000000) (d64 0xbfe0000000000000)

/-- `A + (B - 1)/2`. -/
def lamP (a : Pair) (B : Binary64) : Pair :=
  let l := t2s a.1 (hbP B).1
  pF2 l.1 (l.2 + (a.2 + (hbP B).2))

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem hbP_spec {B : Binary64} (fB : Fin64 B) (B0 : 1 / 2 ^ 1000 ≤ val B) (B8 : val B ≤ 8) : Dw 0 (hbP B) ((val B - 1) / 2) ∧ Nm (hbP B) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  have bp : 0 < val B := lt_of_lt_of_le (by positivity) B0
  have o : (8 : ℝ) ≤ 2 ^ 900 := le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f3, v3⟩ : Fin64 (B * d64 0x3fe0000000000000) ∧ val (B * d64 0x3fe0000000000000) = val B / 2 :=
    half_exact fB (by rw [abs_of_pos bp]; exact le_trans (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 1000) B0) (by rw [abs_of_pos bp]; exact B8.trans (by norm_num))
  have h := Dw.two f3 f2 (by rw [v3, abs_of_pos (by linarith only [bp])]; linarith only [B8, o, bp]) (by rw [v2]; refine le_trans ?_ o; norm_num [abs_of_neg])
  rw [v3, v2] at h
  rwa [show (val B - 1) / 2 = val B / 2 + ((-1 / 2 : ℚ) : ℝ) by push_cast; ring]

theorem lamP_spec {a : Pair} {B : Binary64} (ha : Dw 0 a A) (na : Nm a) (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (fB : Fin64 B) (B0 : 1 / 2 ^ 1000 ≤ val B) (B8 : val B ≤ 8) :
    Dw 8 (lamP a B) (lm A (val B)) ∧ Nm (lamP a B) := by
  obtain ⟨hh, nh⟩ := hbP_spec fB B0 B8
  have Bp : 0 < val B := lt_of_lt_of_le (by positivity) B0
  obtain ⟨L, hL⟩ : ∃ L, L = lm A (val B) := ⟨_, rfl⟩
  have hL' : L = A + (val B - 1) / 2 := hL
  have L7 : 15 / 2 ≤ L := by linarith only [hL', hA, Bp]
  have AL : A ≤ 16 / 15 * L := by linarith only [hL', hA, Bp]
  have big2 : (2 : ℝ) ^ 835 * 2 ^ 10 ≤ 2 ^ 890 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big3 : (2 : ℝ) ^ 890 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big4 : (2 : ℝ) ^ 890 ≤ 2 ^ 995 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big5 : (2 : ℝ) ^ 890 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have o : (1 : ℝ) ≤ 2 ^ 835 := one_le_pow₀ (by norm_num)
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have L1 : L ≤ 9 * 2 ^ 835 := by linarith only [hL', hA', B8, o]
  have ea : val a.1 + val a.2 = A := by
    have := ha.err; rw [zero_div, zero_mul] at this
    linarith only [abs_nonpos_iff.1 this]
  have eh : val (hbP B).1 + val (hbP B).2 = (val B - 1) / 2 := by
    have := hh.err; rw [zero_div, zero_mul] at this
    linarith only [abs_nonpos_iff.1 this]
  have a1 : |val a.1| ≤ 2 * L := by
    have := (Dw.head ha (by norm_num)).1
    rw [abs_of_pos (by linarith only [hA] : 0 < A)] at this
    linarith only [this, AL, L7]
  have h1 : |val (hbP B).1| ≤ 4 := by
    have := (Dw.head hh (by norm_num)).1
    have t : |(val B - 1) / 2| ≤ 7 / 2 := abs_le.2 ⟨by linarith only [Bp], by linarith only [B8]⟩
    linarith only [this, t]
  have a2 : |val a.2| ≤ |val a.1| / 2 ^ 53 := na
  have h2 : |val (hbP B).2| ≤ |val (hbP B).1| / 2 ^ 53 := nh
  obtain ⟨⟨f1, f2, -, e1⟩, n1⟩ := Dw.two (a := a.1) (b := (hbP B).1) ha.fh hh.fh (by linarith only [a1, L1, big2, big3, o]) (by linarith only [h1, o, big2, big3])
  rw [zero_div, zero_mul] at e1
  have e1 := abs_nonpos_iff.1 e1
  have n1 : |val (t2s a.1 (hbP B).1).2| ≤ |val (t2s a.1 (hbP B).1).1| / 2 ^ 53 := n1
  have n1' := abs_le.1 n1
  have a2' := abs_le.1 (a2.trans (div_le_div_of_nonneg_right a1 (by positivity)))
  have h2' := abs_le.1 (h2.trans (div_le_div_of_nonneg_right h1 (by positivity)))
  have g0 : 0 < val (t2s a.1 (hbP B).1).1 := by
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at n1'
    linarith only [n1'.2, e1, ea, eh, hL', a2'.2, h2'.2, not_lt.1 c, L7]
  rw [abs_of_pos g0] at n1 n1'
  have g1 : val (t2s a.1 (hbP B).1).1 ≤ 9 / 8 * L := by linarith only [n1'.1, e1, ea, eh, hL', a2'.1, h2'.1, L7]
  have g2 : L ≤ 9 / 8 * val (t2s a.1 (hbP B).1).1 := by linarith only [n1'.2, e1, ea, eh, hL', a2'.2, h2'.2, L7]
  have m2 : |val a.2| ≤ 2 / 2 ^ 53 * L := by linarith only [a2, a1]
  have m3 : |val (hbP B).2| ≤ 1 / 2 ^ 53 * L := by linarith only [h2, h1, L7]
  have s1 := T m2 m3
  obtain ⟨f3, -, e2⟩ := op_add ha.fl hh.fl (s1.trans (by linarith only [L1, big2, big5, L7, o]))
  have e2' : |val (a.2 + (hbP B).2) - (val a.2 + val (hbP B).2)| ≤ 4 / 2 ^ 106 * L := by linarith only [e2, s1, tn, L7]
  have m4 : |val (a.2 + (hbP B).2)| ≤ 4 / 2 ^ 53 * L := by
    have := T e2' s1
    rw [sub_add_cancel] at this
    linarith only [this, L7]
  have m5 : |val (t2s a.1 (hbP B).1).2| ≤ 9 / 8 / 2 ^ 53 * L := by linarith only [n1, g1]
  have s2 := T m5 m4
  obtain ⟨f4, -, e3⟩ := op_add f2 f3 (s2.trans (by linarith only [L1, big2, big5, L7, o]))
  have e3' : |val ((t2s a.1 (hbP B).1).2 + (a.2 + (hbP B).2)) - (val (t2s a.1 (hbP B).1).2 + val (a.2 + (hbP B).2))| ≤ 6 / 2 ^ 106 * L := by
    linarith only [e3, s2, tn, L7]
  have m6 : |val ((t2s a.1 (hbP B).1).2 + (a.2 + (hbP B).2))| ≤ 6 / 2 ^ 53 * L := by
    have := T e3' s2
    rw [sub_add_cancel] at this
    linarith only [this, L7]
  obtain ⟨⟨f5, f6, s, e4⟩, n⟩ := Dw.fast f1 f4 (by rw [abs_of_pos g0]; linarith only [g1, L1, big2, big4, o]) (by rw [abs_of_pos g0]; linarith only [m6, g2, g0])
  rw [zero_div, zero_mul] at e4
  have e4 := abs_nonpos_iff.1 e4
  refine ⟨⟨f5, f6, s, ?_⟩, n⟩
  have k := T e3' e2'
  rw [← hL, abs_of_pos (by linarith only [L7] : 0 < L)]
  change |val (pF2 _ _).1 + val (pF2 _ _).2 - L| ≤ _
  rw [show val (pF2 (t2s a.1 (hbP B).1).1 ((t2s a.1 (hbP B).1).2 + (a.2 + (hbP B).2))).1 + val
    (pF2 (t2s a.1 (hbP B).1).1 ((t2s a.1 (hbP B).1).2 + (a.2 + (hbP B).2))).2 - L =
    val ((t2s a.1 (hbP B).1).2 + (a.2 + (hbP B).2)) - (val (t2s a.1 (hbP B).1).2 + val (a.2 + (hbP B).2)) + (val (a.2 + (hbP B).2) - (val a.2 + val (hbP B).2)) by
      linarith only [e4, e1, ea, eh, hL']]
  refine k.trans ?_
  linarith only [L7]

/-- A pair less 300, or not. -/
def m300 (t : Bool) (p : Pair) : Pair := pAd2 p (if t then d64 0xc072c00000000000 else d64 0, d64 0)

/-- `2^300` or 1. -/
noncomputable def s300 (t : Bool) : ℝ := if t then 2 ^ 300 else 1

theorem s300_pos (t : Bool) : 0 < s300 t := by unfold s300; split_ifs <;> positivity

/-- **The logarithm of a scaled number.** -/
theorem lg300_spec (b t : Bool) {p : Pair} {k X : ℝ} (hp : Dw k p (X * s300 t)) (hn : Nm p) (X0 : 0 < X) (rX : Rg (X * s300 t)) (hk : k ≤ 2 ^ 8) :
    Da ((2 * |Real.logb 2 X| + (if t then 900 else 0) + 67 + 3 / 2 * k) / 2 ^ 100) (m300 t (lg2 b p)) (Real.logb 2 X) ∧ |Real.logb 2 X| ≤ 1200 := by
  have c0 := s300_pos t
  have P0 : 0 < X * s300 t := mul_pos X0 c0
  have h := lg2_spec b hp hn P0 rX (hk.trans (by norm_num))
  obtain ⟨z1, z2⟩ := d64_zero
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xc072c00000000000) (q := -300) (by decide +kernel)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = if t then -300 else 0 := ⟨_, rfl⟩
  have e : Real.logb 2 X = Real.logb 2 (X * s300 t) + c := by
    rw [Real.logb_mul X0.ne' c0.ne', hc, s300]
    cases t
    · simp
    · simp only [ite_true]; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have cc : |c| ≤ 300 := by rw [hc]; split_ifs <;> norm_num [abs_of_neg]
  have q : Dw 0 (if t then d64 0xc072c00000000000 else d64 0, d64 0) c := by
    rw [hc]
    cases t
    · have := (Dw.single z1 z1 z2).1; rw [z2] at this; simpa using this
    · have := (Dw.single f1 z1 z2).1; rw [v1] at this; simpa using this
  have hl : |Real.logb 2 (X * s300 t)| ≤ 890 := by
    have r0 := rX.lo
    have r1 := rX.hi
    rw [abs_of_pos P0] at r0 r1
    have l1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) r0
    have l2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) P0 r1
    rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at l1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at l2
    push_cast at l1 l2
    exact abs_le.2 ⟨by linarith only [l1], by linarith only [l2]⟩
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h89 : (|Real.logb 2 (X * s300 t)| + 65 + 3 / 2 * k) / 2 ^ 100 ≤ 1 / 2 ^ 89 := by
    rw [div_le_iff₀ (by positivity), show (1 : ℝ) / 2 ^ 89 * 2 ^ 100 = 2 ^ 11 by norm_num]; linarith only [hl, hk]
  have q' : Da 0 (if t then d64 0xc072c00000000000 else d64 0, d64 0) c := Da.mono q (by rw [zero_div, zero_mul])
  refine ⟨?_, by rw [e]; exact (T hl cc).trans (by norm_num)⟩
  have c3 : |c| = if t then 300 else 0 := by rw [hc]; split_ifs <;> norm_num [abs_of_neg]
  have l2 : |Real.logb 2 (X * s300 t)| ≤ |Real.logb 2 X| + |c| := by
    have := abs_sub (Real.logb 2 X) c
    rwa [show Real.logb 2 X - c = Real.logb 2 (X * s300 t) by rw [e]; ring] at this
  have a := (Da.add h q' (by linarith only [hl, big, h89, (by norm_num : (1 : ℝ) / 2 ^ 89 ≤ 1)]) (by linarith only [cc, big])).1
  rw [← e] at a
  refine a.mono ?_
  have c4 : (if t then (900 : ℝ) else 0) = 3 * |c| := by rw [c3]; split_ifs <;> norm_num
  rw [c4]
  linarith only [l2, h89, (by norm_num : (1 : ℝ) / 2 ^ 89 ≤ 1), abs_nonneg c]

/-- `log2(1 - y)` for the exponent: `y` a pair, `x` one of `1 - y`, `xt`: `x` is below `2^-800`. -/
noncomputable def lxP (b xt : Bool) (y x : Pair) : Pair := if y.1 < d64 0x3eb0000000000000 then lg1m b y else m300 xt (lg2 b x)

/-- `log2 x` is as exact as `frE_spec` needs it. -/
theorem lxP_spec (b xt : Bool) {y x : Pair} {k j Y a : ℝ} (hy : Dw k y Y) (ny : Nm y) (hx : Dw j x ((1 - Y) * s300 xt)) (nx : Nm x) (k0 : 0 ≤ k)
    (hk : k ≤ 2 ^ 8) (hj : j ≤ 2 ^ 4)
    (Y0 : 1 / 2 ^ 885 ≤ Y) (Y1 : Y < 1) (rX : Rg ((1 - Y) * s300 xt)) (a0 : 0 ≤ a) (aY : a * Y ≤ 1501)
    (aX : |Real.logb 2 (1 - Y)| * a ≤ 2 ^ 22) (ht : xt = true → 1 ≤ |Real.logb 2 (1 - Y)|) :
    ∃ e, Da e (lxP b xt y x) (Real.logb 2 (1 - Y)) ∧ e ≤ |Real.logb 2 (1 - Y)| / 2 ^ 60 ∧ e * a ≤ 1 / 2 ^ 59 ∧ 1 / 2 ^ 885 ≤ |Real.logb 2 (1 - Y)| := by
  have y0 : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have x0 : 0 < 1 - Y := by linarith only [Y1]
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3eb0000000000000) (q := 1 / 2 ^ 20) (by decide +kernel)
  have l0 := Mathri.Real.log2_pos
  have l1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hd := (Dw.head hy (hk.trans (by norm_num))).2.2
  rw [abs_of_pos y0] at hd
  have hd := abs_le.1 hd
  have low : Y ≤ |Real.logb 2 (1 - Y)| := by
    have := Real.log_le_sub_one_of_pos x0
    have n : Real.logb 2 (1 - Y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [this, y0]) l0.le
    rw [abs_of_nonpos n, Real.logb, ← neg_div, le_div_iff₀ l0]
    linarith only [this, mul_le_mul_of_nonneg_left l1 y0.le]
  have big : (1 : ℝ) ≤ 2 ^ 890 := one_le_pow₀ (by norm_num)
  unfold lxP
  have lt := Mathri.F64.lt_iff hy.fh f1
  split_ifs with c
  · have c' : val y.1 < 1 / 2 ^ 20 := by have := lt.1 c; rw [v1] at this; push_cast at this; exact this
    have Y2 : Y ≤ 1 / 2 ^ 20 + 1 / 2 ^ 60 := by
      have e := hy.err
      have n : |val y.2| ≤ |val y.1| / 2 ^ 53 := ny
      rw [abs_of_pos y0] at e
      have h0 : 0 < val y.1 := by linarith only [hd.1, y0]
      rw [abs_of_pos h0] at n
      have k' : k / 2 ^ 100 * Y ≤ 1 / 2 ^ 80 * 1 := mul_le_mul (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hk]) Y1.le y0.le (by positivity)
      linarith only [(abs_le.1 e).1, (abs_le.1 n).2, k', c']
    obtain ⟨h, -⟩ := lg1m_spec b hy ny (hk.trans (by norm_num)) k0 (le_trans (by norm_num) Y0) Y2
    have up : |Real.logb 2 (1 - Y)| ≤ 146 / 100 * Y := by
      have := Real.one_sub_inv_le_log_of_pos x0
      have n : Real.logb 2 (1 - Y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [Real.log_le_sub_one_of_pos x0, y0]) l0.le
      have l2 : 6931 / 10000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have i : (1 - Y)⁻¹ ≤ 1 + 1001 / 1000 * Y := by
        rw [inv_eq_one_div, div_le_iff₀ x0]
        have := mul_nonneg y0.le (by linarith only [Y2, (by norm_num : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 60 ≤ 1 / 10000)] : 0 ≤ 1 / 1000 - 1001 / 1000 * Y)
        linarith only [this]
      rw [abs_of_nonpos n, Real.logb, ← neg_div, div_le_iff₀ l0]
      have := mul_le_mul_of_nonneg_left l2 y0.le
      linarith only [this, i, Real.one_sub_inv_le_log_of_pos x0, y0]
    have kk : (k + 3 * 2 ^ 28 + 3) / 2 ^ 100 ≤ 301 / 100 / 2 ^ 72 := by
      rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]
    have an : 0 ≤ |Real.logb 2 (1 - Y)| := abs_nonneg _
    refine ⟨_, h, ?_, ?_, Y0.trans low⟩
    · exact (mul_le_mul_of_nonneg_right kk an).trans (by linarith only [an])
    · have h1 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right kk an).trans (mul_le_mul_of_nonneg_left up (by positivity))) a0
      linarith only [h1, aY]
  · have c' : 1 / 2 ^ 20 ≤ val y.1 := by have := not_lt.1 (fun h => c (lt.2 h)); rw [v1] at this; push_cast at this; exact this
    have Y2 : 1 / 2 ^ 21 ≤ Y := by linarith only [hd.2, c', Y1, (by norm_num : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2 ^ 22), y0]
    obtain ⟨h, h2⟩ := lg300_spec b xt hx nx x0 rX (hj.trans (by norm_num))
    refine ⟨_, h, ?_, ?_, Y0.trans low⟩
    · have : (if xt then (900 : ℝ) else 0) ≤ 900 := by split_ifs <;> norm_num
      linarith only [low, Y2, this, hj]
    · have t9 : (if xt then (900 : ℝ) else 0) * a ≤ 900 * 2 ^ 22 := by
        split_ifs with c
        · have := mul_le_mul_of_nonneg_right (ht c) a0
          linarith only [this, aX]
        · rw [zero_mul]; positivity
      have jj := mul_le_mul_of_nonneg_right hj a0
      have : a * (1 / 2 ^ 21) ≤ 1501 := (mul_le_mul_of_nonneg_left Y2 a0).trans aY
      linarith only [this, t9, jj, aX]

end Mathri.Special.BetaincReg.F64
