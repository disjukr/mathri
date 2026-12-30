/-
`(a + b)·x - A` as a pair, for the binary64 `betainc_reg` with both parameters at least 8 (`A = a`: `b·x - a·(1 - x)`), within `2^-100` of its
value (relative) however far the terms cancel (`dfD_spec`): `a + b` is an exact pair `r`, and where `r.1·x` cancels `A` deeply their difference is exact; what
is left are three terms, whose sum has a small relative error in two steps (`core`).
-/
module

public import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem T' {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a - c| ≤ A + C := (abs_sub _ _).trans (add_le_add h1 h2)

/-- What 2Sum gives: an exact sum, whose error is zero where the terms cancel to a quarter. -/
structure Ts (a b s e : ℝ) : Prop where
  sum : s + e = a + b
  err : |e| ≤ |s| / 2 ^ 53
  big : e = 0 ∨ |a| ≤ 4 * |s| ∧ |b| ≤ 4 * |s|

theorem t2s_x {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 899) (hb : |val b| ≤ 2 ^ 899) :
    Fin64 (t2s a b).1 ∧ Fin64 (t2s a b).2 ∧ Ts (val a) (val b) (val (t2s a b).1) (val (t2s a b).2) := by
  have B : (2 : ℝ) ^ 899 * 2 = 2 ^ 900 := by norm_num
  have B0 : (0 : ℝ) < 2 ^ 899 := by positivity
  obtain ⟨f1, f2, v, e⟩ := t2s_spec fa fb (by linarith only [ha, B, B0]) (by linarith only [hb, B, B0])
  have r := sum_rel (onGrid_val fa) (onGrid_val fb)
  rw [← v] at r
  generalize val (t2s a b).1 = s at *
  generalize val (t2s a b).2 = q at *
  have eq : q = -(s - (val a + val b)) := by linarith only [e]
  have er : |q| ≤ |s| / 2 ^ 53 := by rw [eq, abs_neg]; exact r
  refine ⟨f1, f2, e, er, ?_⟩
  have ga := onGrid_val fa
  have gb := onGrid_val fb
  generalize val a = x at *
  generalize val b = y at *
  -- an exact sum where one term is large
  have ex : ∀ {x y : ℝ}, OnGrid x → OnGrid y → s = Model.roundAt fmt (x + y) → s + q = x + y → 4 * |s| < |x| → q = 0 := by
    intro x y gx gy v e h
    have h1 : |x + y| ≤ 1 / 2 * |x| := by
      rw [← e]; refine (T le_rfl er).trans ?_
      linarith only [h, abs_nonneg s, abs_nonneg x]
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have g : Model.roundAt fmt (x + y) = x + y := by
      rcases le_total 0 x with c | c
      · rw [abs_of_nonneg c] at h2 h3
        have := sterbenz gx (onGrid_neg gy) (by linarith only [h2, h3]) (by linarith only [h2, h3])
        rwa [sub_neg_eq_add] at this
      · rw [abs_of_nonpos c] at h2 h3
        have := sterbenz gy (onGrid_neg gx) (by linarith only [h2, h3]) (by linarith only [h2, h3])
        rwa [sub_neg_eq_add, add_comm y x] at this
    linarith only [v, g, e]
  by_cases h1 : |x| ≤ 4 * |s|
  · by_cases h2 : |y| ≤ 4 * |s|
    · exact .inr ⟨h1, h2⟩
    · exact .inl (ex gb ga (by rw [v, add_comm]) (by rw [e, add_comm]) (not_le.1 h2))
  · exact .inl (ex ga gb v e (not_le.1 h1))

/-! ## The sum -/

private theorem head {a b s e W c : ℝ} (h : Ts a b s e) (hW : |a + b| ≤ c * W) (W0 : 0 ≤ c * W) : |s| ≤ (1 + 1 / 2 ^ 50) * (c * W) ∧
    |e| ≤ (1 + 1 / 2 ^ 50) * (c * W) / 2 ^ 53 := by
  have h1 : |s| ≤ |a + b| + |e| := by
    rw [show s = a + b - e by linarith only [h.sum]]; exact T' le_rfl le_rfl
  have h2 := h.err
  have h3 : |s| ≤ (1 + 1 / 2 ^ 50) * (c * W) := by
    have := abs_nonneg s
    norm_num at h2 ⊢; linarith only [h1, h2, hW, W0, this]
  exact ⟨h3, h2.trans (by gcongr)⟩

variable {ch cl vl gl u1 kh kl sh sl l1 l2 l3 : ℝ}

/-- One large term. -/
private theorem lows (k : Ts gl u1 kh kl) (s : Ts ch kh sh sl) (r1 : |l1 - (cl + vl)| ≤ 9 / 8 / 2 ^ 53 * |cl + vl|)
    (r2 : |l2 - (kl + l1)| ≤ 9 / 8 / 2 ^ 53 * |kl + l1|) (r3 : |l3 - (sl + l2)| ≤ 9 / 8 / 2 ^ 53 * |sl + l2|)
    (h1 : |cl| ≤ 8 / 2 ^ 53 * |ch|) (h2 : |vl| ≤ 8 / 2 ^ 53 * |ch|) (h3 : |gl| ≤ 8 / 2 ^ 53 * |ch|) (h4 : |u1| ≤ 8 / 2 ^ 53 * |ch|) :
    |sh + l3 - (ch + cl + vl + gl + u1)| ≤ 1 / 2 ^ 100 * |ch + cl + vl + gl + u1| := by
  obtain ⟨W, hW⟩ : ∃ W, W = |ch| := ⟨_, rfl⟩
  rw [← hW] at h1 h2 h3 h4
  have W0 : 0 ≤ W := by rw [hW]; exact abs_nonneg _
  obtain ⟨k1, k2⟩ := head (c := 16 / 2 ^ 53) (W := W) k ((T h3 h4).trans (le_of_eq (by ring))) (by positivity)
  obtain ⟨-, s2⟩ := head (c := 1 + 1 / 2 ^ 48) (W := W) s ((T hW.ge k1).trans (by norm_num; linarith only [W0])) (by positivity)
  have a1 : |cl + vl| ≤ 16 / 2 ^ 53 * W := (T h1 h2).trans (le_of_eq (by ring))
  have e1 := r1.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
  have b1 : |l1| ≤ 17 / 2 ^ 53 * W := by
    have := T e1 a1; rw [sub_add_cancel] at this; refine this.trans ?_; norm_num; linarith only [W0]
  have a2 : |kl + l1| ≤ 18 / 2 ^ 53 * W := (T k2 b1).trans (by norm_num; linarith only [W0])
  have e2 := r2.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
  have b2 : |l2| ≤ 19 / 2 ^ 53 * W := by
    have := T e2 a2; rw [sub_add_cancel] at this; refine this.trans ?_; norm_num; linarith only [W0]
  have a3 : |sl + l2| ≤ 21 / 2 ^ 53 * W := (T s2 b2).trans (by norm_num; linarith only [W0])
  have e3 := r3.trans (mul_le_mul_of_nonneg_left a3 (by positivity))
  have tot : |sh + l3 - (ch + cl + vl + gl + u1)| ≤ 62 / 2 ^ 106 * W := by
    rw [show sh + l3 - (ch + cl + vl + gl + u1) = (l3 - (sl + l2)) + (l2 - (kl + l1)) + (l1 - (cl + vl)) by linarith only [k.sum, s.sum]]
    refine (T (T e3 e2) e1).trans ?_
    norm_num; linarith only [W0]
  have low : 63 / 64 * W ≤ |ch + cl + vl + gl + u1| := by
    have t := T a1 (T h3 h4)
    have := abs_sub_abs_le_abs_sub ch (-(cl + vl + (gl + u1)))
    rw [abs_neg, sub_neg_eq_add, ← hW, show ch + (cl + vl + (gl + u1)) = ch + cl + vl + gl + u1 by ring] at this
    norm_num at t; linarith only [t, this, W0]
  refine tot.trans ?_
  norm_num at low ⊢; linarith only [low, W0]

/-- Tiny terms. -/
private theorem crude {m : ℝ} (k : Ts gl u1 kh kl) (s : Ts ch kh sh sl) (r1 : |l1 - (cl + vl)| ≤ 9 / 8 / 2 ^ 53 * |cl + vl|)
    (r2 : |l2 - (kl + l1)| ≤ 9 / 8 / 2 ^ 53 * |kl + l1|) (r3 : |l3 - (sl + l2)| ≤ 9 / 8 / 2 ^ 53 * |sl + l2|)
    (h0 : |ch| ≤ m) (h1 : |cl| ≤ m) (h2 : |vl| ≤ m) (h3 : |gl| ≤ m) (h4 : |u1| ≤ m) : |sh + l3 - (ch + cl + vl + gl + u1)| ≤ m := by
  have m0 := (abs_nonneg _).trans h0
  obtain ⟨k1, k2⟩ := head (c := 2) (W := m) k ((T h3 h4).trans (le_of_eq (by ring))) (by positivity)
  obtain ⟨-, s2⟩ := head (c := 4) (W := m) s ((T h0 k1).trans (by norm_num; linarith only [m0])) (by positivity)
  have a1 : |cl + vl| ≤ 2 * m := (T h1 h2).trans (le_of_eq (by ring))
  have e1 := r1.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
  have b1 := T e1 a1
  rw [sub_add_cancel] at b1
  have a2 := T k2 b1
  have e2 := r2.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
  have b2 := T e2 a2
  rw [sub_add_cancel] at b2
  have a3 := T s2 b2
  have e3 := r3.trans (mul_le_mul_of_nonneg_left a3 (by positivity))
  rw [show sh + l3 - (ch + cl + vl + gl + u1) = (l3 - (sl + l2)) + (l2 - (kl + l1)) + (l1 - (cl + vl)) by linarith only [k.sum, s.sum]]
  refine (T (T e3 e2) e1).trans ?_
  norm_num; linarith only [m0]

/-- **The sum of `t0 + t1 + u0 + u1 - A`.** -/
theorem core {A t0 t1 u0 vh gh : ℝ} (v : Ts t0 (-A) vh vl) (g : Ts vh t1 gh gl) (c : Ts gh u0 ch cl) (k : Ts gl u1 kh kl) (s : Ts ch kh sh sl)
    (r1 : |l1 - (cl + vl)| ≤ 9 / 8 / 2 ^ 53 * |cl + vl|) (r2 : |l2 - (kl + l1)| ≤ 9 / 8 / 2 ^ 53 * |kl + l1|)
    (r3 : |l3 - (sl + l2)| ≤ 9 / 8 / 2 ^ 53 * |sl + l2|) (x2 : l1 = 0 → l2 = kl) (x3 : sl = 0 → l3 = l2)
    (h1 : |t1| ≤ 5 / 4 / 2 ^ 53 * |t0|) (h2 : |u0| ≤ 5 / 4 / 2 ^ 53 * |t0|) (h3 : |u1| ≤ 5 / 4 / 2 ^ 53 * |u0| ∨ |u1| ≤ 1 / 2 ^ 300)
    (hA : 1 / 2 ^ 140 ≤ |A|) : |sh + l3 - (t0 + t1 + u0 + u1 - A)| ≤ 1 / 2 ^ 100 * |t0 + t1 + u0 + u1 - A| + 1 / 2 ^ 249 := by
  have e : t0 + t1 + u0 + u1 - A = ch + cl + vl + gl + u1 := by linarith only [v.sum, g.sum, c.sum]
  rw [e]
  have c0 := abs_nonneg ch
  have weak : ∀ {x y : ℝ}, x ≤ y → x ≤ y + 1 / 2 ^ 249 := fun h => h.trans (le_add_of_nonneg_right (by positivity))
  rcases v.big with hv | ⟨hv, hv'⟩
  · rcases c.big with hc | ⟨hg, hu⟩
    · -- three terms
      subst hv hc
      have z1 : l1 = 0 := by simpa using r1
      have z2 := x2 z1
      subst z2
      refine weak ?_
      rw [show ch + 0 + 0 + gl + u1 = sh + sl + l2 by linarith only [k.sum, s.sum], add_assoc, add_sub_add_left_eq_sub]
      rcases s.big with hs | ⟨-, hk⟩
      · rw [x3 hs, hs, zero_add, sub_self, abs_zero]; positivity
      · have q1 := k.err
        have q2 := s.err
        have q3 := T q2 q1
        have q4 := abs_sub_abs_le_abs_sub sh (-(sl + l2))
        rw [abs_neg, sub_neg_eq_add] at q4
        have q0 := abs_nonneg sh
        refine r3.trans ?_
        norm_num at q3 ⊢; linarith only [q3, q4, hk, q0]
    · subst hv
      have q1 := g.err
      have q2 : |cl| ≤ 8 / 2 ^ 53 * |ch| := by refine c.err.trans ?_; norm_num; linarith only [c0]
      have q3 : |gl| ≤ 8 / 2 ^ 53 * |ch| := by norm_num at q1 ⊢; linarith only [q1, hg, c0]
      rcases le_or_gt |u1| (8 / 2 ^ 53 * |ch|) with hh | hh
      swap
      · -- everything is tiny
        have h3' : |u1| ≤ 1 / 2 ^ 300 := h3.resolve_left fun h => absurd hh (not_lt.2 (by norm_num at h ⊢; linarith only [h, hu, c0]))
        have ct : |ch| ≤ 1 / 2 ^ 249 := by norm_num at hh h3' ⊢; linarith only [hh, h3']
        refine (crude k s r1 r2 r3 ct ?_ (by rw [abs_zero]; positivity) ?_ (h3'.trans (by norm_num))).trans (le_add_of_nonneg_left (by positivity))
        · norm_num at q2 ct ⊢; linarith only [q2, ct]
        · norm_num at q3 ct ⊢; linarith only [q3, ct]
      refine weak (lows k s r1 r2 r3 q2 ?_ q3 hh)
      rw [abs_zero]; positivity
  · obtain ⟨V, hV⟩ : ∃ V, V = |vh| := ⟨_, rfl⟩
    rw [← hV] at hv
    rw [abs_neg, ← hV] at hv'
    have V0 : 0 ≤ V := by rw [hV]; exact abs_nonneg _
    have p1 : |t1| ≤ 5 / 2 ^ 53 * V := by norm_num at h1 ⊢; linarith only [h1, hv]
    have p2 : |u0| ≤ 5 / 2 ^ 53 * V := by norm_num at h2 ⊢; linarith only [h2, hv]
    obtain ⟨g1, g2⟩ := head (c := 1 + 1 / 2 ^ 50) (W := V) g ((T hV.ge p1).trans (by norm_num; linarith only [V0])) (by positivity)
    have q := c.err
    have ve := v.err
    rw [← hV] at ve
    have low : 15 / 16 * V ≤ |ch| := by
      have := abs_sub_abs_le_abs_sub vh (-(t1 + u0 - gl - cl))
      rw [abs_neg, sub_neg_eq_add, ← hV, show vh + (t1 + u0 - gl - cl) = ch by linarith only [g.sum, c.sum]] at this
      have t := T' (T' (T p1 p2) g2) q
      norm_num at t; linarith only [t, this, V0, c0]
    refine weak (lows k s r1 r2 r3 ?_ ?_ ?_ ?_)
    · refine q.trans ?_; norm_num; linarith only [c0]
    · norm_num at ve ⊢; linarith only [ve, low, c0]
    · norm_num at g2 ⊢; linarith only [g2, low, V0]
    · rcases h3 with h3 | h3
      · norm_num at h3 p2 ⊢; linarith only [h3, p2, low, V0]
      · norm_num at h3 hA ⊢; linarith only [h3, hA, hv', low]

/-! ## The program -/

/-- `(a + c)·x - A`. -/
def dfD (b : Bool) (a c x A : Binary64) : Pair :=
  let r := t2s a c
  let t0 := r.1 * x
  let t1 := mulE b r.1 x t0
  let u0 := r.2 * x
  let u1 := mulE b r.2 x u0
  let v := t2s t0 (-A)
  let g := t2s v.1 t1
  let c := t2s g.1 u0
  let k := t2s g.2 u1
  let s := t2s c.1 k.1
  t2s s.1 (s.2 + (k.2 + (c.2 + v.2)))

variable {a c x A : Binary64}

private theorem big899 {r c : ℝ} (h : |r| ≤ c) (hc : c ≤ 2 ^ 898) : |r| ≤ 2 ^ 899 := h.trans (hc.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

private theorem ts_le {p q s e M : ℝ} (h : Ts p q s e) (h1 : |p| ≤ M) (h2 : |q| ≤ M) : |s| ≤ 3 * M ∧ |e| ≤ M := by
  have M0 := (abs_nonneg _).trans h1
  obtain ⟨a1, a2⟩ := head (c := 2) (W := M) h ((T h1 h2).trans (le_of_eq (by ring))) (by positivity)
  constructor
  · refine a1.trans ?_; norm_num; linarith only [M0]
  · refine a2.trans ?_; norm_num; linarith only [M0]

private theorem ad {p q : Binary64} {M N : ℝ} (fp : Fin64 p) (fq : Fin64 q) (h1 : |val p| ≤ M) (h2 : |val q| ≤ N) (hM : M + N ≤ 2 ^ 898) :
    Fin64 (p + q) ∧ |val (p + q) - (val p + val q)| ≤ 9 / 8 / 2 ^ 53 * |val p + val q| ∧ val (p + q) = Model.roundAt fmt (val p + val q) ∧
      |val (p + q)| ≤ 2 * (M + N) := by
  have h := T h1 h2
  obtain ⟨f, v, -, r⟩ := add_rel fp fq (h.trans (hM.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, r, v, ?_⟩
  have := T r h
  rw [sub_add_cancel] at this
  have z := abs_nonneg (val p + val q)
  norm_num at this ⊢; linarith only [this, h, z]

/-- **`d`.** -/
theorem dfD_spec (b : Bool) (fa : Fin64 a) (fc : Fin64 c) (fx : Fin64 x) (fA : Fin64 A) (a0 : 0 < val a) (a1 : val a ≤ 2 ^ 624) (c0 : 0 < val c)
    (c1 : val c ≤ 2 ^ 624) (ac : 8 ≤ val a + val c) (x0 : 1 / 2 ^ 820 ≤ val x) (x1 : val x ≤ 2 ^ 260) (A0 : 1 / 2 ^ 140 ≤ val A) (A1 : val A ≤ 2 ^ 890) :
    Da (1 / 2 ^ 100 * |(val a + val c) * val x - val A| + 1 / 2 ^ 248) (dfD b a c x A) ((val a + val c) * val x - val A) ∧ Nm (dfD b a c x A) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have ax : |val x| = val x := abs_of_pos xp
  have P1 : (2 : ℝ) ^ 624 ≤ 2 ^ 898 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fr, fr', hr⟩ := t2s_x fa fc (big899 (abs_of_pos a0).le (a1.trans P1)) (big899 (abs_of_pos c0).le (c1.trans P1))
  obtain ⟨R, hR⟩ : ∃ R, R = val (t2s a c).1 := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r, r = val (t2s a c).2 := ⟨_, rfl⟩
  have rs := hr.sum
  have re := hr.err
  rw [← hR, ← hr'] at rs re
  have R0 : 7 ≤ R := by
    by_contra h
    rcases le_total 0 R with h' | h'
    · rw [abs_of_nonneg h'] at re; have := (abs_le.1 re).2; norm_num at this; linarith only [this, rs, ac, h, h']
    · rw [abs_of_nonpos h'] at re; have := (abs_le.1 re).2; norm_num at this; linarith only [this, rs, ac, h']
  have aR : |R| = R := abs_of_pos (by linarith only [R0])
  rw [aR] at re
  have R1 : R ≤ 2 ^ 626 := by
    have := (abs_le.1 re).1
    norm_num at this a1 c1 ⊢; linarith only [this, rs, a1, c1]
  -- the products
  have z0 : 1 / 2 ^ 820 ≤ R * val x := by
    have := mul_le_mul_of_nonneg_right R0 xp.le
    linarith only [this, x0, xp]
  have z1 : R * val x ≤ 2 ^ 886 := (mul_le_mul R1 x1 xp.le (by positivity)).trans (by norm_num)
  have zp : 0 < R * val x := lt_of_lt_of_le (by positivity) z0
  have aZ : |R * val x| = R * val x := abs_of_pos zp
  have K1 : (1 : ℝ) / 2 ^ 895 ≤ 1 / 2 ^ 820 := by norm_num
  have K2 : (2 : ℝ) ^ 886 ≤ 2 ^ 895 := by norm_num
  have K3 : (2 : ℝ) ^ 626 ≤ 2 ^ 895 := by norm_num
  have K4 : (2 : ℝ) ^ 260 ≤ 2 ^ 895 := by norm_num
  have K5 : (1 : ℝ) / 2 ^ 895 ≤ 7 := by norm_num
  obtain ⟨ft0, ft1, vt1, et0⟩ := mulE_wide b fr fx (by rw [← hR, aR]; exact K5.trans R0) (by rw [← hR, aR]; exact R1.trans K3)
    (by rw [ax]; exact K1.trans x0) (by rw [ax]; exact x1.trans K4) (by rw [← hR, aZ]; exact K1.trans z0) (by rw [← hR, aZ]; exact z1.trans K2)
  have rx : |r * val x| ≤ R * val x / 2 ^ 53 := by
    rw [abs_mul, ax]
    have := mul_le_mul_of_nonneg_right re xp.le
    linarith only [this]
  have r2 : |r| ≤ 2 ^ 573 := re.trans (by norm_num at R1 ⊢; linarith only [R1])
  obtain ⟨fu0, -, eu0⟩ := op_mul fr' fx (by rw [← hr']; exact rx.trans (by norm_num at z1 ⊢; linarith only [z1]))
  have hu1 : Fin64 (mulE b (t2s a c).2 x ((t2s a c).2 * x)) ∧
      ((val (mulE b (t2s a c).2 x ((t2s a c).2 * x)) = r * val x - val ((t2s a c).2 * x) ∧
        |val ((t2s a c).2 * x) - r * val x| ≤ 9 / 8 / 2 ^ 53 * |r * val x|) ∨
       (|val (mulE b (t2s a c).2 x ((t2s a c).2 * x))| ≤ 1 / 2 ^ 302 ∧ |val ((t2s a c).2 * x)| ≤ 1 / 2 ^ 302 ∧ |r * val x| ≤ 1 / 2 ^ 302)) := by
    rcases le_or_gt |r * val x| (2 * 2 ^ 572 / 2 ^ 890) with h | h
    · obtain ⟨-, h1, h2, h3⟩ := mulE_tiny (M := 2 ^ 572) b fr' fx (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        (by rw [← hr']; exact r2.trans (by norm_num)) (by rw [ax]; exact x1.trans (by norm_num)) (by rw [← hr']; exact h)
      exact ⟨h2, .inr ⟨h3.trans (by norm_num), h1.trans (by norm_num), h.trans (by norm_num)⟩⟩
    · have r1 : 1 / 2 ^ 895 ≤ |r| := by
        by_contra hh
        rw [abs_mul, ax] at h
        have := mul_le_mul (not_le.1 hh).le x1 xp.le (by positivity)
        norm_num at this h; linarith only [this, h]
      obtain ⟨-, h2, h3, h4⟩ := mulE_wide b fr' fx (by rw [← hr']; exact r1) (by rw [← hr']; exact r2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        (by rw [ax]; exact K1.trans x0) (by rw [ax]; exact x1.trans K4) (by rw [← hr']; exact le_trans (by norm_num) h.le)
        (by rw [← hr']; exact rx.trans (by norm_num at z1 ⊢; linarith only [z1]))
      rw [← hr'] at h3 h4
      exact ⟨h2, .inl ⟨h3, h4⟩⟩
  obtain ⟨fu1, hu1⟩ := hu1
  have key : dfD b a c x A = let t0 := (t2s a c).1 * x
      let t1 := mulE b (t2s a c).1 x t0
      let u0 := (t2s a c).2 * x
      let u1 := mulE b (t2s a c).2 x u0
      let v := t2s t0 (-A)
      let g := t2s v.1 t1
      let c := t2s g.1 u0
      let k := t2s g.2 u1
      let s := t2s c.1 k.1
      t2s s.1 (s.2 + (k.2 + (c.2 + v.2))) := rfl
  rw [key]
  dsimp only
  rw [← hr'] at eu0
  rw [← hR] at vt1 et0
  generalize (t2s a c).1 * x = T0 at *
  generalize mulE b (t2s a c).1 x T0 = T1 at *
  generalize (t2s a c).2 * x = U0 at *
  generalize mulE b (t2s a c).2 x U0 = U1 at *
  -- sizes
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = R * val x := ⟨_, rfl⟩
  rw [← hZ] at z0 z1 zp aZ vt1 et0 rx
  rw [aZ] at et0
  have t0l : 63 / 64 * Z ≤ |val T0| := by
    have := (abs_le.1 et0).1
    have h := le_abs_self (val T0)
    norm_num at this; linarith only [this, h, zp]
  have t0u : |val T0| ≤ 2 ^ 887 := by
    have := abs_sub_abs_le_abs_sub (val T0) Z
    rw [aZ] at this
    norm_num at et0 z1 ⊢; linarith only [this, et0, z1, zp]
  have t1u : |val T1| ≤ 5 / 4 / 2 ^ 53 * |val T0| := by
    rw [vt1, abs_sub_comm]; norm_num at et0 ⊢; linarith only [et0, t0l, zp]
  have u0u : |val U0| ≤ 5 / 4 / 2 ^ 53 * |val T0| := by
    have := T eu0 (le_refl |r * val x|)
    rw [sub_add_cancel] at this
    have z0' : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 * Z := by refine le_trans ?_ (mul_le_mul_of_nonneg_left z0 (by positivity)); norm_num
    norm_num at this rx z0' ⊢; linarith only [this, rx, t0l, zp, z0']
  have u1u : |val U1| ≤ 5 / 4 / 2 ^ 53 * |val U0| ∨ |val U1| ≤ 1 / 2 ^ 300 := by
    rcases hu1 with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · left
      have := abs_sub_abs_le_abs_sub (r * val x) (val U0)
      rw [abs_sub_comm] at this
      have h0 := abs_nonneg (r * val x)
      rw [h1, abs_sub_comm]
      generalize r * val x = q at this h0 h2 ⊢
      norm_num at h2 ⊢; linarith only [this, h2, h0]
    · exact .inr (h1.trans (by norm_num))
  -- the products' errors in the result
  have tot : |val T0 + val T1 + val U0 + val U1 - val A - ((val a + val c) * val x - val A)| ≤ 1 / 2 ^ 299 := by
    rw [show val T0 + val T1 + val U0 + val U1 - val A - ((val a + val c) * val x - val A) = val U0 + val U1 - r * val x by rw [vt1, hZ, ← rs]; ring]
    rcases hu1 with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
    · rw [h1, show val U0 + (r * val x - val U0) - r * val x = 0 by ring, abs_zero]; positivity
    · refine (T' (T h2 h1) h3).trans ?_; norm_num
  have aA : |val (-A)| ≤ 2 ^ 890 := by rw [val_neg fA, abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) A0)]; exact A1
  have t0u' : |val T0| ≤ 2 ^ 890 := t0u.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t1u' : |val T1| ≤ 2 ^ 890 := t1u.trans (by norm_num at t0u ⊢; linarith only [t0u])
  have u0u' : |val U0| ≤ 2 ^ 890 := u0u.trans (by norm_num at t0u ⊢; linarith only [t0u])
  have u1u' : |val U1| ≤ 2 ^ 890 := by
    rcases u1u with h | h
    · exact h.trans (by norm_num at u0u' ⊢; linarith only [u0u'])
    · exact h.trans (by norm_num)
  have Q1 : (2 : ℝ) ^ 890 ≤ 2 ^ 898 := by norm_num
  have Q2 : 3 * (2 : ℝ) ^ 890 ≤ 2 ^ 898 := by norm_num
  have Q3 : 9 * (2 : ℝ) ^ 890 ≤ 2 ^ 898 := by norm_num
  have Q4 : 27 * (2 : ℝ) ^ 890 ≤ 2 ^ 898 := by norm_num
  have Q5 : 200 * (2 : ℝ) ^ 890 ≤ 2 ^ 898 := by norm_num
  have Qp : (0 : ℝ) < 2 ^ 890 := by positivity
  generalize (2 : ℝ) ^ 890 = m at *
  obtain ⟨fv, fv', hv⟩ := t2s_x ft0 (neg_fin fA) (big899 t0u' Q1) (big899 aA Q1)
  obtain ⟨v1, v2⟩ := ts_le hv t0u' aA
  obtain ⟨fg, fg', hg⟩ := t2s_x fv ft1 (big899 v1 Q2) (big899 t1u' Q1)
  obtain ⟨g1, g2⟩ := ts_le hg v1 (t1u'.trans (by linarith only [Qp]))
  obtain ⟨fc, fc', hc⟩ := t2s_x fg fu0 (big899 g1 (by linarith only [Q3])) (big899 u0u' Q1)
  obtain ⟨c1, c2⟩ := ts_le hc g1 (u0u'.trans (by linarith only [Qp]))
  obtain ⟨fk, fk', hk⟩ := t2s_x fg' fu1 (big899 g2 Q2) (big899 u1u' Q1)
  obtain ⟨k1, k2⟩ := ts_le hk g2 (u1u'.trans (by linarith only [Qp]))
  obtain ⟨fs, fs', hs⟩ := t2s_x fc fk (big899 c1 (by linarith only [Q4])) (big899 k1 (by linarith only [Q3]))
  obtain ⟨s1, s2⟩ := ts_le hs c1 (k1.trans (by linarith only [Qp]))
  obtain ⟨f1, r1, y1, b1⟩ := ad fc' fv' (c2.trans (by linarith only [Qp])) (v2.trans le_rfl) (M := 9 * m) (N := m) (by linarith only [Q5, Qp])
  obtain ⟨f2, r2', y2, b2⟩ := ad fk' f1 k2 b1 (by linarith only [Q5, Qp])
  obtain ⟨f3, r3, y3, b3⟩ := ad fs' f2 s2 b2 (by linarith only [Q5, Qp])
  rw [val_neg fA] at hv
  have C := core hv hg hc hk hs r1 r2' r3 (fun h => by rw [y2, h, add_zero, roundAt_of_onGrid (onGrid_val fk')])
    (fun h => by rw [y3, h, zero_add, roundAt_of_onGrid (onGrid_val f2)]) t1u u0u u1u (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) A0)]; exact A0)
  obtain ⟨fd, fd', hd⟩ := t2s_x fs f3 (big899 s1 (by linarith only [Q5, Qp])) (big899 b3 (by linarith only [Q5, Qp]))
  refine ⟨⟨fd, fd', hd.err.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)), ?_⟩, hd.err⟩
  rw [hd.sum]
  generalize val T0 + val T1 + val U0 + val U1 - val A = I at C tot
  generalize (val a + val c) * val x - val A = J at tot ⊢
  have h := T C tot
  rw [sub_add_sub_cancel] at h
  have h' := T tot (le_refl |J|)
  rw [sub_add_cancel] at h'
  norm_num at h h' ⊢; linarith only [h, h']

end Mathri.Special.BetaincReg.F64
