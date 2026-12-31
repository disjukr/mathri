/-
`smrF`, `(log p - log I)/a`: with `λ = log(1+g)/a` the logarithm of the series (`ls_near`), the program's value is within `2^-32` of
`K - log x - λ` (`smr_near`), and `S1`: within `2^-31` of `(log p - log I)/a` for `b ≥ 1`, `2^-29` for all `b` (`s1_near`).
-/
module

public import Mathri.Special.BetaincInv.F32.SK
public import Mathri.Special.BetaincInv.F32.STree
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincInv.F32.SLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- What is known of the argument `x` and of the target. -/
structure SRg (A B X V W : Binary64) (a b x p : ℝ) : Prop extends SAr A B X a b x where
  b1 : b ≤ 2 ^ 128
  ga : G24 a
  gb : G24 b
  P : PIn V W p

variable {A B X V W : Binary64} {a b x p : ℝ}

/-- `log x`. -/
private theorem lx_near (h : SAr A B X a b x) : Fin64 (lg0F X) ∧ |val (lg0F X) - Real.log x| ≤ 28800 / 2 ^ 52 ∧ -(1033 / 10) ≤ Real.log x ∧ Real.log x ≤ 0 := by
  have xp := h.xp
  have l2 := Real.log_two_lt_d9
  have q := abs_le.1 h.X.2.2
  norm_num at q
  have x1 : (1 - 1 / 2 ^ 50) * x ≤ val X := by norm_num; linarith only [q.1, xp]
  have X0 : 1 / 2 ^ 400 ≤ val X :=
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left h.x0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50))).trans x1
  obtain ⟨F, e, -⟩ := lg0F_near h.X.1 X0
  have lo : -(1033 / 10) ≤ Real.log x := by
    have := Real.log_le_log (by positivity) h.x0
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at this
    push_cast at this; linarith only [this, l2]
  have hi := Real.log_nonpos xp.le (by linarith only [h.x1])
  have lp := log_lip (m := (1 - 1 / 2 ^ 50) * x) (s := val X) (t := x) (by positivity) x1 (by norm_num; linarith only [xp])
  have lp2 : |Real.log (val X) - Real.log x| ≤ 2 / 2 ^ 52 := by
    refine lp.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := h.X.2.2
    norm_num at this ⊢; linarith only [this, xp]
  refine ⟨F, ?_, lo, hi⟩
  have t1 : (21 / 10 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := by norm_num
  have s1 := abs_sub_le (val (lg0F X)) (Real.log (val X)) (Real.log x)
  have s2 := abs_sub_abs_le_abs_sub (Real.log (val X)) (Real.log x)
  rw [abs_of_nonpos hi] at s2
  generalize (21 / 10 : ℝ) / 2 ^ 1070 = t at *
  norm_num at t1 lp2 e ⊢; linarith only [t1, lp2, e, s1, s2, lo]

/-- `λ`: the logarithm of the series over `a`. -/
theorem ls_near {Q : Binary64} {a g g0 : ℝ} (hA : Fin64 A ∧ val A = a) (a0 : 1 / 2 ^ 149 ≤ a) (a2 : a ≤ 2) (hQ : Ab 460 Q g (9 * a)) (g1 : g ≤ 3 / 2)
    (h0 : 1 / 32 ≤ g0) (h1 : g0 ≤ 1 / 2) (hg : g0 + 1 / 2 ^ 30 ≤ 1 + g) :
    |Real.log (1 + g) / a| ≤ 9 * (1 / g0) ∧ Fin64 (lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1)) / A) ∧
      |val (lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1)) / A) - Real.log (1 + g) / a| ≤
        (283 * |Real.log (1 + g) / a| + 6850 * (1 / g0) + 55 * (1 / g0) ^ 2 + 3) / 2 ^ 52 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have gp : 0 < g0 := by linarith only [h0]
  set i := 1 / g0 with hi
  have i0 : 0 < i := by positivity
  have i2 : 2 ≤ i := by rw [hi, le_div_iff₀ gp]; linarith only [h1]
  have i32 : i ≤ 32 := by rw [hi, div_le_iff₀ gp]; linarith only [h0]
  obtain ⟨fQ, bQ, eQ⟩ := hQ
  push_cast at eQ
  have L1 : |Real.log (1 + g)| ≤ 9 * a * i := by
    have := log_lip (m := g0) (s := 1 + g) (t := 1) gp (by linarith only [hg, (by positivity : (0 : ℝ) < 1 / 2 ^ 30)]) (by linarith only [h1])
    rw [Real.log_one, sub_zero, add_sub_cancel_left, div_eq_mul_one_div] at this
    exact this.trans (mul_le_mul_of_nonneg_right bQ i0.le)
  have q := abs_le.1 eQ
  have Q1 : g0 ≤ 1 + val Q := by have := q.1; norm_num at this hg; linarith only [this, hg, a2]
  have Q2 : val Q ≤ 2 := by have := q.2; norm_num at this; linarith only [this, g1, a2]
  obtain ⟨F, k⟩ := lg1p_near (P := Q) fQ h0 h1 Q1 Q2
  have e : logF true Q Q = lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1)) := by simp only [logF, ite_true]
  rw [e] at F k
  have L2 : |Real.log (1 + val Q) - Real.log (1 + g)| ≤ 4140 / 2 ^ 52 * (a * i) := by
    have := log_lip (m := g0) (s := 1 + val Q) (t := 1 + g) gp Q1 (by linarith only [hg, (by positivity : (0 : ℝ) < 1 / 2 ^ 30)])
    rw [add_sub_add_left_eq_sub, div_eq_mul_one_div] at this
    refine this.trans ((mul_le_mul_of_nonneg_right eQ i0.le).trans (le_of_eq (by ring)))
  have Q3 : |val Q| ≤ 9001 / 1000 * a := by
    have := abs_sub_abs_le_abs_sub (val Q) g; norm_num at eQ; linarith only [this, eQ, bQ, ap]
  have ai : 0 ≤ a * i := by positivity
  have ai2 : a * i ≤ 64 := by have := mul_le_mul a2 i32 i0.le (by norm_num); linarith only [this]
  have l0 := abs_nonneg (Real.log (1 + g))
  rw [← hi] at k
  set d := 6845 * i + 55 * i ^ 2 with hd
  have i3 : i ^ 2 ≤ 32 * i := by rw [pow_two]; exact mul_le_mul_of_nonneg_right i32 i0.le
  have k2 : |val (lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1))) - Real.log (1 + g)| ≤ 281 / 2 ^ 52 * |Real.log (1 + g)| + d / 2 ^ 52 * a + 1 / 2 ^ 900 := by
    have s1 := abs_sub_le (val (lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1)))) (Real.log (1 + val Q)) (Real.log (1 + g))
    have s2 := abs_sub_abs_le_abs_sub (Real.log (1 + val Q)) (Real.log (1 + g))
    have m := mul_le_mul_of_nonneg_left Q3 (by positivity : 0 ≤ 300 * i + 6 * i ^ 2)
    have t : (1 : ℝ) / 2 ^ 1040 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have ai3 : 0 ≤ a * i ^ 2 := by positivity
    generalize (1 : ℝ) / 2 ^ 1040 = z at *
    generalize (1 : ℝ) / 2 ^ 900 = z' at *
    rw [hd]
    norm_num at k L2 ⊢; linarith only [k, L2, s1, s2, m, t, ai, ai3, l0]
  obtain ⟨f, r⟩ := divA hA F a0 k2 (by norm_num) (by norm_num) (by positivity) (by rw [hd]; norm_num; linarith only [i3, i32])
    (L1.trans (by norm_num; linarith only [ai2]))
  refine ⟨?_, f, r.trans ?_⟩
  · rw [abs_div, abs_of_pos ap, div_le_iff₀ ap]; exact L1.trans (le_of_eq (by ring))
  · have := abs_nonneg (Real.log (1 + g) / a)
    rw [hd]; norm_num; linarith only [this, i0]

/-- A rounded difference, sizes up to `2^170`. -/
private theorem subE {S T : Binary64} {s t e : ℝ} (fS : Fin64 S) (fT : Fin64 T) (h : |val S - val T - (s - t)| ≤ e) (he : e ≤ |s - t| / 2 ^ 20 + 1) (hs : |s - t| ≤ 2 ^ 170) :
    Fin64 (S - T) ∧ |val (S - T) - (s - t)| ≤ e + (|s - t| + 1) / 2 ^ 52 := by
  have q := abs_sub_abs_le_abs_sub (val S - val T) (s - t)
  have s0 := abs_nonneg (s - t)
  have f := sub_fin fS fT (by
    refine le_trans (b := (2 : ℝ) ^ 200) (by norm_num at he hs ⊢; linarith only [q, h, he, hs, s0]) ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨f, ?_⟩
  rw [sub_val f]
  have r := roundAt_err (val S - val T)
  have η1 : η ≤ 1 / 2 ^ 100 := by norm_num [η]
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at r
  have k := abs_sub_le (Model.roundAt fmt (val S - val T)) (val S - val T) (s - t)
  generalize η = g at *
  norm_num at he r η1 ⊢; linarith only [k, r, q, η1, h, he, s0]

/-- The value of the program against its own exact form. -/
private theorem smr_near (f : Bool) (h : SRg A B X V W a b x p) {g0 : ℝ} (h0 : 1 / 32 ≤ g0) (h1 : g0 ≤ 1 / 2) (hg : g0 + 1 / 2 ^ 30 ≤ a * ib a b x 26)
    (hg2 : a * ib a b x 26 ≤ 5 / 2) :
    ∃ m r : ℝ, IsM a b m ∧ (0 ≤ Real.log (cK b) ∧ Real.log (cK b) ≤ 90 ∧ (b < 2 → Real.log (cK b) ≤ 3)) ∧
      r = Real.log (thK a b p) / a - m - Real.log x - Real.log (a * ib a b x 26) / a ∧
      Fin64 (smrF A X (kF A B V W) (treeF f A B X) (cN 1 + treeF f A B X)) ∧
      |val (smrF A X (kF A B V W) (treeF f A B X) (cN 1 + treeF f A B X)) - r| ≤
        (1410 * |r| + 183000 + 1040 * Real.log (cK b) + 22200 * (1 / g0) + 55 * (1 / g0) ^ 2) / 2 ^ 52 := by
  have ap := h.ap
  have bp := h.bp
  have xp := h.xp
  obtain ⟨m, hM, hm, hc, L160, fK, eK⟩ := kF_near h.P h.A h.B h.ga h.gb h.a0 h.a2 h.b0 h.b1
  obtain ⟨fX, eX, x0, x1⟩ := lx_near h.toSAr
  have T := tree_near f h.toSAr
  obtain ⟨La, fL, eL⟩ := ls_near h.A h.a0 h.a2 T (by linarith only [hg2]) h0 h1 (by rw [add_sub_cancel]; exact hg)
  rw [add_sub_cancel] at La eL
  refine ⟨m, _, hM, hc, rfl, ?_⟩
  -- `log x + log c`
  have xc : -(1013 / 10) ≤ Real.log x + Real.log (cK b) ∧ Real.log x + Real.log (cK b) ≤ 3 := by
    have c8 : 8 ≤ cK b := by unfold cK; split_ifs with c; exacts [by linarith only [bp], not_lt.1 c]
    have c0 : 0 < cK b := by linarith only [c8]
    have l20 := Real.log_two_gt_d9
    constructor
    · have := Real.log_le_log (by norm_num) c8
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
      push_cast at this; linarith only [this, x0, l20]
    · rw [← Real.log_mul xp.ne' c0.ne']
      have b8 : x * cK b ≤ 8 := by
        have : cK b ≤ b + 8 := by unfold cK; split_ifs <;> linarith only
        refine (mul_le_mul_of_nonneg_left this xp.le).trans ?_
        linarith only [h.bx, h.x1]
      have := Real.log_le_log (mul_pos xp c0) b8
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
      push_cast at this; linarith only [this, Real.log_two_lt_d9]
  obtain ⟨c0, c1, -⟩ := hc
  have i2 : 2 ≤ 1 / g0 := by rw [le_div_iff₀ (by linarith only [h0])]; linarith only [h1]
  have i32 : 1 / g0 ≤ 32 := by rw [div_le_iff₀ (by linarith only [h0])]; linarith only [h0]
  have i3 : (1 / g0) ^ 2 ≤ 32 * (1 / g0) := by rw [pow_two]; exact mul_le_mul_of_nonneg_right i32 (by linarith only [i2])
  have i4 := sq_nonneg (1 / g0)
  unfold smrF
  set l := Real.log (thK a b p) / a
  set lc := Real.log (cK b)
  set lx := Real.log x
  set ls := Real.log (a * ib a b x 26) / a
  set i := 1 / g0
  have l0 := abs_nonneg l
  have ls0 := abs_nonneg ls
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  -- `|l|` against the result
  have B1 : |l| ≤ |l - m - lx - ls| + 105 + |ls| := by
    have q1 := abs_add_le (l - m - lx - ls) (m + lx + ls)
    have q2 := abs_add_le (m + lx) ls
    have q3 : |m + lx| ≤ 105 := by rw [abs_le]; constructor <;> linarith only [m1, m2, xc.1, xc.2]
    rw [show l - m - lx - ls + (m + lx + ls) = l by ring] at q1
    linarith only [q1, q2, q3]
  have B2 : |l - m - lx| ≤ |l - m - lx - ls| + |ls| := by
    have := abs_add_le (l - m - lx - ls) ls; rwa [sub_add_cancel] at this
  have B3 : |l - m - lx| ≤ |l| + 105 := by
    have q1 := abs_sub l (m + lx)
    rw [show l - (m + lx) = l - m - lx by ring] at q1
    have q3 : |m + lx| ≤ 105 := by rw [abs_le]; constructor <;> linarith only [m1, m2, xc.1, xc.2]
    linarith only [q1, q3]
  have B4 : |l - m - lx - ls| ≤ |l| + 105 + |ls| := (abs_sub _ _).trans (by linarith only [B3])
  obtain ⟨f1, e1⟩ := subE (s := l - m) (t := lx) (e := (1402 * |l| + 1030 * lc + 34300) / 2 ^ 52) fK fX (by
      rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ((add_le_add eK eX).trans (le_of_eq (by ring))))
    (by
      have q : |l| ≤ |l - m - lx| + 105 := by
        have q1 := abs_add_le (l - m - lx) (m + lx)
        have q3 : |m + lx| ≤ 105 := by rw [abs_le]; constructor <;> linarith only [m1, m2, xc.1, xc.2]
        rw [show l - m - lx + (m + lx) = l by ring] at q1
        linarith only [q1, q3]
      norm_num; linarith only [q, c1, l0]) (B3.trans (by norm_num at L160 ⊢; linarith only [L160]))
  obtain ⟨f2, e2⟩ := subE (s := l - m - lx) (t := ls)
    (e := (1402 * |l| + 1030 * lc + 34300) / 2 ^ 52 + (|l - m - lx| + 1) / 2 ^ 52 + (283 * |ls| + 6850 * i + 55 * i ^ 2 + 3) / 2 ^ 52) f1 fL (by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add e1 eL))
    (by norm_num; linarith only [B1, B2, La, i32, i3, c1, abs_nonneg (l - m - lx - ls)]) (B4.trans (by norm_num at L160 ⊢; linarith only [L160, La, i32]))
  refine ⟨f2, e2.trans ?_⟩
  norm_num
  linarith only [B1, B2, La, c0, abs_nonneg (l - m - lx - ls), i2]

/-- **S1.** -/
theorem s1_near (f : Bool) (h : SRg A B X V W a b x p) :
    let R := smrF A X (kF A B V W) (treeF f A B X) (cN 1 + treeF f A B X)
    let L := (Real.log p - Real.log (betainc a b x)) / a
    Fin64 R ∧ |val R - L| ≤ 1 / 2 ^ 29 + 1 / 2 ^ 40 * |L| ∧ (1 ≤ b → |val R - L| ≤ 1 / 2 ^ 31 + 1 / 2 ^ 40 * |L|) := by
  intro R L
  have ap := h.ap
  have bp := h.bp
  have xp := h.xp
  have x1 : x < 1 := by linarith only [h.x1]
  have JB := jr_bd ap bp xp h.x1 h.r
  have J0 : 0 < jr a b x := lt_of_lt_of_le (by norm_num) JB.1
  obtain ⟨G0, T1, T2⟩ := ser_log ap h.a2 bp xp h.x1 h.r
  have R1 := (ser_rel ap bp xp h.x1 h.r).1
  have RG : |jr a b x - a * ib a b x 26| ≤ 1 / 2 ^ 28 * jr a b x := by
    refine R1.trans (mul_le_mul_of_nonneg_right ?_ J0.le)
    norm_num; linarith only [h.a2]
  obtain ⟨g1, g2⟩ := abs_le.1 RG
  -- the truncation over `a`, and the real sum
  have fin : ∀ {m r τ : ℝ}, IsM a b m → r = Real.log (thK a b p) / a - m - Real.log x - Real.log (a * ib a b x 26) / a →
      |Real.log (a * ib a b x 26) - Real.log (jr a b x)| ≤ a * τ → |r - L| ≤ 9 / 10 / 2 ^ 32 + 1 / 2 ^ 36 + τ := fun {m r τ} hM hr ht => by
    have q := (sres_real ap bp xp h.P.p0 J0 hM).2
    rw [abs_sub_comm] at q
    have t : |Real.log (a * ib a b x 26) / a - Real.log (jr a b x) / a| ≤ τ := by
      rw [← sub_div, abs_div, abs_of_pos ap, div_le_iff₀ ap]; exact ht.trans (le_of_eq (mul_comm _ _))
    have s := abs_add_le (r - (Real.log (thK a b p) / a - m - Real.log x - Real.log (jr a b x) / a)) ((Real.log (thK a b p) / a - m - Real.log x - Real.log (jr a b x) / a) - L)
    rw [sub_add_sub_cancel] at s
    refine s.trans ?_
    rw [hr, sub_sub_sub_cancel_left, abs_sub_comm (Real.log (jr a b x) / a)]
    linarith only [q, t]
  have G5 : a * ib a b x 26 ≤ 5 / 2 := by norm_num at g1; linarith only [g1, JB.2]
  have L0 := abs_nonneg L
  obtain ⟨m, r, hM, hc, hr, fR, eR⟩ := smr_near f h (g0 := 1 / 21) (by norm_num) (by norm_num) (by norm_num at g2 ⊢; linarith only [g2, JB.1]) G5
  refine ⟨fR, ?_, fun b1 => ?_⟩
  · have k := fin hM hr T1
    have s1 := abs_sub_le (val R) r L
    have s2 := abs_sub_abs_le_abs_sub r L
    change |val R - r| ≤ _ at eR
    norm_num at eR k ⊢
    linarith only [eR, k, s1, s2, hc.2.1, L0]
  · by_cases b2 : b < 2
    · -- `J ≥ 1 - x`
      have J1 : 1023 / 2048 ≤ jr a b x := by
        refine le_trans ?_ (jr_ge1 ap b1 xp x1)
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith only [x1] : 0 < 1 - x) (by linarith only [xp]) (by linarith only [b2] : b - 1 ≤ 1)
        rw [Real.rpow_one] at this; linarith only [this, h.x1]
      obtain ⟨m, r, hM, hc, hr, -, eR⟩ := smr_near f h (g0 := 49 / 100) (by norm_num) (by norm_num) (by norm_num at g2 ⊢; linarith only [g2, J1]) G5
      have T3 := T2 b1
      rw [ite_eq_left b2] at T3
      have k := fin hM hr T3
      have s1 := abs_sub_le (val R) r L
      have s2 := abs_sub_abs_le_abs_sub r L
      change |val R - r| ≤ _ at eR
      norm_num at eR k ⊢
      linarith only [eR, k, s1, s2, hc.2.2 b2, L0]
    · have T3 := T2 b1
      rw [ite_eq_right b2] at T3
      have k := fin hM hr T3
      have s1 := abs_sub_le (val R) r L
      have s2 := abs_sub_abs_le_abs_sub r L
      change |val R - r| ≤ _ at eR
      norm_num at eR k ⊢
      linarith only [eR, k, s1, s2, hc.2.1, L0]

end Mathri.Special.BetaincInv.F32
