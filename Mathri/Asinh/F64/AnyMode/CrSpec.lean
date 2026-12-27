/-
The programs of `Mathri.Asinh.CrFn` return NaN or the result rounded in the mode: the kernel on a
double-double `th + tl` (`cra_ln`), the odd arm (`cra_odd`), and the three functions.

With `u = th` and `d = tl/th`, or `u = RM(1/th)` and `d = -(u·th - 1 + u·tl)`, `log(th + tl)`
(negated in the second case) is `log u + d` up to `2^-90`, so the front of the logarithm on `u`
(`Mathri.Log.lcrLn_front`) with `d` added to `a` gives `lcrEnd` what it needs.
-/
module

public import Mathri.Asinh.F64.AnyMode.CrFn
public import Mathri.Log.F64.AnyMode.CrSpec
public import Mathri.Log.F64.CR.FastLn
public import Mathri.F64.Directed
public import Mathri.Asinh.F64.AnyMode.AsinhPath
public import Mathri.Asinh.F64.AnyMode.AcoshPath
public import Mathri.Asinh.F64.AnyMode.AtanhSpec
import Mathri.Asinh.F64.AnyMode.CrSeries
import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.CrAny

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem le1023 {y : ℝ} (n : ℕ) (hn : n ≤ 1023) (h : |y| ≤ 2 ^ n) :
    |y| ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast _ _]
  exact h.trans (pow_le_pow_right₀ (by norm_num) hn)

private theorem one_val : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v, Rat.cast_one]⟩

private theorem div_rnd (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hb : val b ≠ 0) (h : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      val (ExecFloat.Binary.div a b m) = Model.roundAt fmt (val a / val b) m ∧
      RndM (val (ExecFloat.Binary.div a b m)) (val a / val b) := by
  obtain ⟨f, v⟩ := divM_spec m fa fb hb h
  exact ⟨f, v, by rw [v]; exact lcr_rnd m _⟩

/-! ## `u` and `d` -/

/-- What `u` and `d` are: `log u + δ` is `±log(th + tl)`, and `d` is `δ`. -/
private theorem cra_ud (m : Mode) (neg : Bool) {th tl : Binary64} (fh : Fin64 th) (fl : Fin64 tl)
    (htl : |val tl| ≤ val th / 2 ^ 47) (h1 : 1 / 4 ≤ val th) (h2 : val th ≤ 2 ^ 1022) :
    Fin64 (craU m neg th) ∧ 2 ^ (-1022 : ℤ) ≤ val (craU m neg th) ∧ Fin64 (craD m neg th tl) ∧
      ∃ δ : ℝ, |δ| ≤ 1 / 2 ^ 45 ∧ |val (craD m neg th tl) - δ| ≤ 1 / 2 ^ 92 ∧
        |Real.log (val (craU m neg th)) + δ -
          (if neg then -1 else 1) * Real.log (val th + val tl)| ≤ 1 / 2 ^ 89 := by
  obtain ⟨f1, v1⟩ := one_val
  have h0 : 0 < val th := lt_of_lt_of_le (by norm_num) h1
  set r := val tl / val th with hr
  have hrb : |r| ≤ 1 / 2 ^ 47 := by
    rw [hr, abs_div, abs_of_pos h0, div_le_iff₀ h0]; linarith only [htl]
  have hsum : val th + val tl = val th * (1 + r) := by rw [hr]; field_simp
  have pos : ∀ {y : ℝ}, |y| ≤ 1 / 2 ^ 45 → 0 < 1 + y := fun h => by
    have := (abs_le.1 h).1
    linarith only [this, show (1 : ℝ) / 2 ^ 45 < 1 by norm_num]
  have near : ∀ {y : ℝ}, |y| ≤ 1 / 2 ^ 45 → |Real.log (1 + y) - y| ≤ 1 / 2 ^ 89 := fun h => by
    refine (Mathri.Log1p.AnyMode.log_near (h.trans (by norm_num))).trans ?_
    have h2 := mul_le_mul h h (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h2
    linarith only [h2]
  cases neg
  · simp only [craU, craD, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hr' : |r| ≤ 1 / 2 ^ 45 := hrb.trans (by norm_num)
    obtain ⟨fd, -, rd⟩ := div_rnd m fl fh h0.ne' (le1023 0 (by norm_num)
      (hrb.trans (by norm_num)))
    rw [← hr] at rd
    refine ⟨fh, le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num :
      (-1022 : ℤ) ≤ -2)) (by norm_num)) h1, fd, r, hr', ?_, ?_⟩
    · exact (rd.abs_le hrb).1.trans (by norm_num)
    · rw [hsum, Real.log_mul h0.ne' (pos hr').ne',
        show Real.log (val th) + r - (Real.log (val th) + Real.log (1 + r)) =
          -(Real.log (1 + r) - r) by ring, abs_neg]
      exact near hr'
  · simp only [craU, craD, ↓reduceIte, neg_one_mul]
    have hi : |1 / val th| ≤ 4 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ h0]; linarith only [h1]
    have big : |val (d64 wOne64) / val th| ≤ 2 ^ (1023 : ℤ) := by
      rw [v1]; exact le1023 2 (by norm_num) (hi.trans (by norm_num))
    obtain ⟨fu, vu, ru⟩ := div_rnd m f1 fh h0.ne' big
    rw [v1] at vu ru
    set u := ExecFloat.Binary.div (d64 wOne64) th m with hud
    have un : (2 : ℝ) ^ (-1022 : ℤ) ≤ val u := by
      have g : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
        have := onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
        rwa [Int.cast_one, one_mul] at this
      rw [vu, ← roundAtM_of_onGrid m g]
      refine Model.roundAt_mono fmt ?_ m
      rw [le_div_iff₀ h0]
      have := mul_le_mul_of_nonneg_left h2 (two_zpow_pos (-1022)).le
      refine this.trans_eq ?_
      rw [← zpow_natCast (2 : ℝ) 1022, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have u0 : 0 < val u := lt_of_lt_of_le (two_zpow_pos _) un
    have ub : |val u| ≤ 5 := by
      have := (ru.abs_le hi).2
      linarith only [this]
    -- `u·th = 1 + q`
    set q := val u * val th - 1 with hq
    have hqb : |q| ≤ 1 / 2 ^ 51 := by
      have e : q = (val u - 1 / val th) * val th := by rw [hq]; field_simp
      have rel : |val u - 1 / val th| ≤ 1 / val th / 2 ^ 52 := by
        have := roundAtM_relErr m (z := 1 / val th) (by
          rw [abs_of_pos (by positivity), le_div_iff₀ h0]
          have := mul_le_mul_of_nonneg_left h2 (two_zpow_pos (-1022)).le
          refine this.trans_eq ?_
          rw [← zpow_natCast (2 : ℝ) 1022, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num)
        rw [← vu, abs_of_pos (show 0 < 1 / val th by positivity),
          show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at this
        linarith only [this]
      rw [e, abs_mul, abs_of_pos h0]
      refine (mul_le_mul_of_nonneg_right rel h0.le).trans ?_
      rw [show 1 / val th / 2 ^ 52 * val th = 1 / 2 ^ 52 by field_simp]
      norm_num
    have hutl : |val u * val tl| ≤ 1 / 2 ^ 46 := by
      have e : val u * val tl = (1 + q) * r := by rw [hq, hr]; field_simp; ring
      have a : |1 + q| ≤ 2 := by
        have := abs_add_le 1 q
        rw [abs_one] at this
        linarith only [this, hqb, show (1 : ℝ) / 2 ^ 51 ≤ 1 by norm_num]
      rw [e, abs_mul]
      exact (mul_le_mul a hrb (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have fnu : Fin64 (-u) := neg_fin fu
    have vnu : val (-u) = -val u := val_neg fu
    have eP : val (-u) * val th + val (d64 wOne64) = -q := by rw [vnu, v1, hq]; ring
    obtain ⟨fp, vp⟩ := fmaM_val m fnu fh f1 (le1023 0 (by norm_num) (by
      rw [eP, abs_neg]; exact hqb.trans (by norm_num)))
    rw [eP] at vp
    have rp : RndM (val (ExecFloat.Binary.fma (-u) th (d64 wOne64) m)) (-q) := by
      rw [vp]; exact lcr_rnd m _
    have ep := rp.abs_le (X := 1 / 2 ^ 51) (by rwa [abs_neg])
    obtain ⟨fm, rm⟩ := lcr_mul m fu fl (hutl.trans (by norm_num))
    have em := rm.abs_le hutl
    set P := ExecFloat.Binary.fma (-u) th (d64 wOne64) m
    set Q := ExecFloat.Binary.mul u tl m
    have hPQ : |val P - val Q| ≤ 1 / 2 ^ 45 := by
      have := abs_sub (val P) (val Q)
      linarith only [this, ep.2, em.2]
    obtain ⟨fd, vd⟩ := subM_spec m fp fm (le1023 0 (by norm_num) (hPQ.trans (by norm_num)))
    have rd : RndM (val (ExecFloat.Binary.sub P Q m)) (val P - val Q) := by
      rw [vd]; exact lcr_rnd m _
    have ed := (rd.abs_le hPQ).1
    set ε := q + val u * val tl with hε
    have hεb : |ε| ≤ 1 / 2 ^ 45 := by
      have := abs_add_le q (val u * val tl)
      linarith only [this, hqb, hutl]
    refine ⟨fu, un, fd, -ε, by rwa [abs_neg], ?_, ?_⟩
    · have a1 := abs_sub_le (val (ExecFloat.Binary.sub P Q m)) (val P - val Q) (-ε)
      have a2 : |val P - val Q - -ε| ≤ |val P - -q| + |val Q - val u * val tl| := by
        have e : val P - val Q - -ε = (val P - -q) - (val Q - val u * val tl) := by
          rw [hε]; ring
        rw [e]; exact abs_sub _ _
      linarith only [a1, a2, ed, ep.1, em.1]
    · have hs : val th + val tl = (1 + ε) / val u := by rw [hε, hq]; field_simp; ring
      rw [hs, Real.log_div (pos hεb).ne' u0.ne',
        show Real.log (val u) + -ε - -(Real.log (1 + ε) - Real.log (val u)) =
          Real.log (1 + ε) - ε by ring]
      exact near hεb

/-! ## The kernel on `th + tl` -/

/-- **The logarithm of a double-double**: NaN, or `±log T` rounded in the mode. -/
theorem cra_ln (m : Mode) {P : LFWords} (hP : LFAll P 1) {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG 1) 0 B φ cE p0 p1 p2 p3 p4 p5) {cE2 : Nat}
    (hcE : decodes cE2 (2 * cE / 2 ^ 53) = true) (neg : Bool) {th tl : Binary64} {T : ℝ}
    (fh : Fin64 th) (fl : Fin64 tl) (hT : 0 < T) (h : |val th + val tl - T| ≤ T / 2 ^ 90)
    (htl : |val tl| ≤ val th / 2 ^ 47) (h1 : 1 / 4 ≤ val th) (h2 : val th ≤ 2 ^ 1022)
    (hY : 1 / 2 ^ 9 ≤ |Real.log T|) :
    craLn m P cE2 neg th tl = altNaN64 ∨
      IsRound m ((if neg then -1 else 1) * Real.log T) (craLn m P cE2 neg th tl) := by
  obtain ⟨fu, un, fd, δ, hδ, hdδ, hlog⟩ := cra_ud m neg fh fl htl h1 h2
  set sg : ℝ := if neg then -1 else 1 with hsg
  have asg : |sg| = 1 := by rw [hsg]; cases neg <;> simp
  set Y := sg * Real.log T with hYd
  have aY : |Y| = |Real.log T| := by rw [hYd, abs_mul, asg, one_mul]
  -- `log(th + tl)` against `log T`
  have hTT : |Real.log (val th + val tl) - Real.log T| ≤ 1 / 2 ^ 89 := by
    set e := (val th + val tl - T) / T with he
    have eb : |e| ≤ 1 / 2 ^ 90 := by
      rw [he, abs_div, abs_of_pos hT, div_le_iff₀ hT]; linarith only [h]
    have e1 : 0 < 1 + e := by
      have := (abs_le.1 eb).1
      linarith only [this, show (1 : ℝ) / 2 ^ 90 < 1 by norm_num]
    have es : val th + val tl = T * (1 + e) := by rw [he]; field_simp; ring
    have n := Mathri.Log1p.AnyMode.log_near (eb.trans (by norm_num))
    have h2 := mul_le_mul eb eb (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h2
    rw [es, Real.log_mul hT.ne' e1.ne', add_sub_cancel_left]
    have := abs_sub_abs_le_abs_sub (Real.log (1 + e)) e
    linarith only [this, n, h2, eb]
  set u := craU m neg th with hud
  set d := craD m neg th tl with hdd
  have huY : |Real.log (val u) + δ - Y| ≤ 1 / 2 ^ 88 := by
    have a := abs_sub_le (Real.log (val u) + δ) (sg * Real.log (val th + val tl)) Y
    have b : |sg * Real.log (val th + val tl) - Y| ≤ 1 / 2 ^ 89 := by
      rw [hYd, ← mul_sub, abs_mul, asg, one_mul]; exact hTT
    linarith only [a, b, hlog]
  have hlu : 1 / 2 ^ 10 ≤ |Real.log (val u)| := by
    have a := abs_sub_abs_le_abs_sub Y (Real.log (val u) + δ)
    rw [abs_sub_comm] at a
    have b := abs_add_le (Real.log (val u)) δ
    linarith only [a, b, huY, hY, aY, hδ]
  have u1 : val u ≠ 1 := by
    intro hc
    rw [hc, Real.log_one, abs_zero] at hlu
    exact absurd hlu (by norm_num)
  obtain ⟨F, hF, hlo⟩ := lcrLn_front m hP fu un u1
  set v := lcrV m P u
  set s := lcrS m P u
  set lo := lcrLo m P u
  set st := val s + val v with hst
  have hst0 := abs_nonneg st
  have hstb : |st| ≤ 1101 := by
    have := abs_add_le (val s) (val v)
    linarith only [this, F.hsb, F.htb]
  have hdb : |val d| ≤ 1 / 2 ^ 44 := by
    have := abs_sub_abs_le_abs_sub (val d) δ
    linarith only [this, hdδ, hδ]
  have hsum : |val lo + val d| ≤ |st| / 2 ^ 24 + 1 / 2 ^ 44 := by
    have := abs_add_le (val lo) (val d)
    linarith only [this, hlo, hdb]
  obtain ⟨fa, ra⟩ := lcr_add m F.fa fd (hsum.trans (by linarith only [hstb]))
  have ea := ra.abs_le hsum
  have eq : craLn m P cE2 neg th tl = lcrEnd m P cE2 v s v (ExecFloat.Binary.add lo d m) := rfl
  set a := ExecFloat.Binary.add lo d m
  have hGv : |lfG 1 (val v)| ≤ |st| / 16 := by
    have hv := F.hv
    have n := Mathri.Log1p.AnyMode.log_near (hv.trans (by norm_num))
    have e : lfG 1 (val v) = Real.log (1 + val v) - val v := by rw [lfG, div_one]
    have q := F.hvM
    rw [← hst] at q
    rw [e]
    linarith only [n, q, hst0]
  have hst10 : 1 / 2 ^ 11 ≤ |st| := by
    have a1 := abs_sub_abs_le_abs_sub (Real.log (val u)) (st + val lo + lfG 1 (val v))
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (st + val lo) (lfG 1 (val v))
    have a3 := abs_add_le st (val lo)
    linarith only [a1, a2, a3, hF, hlo, hGv, hlu, hst0]
  have F' : LCRFront 1 v s v a Y := by
    refine ⟨F.fv, F.fs, F.ft, fa, F.hv, F.hsg, F.hsb, F.htb, F.hts, F.hM0, F.hvM, ?_, ?_⟩
    · rw [← hst]; linarith only [ea.2, hst10]
    · rw [← hst]
      have e : st + val a + lfG 1 (val v) - Y =
          (st + val lo + lfG 1 (val v) - Real.log (val u)) + (val a - (val lo + val d)) +
            (val d - δ) + (Real.log (val u) + δ - Y) := by ring
      rw [e]
      have b1 := abs_add_le ((st + val lo + lfG 1 (val v) - Real.log (val u)) +
        (val a - (val lo + val d)) + (val d - δ)) (Real.log (val u) + δ - Y)
      have b2 := abs_add_le ((st + val lo + lfG 1 (val v) - Real.log (val u)) +
        (val a - (val lo + val d))) (val d - δ)
      have b3 := abs_add_le (st + val lo + lfG 1 (val v) - Real.log (val u))
        (val a - (val lo + val d))
      linarith only [b1, b2, b3, hF, ea.1, hdδ, huY, hst10]
  have hYu : |Y| ≤ 2 ^ (900 : ℤ) := by
    have hT2 : T ≤ 2 ^ 1023 := by
      have a := (abs_le.1 h).1
      have b := (abs_le.1 (htl.trans (le_refl _))).1
      have c := (abs_le.1 htl).2
      have e : (2 : ℝ) ^ 1023 = 2 * 2 ^ 1022 := by rw [pow_succ]; ring
      linarith only [a, c, h2, h1, e]
    have l := Real.log_le_log hT hT2
    rw [Real.log_pow] at l
    have l2 := Real.log_two_lt_d9
    have T4 : 1 / 8 ≤ T := by
      have a := (abs_le.1 h).2
      have c := (abs_le.1 htl).1
      linarith only [a, c, h1]
    have l3 := Real.log_le_log (by norm_num) T4
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at l3
    have : |Real.log T| ≤ 1023 := by
      rw [abs_le]; push_cast at l l3
      exact ⟨by linarith only [l3, l2], by linarith only [l, l2]⟩
    rw [aY, show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast _ _]
    exact this.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num)
      (by norm_num : 10 ≤ 900)))
  rw [eq]
  exact (lcrEnd_spec m hQ F').1 hcE

/-! ## The odd arm -/

/-- The data of an odd arm for the function `f`. -/
structure OddOK (C : CraPoly) (f : ℝ → ℝ) : Prop where
  /-- the constants, near the exact coefficients -/
  con : ∃ q0 q1 q2 q3 : ℚ, decodes C.c0 q0 = true ∧ decodes C.c1 q1 = true ∧
    decodes C.c2 q2 = true ∧ decodes C.c3 q3 = true ∧ |(q0 : ℝ)| ≤ 17 / 50 ∧ |(q1 : ℝ)| ≤ 1 / 4 ∧
    |(q2 : ℝ)| ≤ 1 / 4 ∧ |(q3 : ℝ)| ≤ 1 / 4 ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 →
      |f x - (x + x ^ 3 * (q0 + x ^ 2 * (q1 + x ^ 2 * (q2 + x ^ 2 * q3))))| ≤ |x| ^ 3 / 2 ^ 52
  lo : ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 → |x| / 2 ≤ |f x|
  hi : ∀ x : ℝ, |x| ≤ 1 / 2 ^ 8 → |f x| ≤ 2 * |x|

private theorem craOdd_abs {x3 : Binary64} :
    ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x3) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.abs x3 := by
  rw [abs_eq_word, show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x3) &&&
      0x7fffffffffffffff#64).toNat = _ from sp64_absW x3]

theorem cra_odd (m : Mode) {C : CraPoly} {f : ℝ → ℝ} (hC : OddOK C f) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 2 ^ 40 ≤ |val x|) (h2 : |val x| ≤ 1 / 2 ^ 8) :
    craOdd m C x = altNaN64 ∨ IsRound m (f (val x)) (craOdd m C x) := by
  obtain ⟨q0, q1, q2, q3, d0, d1, d2, d3, b0, b1, b2, b3, hf⟩ := hC.con
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨fw, ww⟩ := of_decodes (w := wCraWid) (q := 1 / 2 ^ 48) (by decide +kernel)
  push_cast at ww
  set y := val x with hy
  have ay := abs_nonneg y
  set X := |y| ^ 3 with hX
  have X0 : 1 / 2 ^ 120 ≤ X := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    exact le_trans (by norm_num) this
  have X1 : X ≤ 1 / 2 ^ 24 := by
    have := pow_le_pow_left₀ ay h2 3
    exact this.trans (by norm_num)
  set z := y * y with hz
  have z0 : 0 ≤ z := mul_self_nonneg y
  have z1 : z ≤ 1 / 2 ^ 16 := by
    have := mul_le_mul h2 h2 ay (by norm_num)
    rw [abs_mul_abs_self] at this
    exact this.trans (by norm_num)
  -- `v2` and `x3`
  obtain ⟨fv, rv⟩ := lcr_mul m hx hx (by
    rw [← hy, ← hz, abs_of_nonneg z0]; exact z1.trans (by norm_num))
  rw [← hy, ← hz] at rv
  set v2 := ExecFloat.Binary.mul x x m with hv2
  have ev := (rv.abs_le (le_of_eq (abs_of_nonneg z0))).1
  have z80 : 1 / 2 ^ 80 ≤ z := by
    have := mul_le_mul h1 h1 (by positivity) ay
    rw [abs_mul_abs_self] at this
    exact le_trans (by norm_num) this
  have dv : |val v2 - z| ≤ z / 2 ^ 51 := by linarith only [ev, z80]
  have v2b : |val v2| ≤ 1 / 2 ^ 15 := by
    have := abs_sub_abs_le_abs_sub (val v2) z
    rw [abs_of_nonneg z0] at this
    linarith only [this, dv, z1]
  have hyv : |y * val v2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h2 v2b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f3', r3⟩ := lcr_mul m hx fv (hyv.trans (by norm_num))
  rw [← hy] at r3
  set x3 := ExecFloat.Binary.mul x v2 m with hx3
  have d3' : |val x3 - y ^ 3| ≤ X / 2 ^ 49 := by
    have a : |y * val v2 - y ^ 3| ≤ X / 2 ^ 51 := by
      have e : y * val v2 - y ^ 3 = y * (val v2 - z) := by rw [hz]; ring
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left dv ay).trans_eq ?_
      rw [hX, hz, ← abs_mul_abs_self y]; ring
    have b : |y * val v2| ≤ 2 * X := by
      have := abs_sub_abs_le_abs_sub (y * val v2) (y ^ 3)
      rw [abs_pow, ← hX] at this
      linarith only [this, a, X0]
    have c := (r3.abs_le b).1
    have := abs_sub_le (val x3) (y * val v2) (y ^ 3)
    linarith only [this, a, c, X0]
  have x3b : |val x3| ≤ X + X / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val x3) (y ^ 3)
    rw [abs_pow, ← hX] at this
    linarith only [this, d3']
  have x3lo : X - X / 2 ^ 49 ≤ |val x3| := by
    have := abs_sub_abs_le_abs_sub (y ^ 3) (val x3)
    rw [abs_pow, ← hX, abs_sub_comm] at this
    linarith only [this, d3']
  -- the polynomial
  have B3 : |(val (d64 C.c3))| ≤ 1 / 4 := by rw [w3]; exact b3
  have B2 : |(val (d64 C.c2))| ≤ 1 / 4 := by rw [w2]; exact b2
  have B1 : |(val (d64 C.c1))| ≤ 1 / 4 := by rw [w1]; exact b1
  have B0 : |(val (d64 C.c0))| ≤ 17 / 50 := by rw [w0]; exact b0
  obtain ⟨g1, s1⟩ := lcr_fma m fv f3 f2 v2b B3 B2 (by norm_num)
  set r1 := ExecFloat.Binary.fma v2 (d64 C.c3) (d64 C.c2) m with hr1
  have hb1 : |val v2 * val (d64 C.c3) + val (d64 C.c2)| ≤ 1 / 4 + 1 / 2 ^ 17 := by
    have a := abs_add_le (val v2 * val (d64 C.c3)) (val (d64 C.c2))
    rw [abs_mul] at a
    have b := mul_le_mul v2b B3 (abs_nonneg _) (by norm_num)
    linarith only [a, b, B2]
  have R1 := (s1.abs_le hb1).2
  have R1' : |val r1| ≤ 1 / 3 := R1.trans (by norm_num)
  obtain ⟨g2, s2⟩ := lcr_fma m fv g1 f1 v2b R1' B1 (by norm_num)
  set r2 := ExecFloat.Binary.fma v2 r1 (d64 C.c1) m with hr2
  have hb2 : |val v2 * val r1 + val (d64 C.c1)| ≤ 1 / 4 + 1 / 2 ^ 16 := by
    have := abs_add_le (val v2 * val r1) (val (d64 C.c1))
    rw [abs_mul] at this
    have := mul_le_mul v2b R1' (abs_nonneg _) (by norm_num)
    linarith only [this, ‹|val v2 * val r1 + val (d64 C.c1)| ≤ _›, B1]
  have R2' : |val r2| ≤ 1 / 3 := (s2.abs_le hb2).2.trans (by norm_num)
  obtain ⟨g0, s0⟩ := lcr_fma m fv g2 f0 v2b R2' B0 (by norm_num)
  set p := ExecFloat.Binary.fma v2 r2 (d64 C.c0) m with hp
  have hb0 : |val v2 * val r2 + val (d64 C.c0)| ≤ 17 / 50 + 1 / 2 ^ 16 := by
    have := abs_add_le (val v2 * val r2) (val (d64 C.c0))
    rw [abs_mul] at this
    have := mul_le_mul v2b R2' (abs_nonneg _) (by norm_num)
    linarith only [this, ‹|val v2 * val r2 + val (d64 C.c0)| ≤ _›, B0]
  have E0 := s0.abs_le hb0
  have pb : |val p| ≤ 7 / 20 := E0.2.trans (by norm_num)
  set Pz := (q0 : ℝ) + z * (q1 + z * (q2 + z * q3)) with hPz
  have dp : |val p - Pz| ≤ 1 / 2 ^ 52 := by
    have zb : |z| ≤ 1 / 2 ^ 16 := by rwa [abs_of_nonneg z0]
    have t1 : |val r1 - (q2 + z * q3)| ≤ 1 / 2 ^ 50 := by
      have a := (s1.abs_le hb1).1
      have b : |val v2 * val (d64 C.c3) + val (d64 C.c2) - (q2 + z * q3)| ≤ 1 / 2 ^ 68 := by
        have e : val v2 * val (d64 C.c3) + val (d64 C.c2) - (q2 + z * q3) =
            (val v2 - z) * q3 := by rw [w3, w2]; ring
        rw [e, abs_mul]
        have := mul_le_mul (dv.trans (show z / 2 ^ 51 ≤ 1 / 2 ^ 67 by linarith only [z1])) b3
          (abs_nonneg _) (by norm_num)
        exact this.trans (by norm_num)
      have := abs_sub_le (val r1) (val v2 * val (d64 C.c3) + val (d64 C.c2)) (q2 + z * q3)
      linarith only [this, a, b]
    have t2 : |val r2 - (q1 + z * (q2 + z * q3))| ≤ 1 / 2 ^ 50 := by
      have a := (s2.abs_le hb2).1
      have b : |val v2 * val r1 + val (d64 C.c1) - (q1 + z * (q2 + z * q3))| ≤ 1 / 2 ^ 64 := by
        have e : val v2 * val r1 + val (d64 C.c1) - (q1 + z * (q2 + z * q3)) =
            (val v2 - z) * val r1 + z * (val r1 - (q2 + z * q3)) := by rw [w1]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have x1 := mul_le_mul (dv.trans (show z / 2 ^ 51 ≤ 1 / 2 ^ 67 by linarith only [z1])) R1'
          (abs_nonneg _) (by norm_num)
        have x2 := mul_le_mul zb t1 (abs_nonneg _) (by norm_num)
        linarith only [x1, x2]
      have := abs_sub_le (val r2) (val v2 * val r1 + val (d64 C.c1)) (q1 + z * (q2 + z * q3))
      linarith only [this, a, b]
    have a := E0.1
    have b : |val v2 * val r2 + val (d64 C.c0) - Pz| ≤ 1 / 2 ^ 64 := by
      have e : val v2 * val r2 + val (d64 C.c0) - Pz =
          (val v2 - z) * val r2 + z * (val r2 - (q1 + z * (q2 + z * q3))) := by
        rw [w0, hPz]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have x1 := mul_le_mul (dv.trans (show z / 2 ^ 51 ≤ 1 / 2 ^ 67 by linarith only [z1])) R2'
        (abs_nonneg _) (by norm_num)
      have x2 := mul_le_mul zb t2 (abs_nonneg _) (by norm_num)
      linarith only [x1, x2]
    have := abs_sub_le (val p) (val v2 * val r2 + val (d64 C.c0)) Pz
    linarith only [this, a, b]
  have Pb : |Pz| ≤ 7 / 20 := by
    have a := abs_sub_abs_le_abs_sub Pz (val p)
    rw [abs_sub_comm] at a
    have b : |val p| ≤ 17 / 50 + 1 / 2 ^ 15 := E0.2.trans (by norm_num)
    linarith only [a, b, dp]
  -- `l`
  have hxp : |val x3 * val p| ≤ X * (71 / 200) := by
    rw [abs_mul]
    have := mul_le_mul x3b pb (abs_nonneg _) (by linarith only [X0])
    linarith only [this, X0]
  obtain ⟨fl, rl⟩ := lcr_mul m f3' g0 (hxp.trans (by linarith only [X1]))
  set l := ExecFloat.Binary.mul x3 p m with hl
  have El := rl.abs_le hxp
  have lb : |val l| ≤ X * (36 / 100) := by linarith only [El.2, X0]
  have dl : |val l - y ^ 3 * Pz| ≤ X / 2 ^ 49 := by
    have a : |val x3 * val p - y ^ 3 * Pz| ≤ X / 2 ^ 50 := by
      have e : val x3 * val p - y ^ 3 * Pz = (val x3 - y ^ 3) * val p + y ^ 3 * (val p - Pz) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, ← hX]
      have x1 := mul_le_mul d3' pb (abs_nonneg _) (by linarith only [X0])
      have x2 := mul_le_mul_of_nonneg_left dp (show 0 ≤ X by linarith only [X0])
      linarith only [x1, x2, X0]
    have := abs_sub_le (val l) (val x3 * val p) (y ^ 3 * Pz)
    linarith only [this, a, El.1, X0]
  -- `e`
  have fax : Fin64 (ExecFloat.Binary.abs x3) := abs_fin f3'
  have vax : val (ExecFloat.Binary.abs x3) = |val x3| := val_abs f3'
  have hxe : |val (ExecFloat.Binary.abs x3) * val (d64 wCraWid)| ≤ (X + X / 2 ^ 49) / 2 ^ 48 := by
    rw [vax, ww, abs_mul, abs_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 48)]
    linarith only [x3b]
  obtain ⟨fe, re⟩ := lcr_mul m fax fw (hxe.trans (by linarith only [X1]))
  set e := ExecFloat.Binary.mul (ExecFloat.Binary.abs x3) (d64 wCraWid) m with he
  have Ee := re.abs_le hxe
  have elo : X / 2 ^ 48 - X / 2 ^ 60 ≤ val e := by
    have a := (abs_le.1 (re.abs_le hxe).1).1
    rw [vax, ww] at a
    rw [vax, ww] at Ee
    linarith only [a, x3lo, x3b, X0]
  have eup : val e ≤ X / 2 ^ 47 := by
    have := (le_abs_self _).trans Ee.2
    linarith only [this, X0]
  have e0 : 0 ≤ val e := le_trans (by linarith only [X0]) elo
  have hfx := hf y h2
  have dY : |val x + val l - f y| ≤ X / 2 ^ 49 + X / 2 ^ 52 := by
    have a : |val x + val l - (y + y ^ 3 * Pz)| ≤ X / 2 ^ 49 := by
      rw [← hy, show y + val l - (y + y ^ 3 * Pz) = val l - y ^ 3 * Pz by ring]; exact dl
    have b : |y + y ^ 3 * Pz - f y| ≤ X / 2 ^ 52 := by
      rw [abs_sub_comm, hPz, hz, ← sq]; exact hfx
    have := abs_sub_le (val x + val l) (y + y ^ 3 * Pz) (f y)
    linarith only [this, a, b]
  have flo := hC.lo y h2
  have fhi := hC.hi y h2
  have eq : craOdd m C x = lcrTest m x l e := by
    unfold craOdd
    simp only [craOdd_abs]
    rfl
  rw [eq]
  refine lcrTest_spec m (δ := X / 2 ^ 49 + X / 2 ^ 52) hx fl fe dY e0
    (le_trans eup (by linarith only [X1])) (le_trans lb (by linarith only [X1]))
    (by rw [← hy]; exact h2.trans (by norm_num)) ?_ ?_ ?_
  · linarith only [lb, eup, elo, X0]
  · refine le_trans ?_ flo
    rw [show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by rw [zpow_neg, one_div]; rfl]
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 41 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (le_trans (by norm_num) (show 1 / 2 ^ 40 / 2 ≤ |y| / 2 by linarith only [h1]))
  · refine fhi.trans ?_
    rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast _ _]
    exact le_trans (show 2 * |y| ≤ 2 ^ 1 by linarith only [h2])
      (pow_le_pow_right₀ (by norm_num) (by norm_num))

end Mathri.Asinh.CrAny
