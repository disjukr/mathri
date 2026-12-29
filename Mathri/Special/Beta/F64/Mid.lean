/-
`log B(a, b)` as a pair for `2^-70 ≤ b ≤ a`, `b ≤ 2^64` (`lPair`), and from it `lbeta` and `beta` there (docs/beta64.md), with FMA
(`f`) or without.
-/
module

public import Mathri.Special.Beta.F64.Edge
public import Mathri.Special.Beta.F64.LnY
public import Mathri.Special.Beta.F64.ExpWide
public import Mathri.Special.F64.ScaleBack
public import Mathri.F64.Result
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log B(a, b)`. -/
def lPair (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) : Binary64 × Binary64 :=
  let V := if x < d64 w16 then smV f T x y else farV f T Td false x y
  if y < d64 w1P then addP V (negP (lnY f Td x y)) else V

private theorem w16m : Fin64 (d64 w16) ∧ val (d64 w16) = 16 := by
  have := of_decodes (w := w16) (q := 16) (by decide +kernel); push_cast at this; exact this

private theorem lt_val {x : Binary64} (fx : Fin64 x) {w : ℕ} {q : ℝ} (h : Fin64 (d64 w) ∧ val (d64 w) = q) : (x < d64 w) = (val x < q) := by
  rw [lt_iff fx h.1, h.2]

/-- What the rows leave of `log B`. -/
private theorem small_lB {X Y : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) :
    lG (argR (decide (X < 1)) X) + lG (argR (decide (Y < 1)) Y) - lG (argR (decide (X < 1)) (X + Y)) =
      lB X Y + if Y < 1 then lnYR X Y else 0 := by
  have X0 := hY.trans_le hYX
  unfold argR lnYR
  by_cases h1 : X < 1
  · have h2 := hYX.trans_lt h1
    simp only [h1, h2, decide_true, ite_true]
    rw [lB_two X0 hY, show 1 / X + 1 / Y = (X * Y / (X + Y))⁻¹ by field_simp; ring, Real.log_inv]; ring
  · by_cases h2 : Y < 1
    · simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
      rw [lB_one hY]; ring
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false, add_zero]; rfl

/-- The pair before the logarithm. -/
private theorem vPair_ap (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) {x y : Binary64}
    (fx : Fin64 x) (fy : Fin64 y) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 64) :
    Ap (if x < d64 w16 then smV f T x y else farV f T Td false x y)
      (lB (val x) (val y) + if val y < 1 then lnYR (val x) (val y) else 0)
      (7385 / 10000 / 2 ^ 54 * max 1 (if val y < 16 then 0 else |lB (val x) (val y)| / 746)) (val y * 1040 + 450) := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have ex := lt_val fx w16m
  by_cases h : val x < 16
  · rw [ite_eq_left (show x < d64 w16 by rw [ex]; exact h), ite_eq_left (hyx.trans_lt h), max_eq_left zero_le_one, ← small_lB y0 hyx]
    exact (smV_ap f hT fx fy hy hyx h).mono (by norm_num) (by linarith only [y0])
  · rw [ite_eq_right (show ¬ x < d64 w16 by rw [ex]; exact h)]
    have h' := not_lt.1 h
    obtain ⟨ε, he, a⟩ := farV_ap f hT hTd false fx fy h' hy hyx hy1
    by_cases h1 : val y < 16
    · have e := small_err h' y0 h1 he
      have n := farR_near_lt h' y0 h1
      rw [ite_eq_left h1] at a
      rw [ite_eq_left h1, max_eq_left zero_le_one]
      have n' : |farR false (val x) (val y) - (lB (val x) (val y) + if val y < 1 then lnYR (val x) (val y) else 0)| ≤ 1 / 2 ^ 62 := by
        unfold lnYR; rw [ite_eq_right (show ¬ val x < 1 by linarith only [h'])]; exact n
      exact (a.of_near n').mono (by linarith only [e]) (by linarith only [y0])
    · have h1' := not_lt.1 h1
      obtain ⟨e, -⟩ := far_err false h1' hyx he
      have n := farR_near h1' hyx
      rw [ite_eq_right h1, ite_eq_right (show ¬ val y < 1 by linarith only [h1']), add_zero]
      refine (a.of_near n).mono ?_ (by linarith only [y0])
      have s := abs_sub_abs_le_abs_sub (farR false (val x) (val y)) (lB (val x) (val y))
      have m1 := le_max_left 1 (|lB (val x) (val y)| / 746)
      have m2 := le_max_right 1 (|lB (val x) (val y)| / 746)
      have m : max 1 (|farR false (val x) (val y)| / 746) ≤ max 1 (|lB (val x) (val y)| / 746) + 1 / 2 ^ 62 :=
        max_le (by linarith only [m1]) (by linarith only [m2, s, n])
      linarith only [e, m, m1]

/-- **The pair**. -/
theorem lPair_ap (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) {x y : Binary64}
    (fx : Fin64 x) (fy : Fin64 y) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 64) :
    Ap (lPair f T Td x y) (lB (val x) (val y)) (7395 / 10000 / 2 ^ 54 * max 1 (|lB (val x) (val y)| / 746)) (val y * 1040 + 520) := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have a := vPair_ap f hT hTd fx fy hy hyx hy1
  unfold lPair
  dsimp only
  have ey := lt_val fy one_P
  have m1 := le_max_left 1 (|lB (val x) (val y)| / 746)
  by_cases h : val y < 1
  · have h1 : val y < 16 := by linarith only [h]
    rw [ite_eq_left (show y < d64 w1P by rw [ey]; exact h)]
    rw [ite_eq_left h, ite_eq_left h1, max_eq_left zero_le_one] at a
    have b := addP_ap a (negP_ap (lnY_ap f hTd fx fy hy h hyx)) (by linarith only [y0, show (1 : ℝ) / 2 ^ 120 ≤ 1 by norm_num])
      (by linarith only [h, show (1040 : ℝ) + 450 + 53 ≤ 2 ^ 80 by norm_num])
    rw [← sub_eq_add_neg, add_sub_cancel_right] at b
    refine b.mono (by linarith only [h, m1]) (by linarith only [h, y0])
  · rw [ite_eq_right (show ¬ y < d64 w1P by rw [ey]; exact h)]
    rw [ite_eq_right h, add_zero] at a
    refine a.mono ?_ (by linarith only [y0])
    have m : max 1 (if val y < 16 then 0 else |lB (val x) (val y)| / 746) ≤ max 1 (|lB (val x) (val y)| / 746) := by
      split_ifs
      · exact max_le_max le_rfl (by positivity)
      · exact le_rfl
    linarith only [m, m1]

/-! ## `lbeta` -/

/-- **`lbeta`**, `2^-70 ≤ b ≤ 2^64`. -/
theorem lbMid_spec (f : Bool) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true) {x y : Binary64}
    (fx : Fin64 x) (fy : Fin64 y) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 64) :
    Fin64 ((lPair f T Td x y).1 + (lPair f T Td x y).2) ∧
      |val ((lPair f T Td x y).1 + (lPair f T Td x y).2) - lB (val x) (val y)| ≤ max (ulp (lB (val x) (val y))) (1 / 2 ^ 53) := by
  have a := lPair_ap f hT hTd fx fy hy hyx hy1
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  obtain ⟨g, e, -⟩ := op_add a.f1 a.f2 ((abs_add_le _ _).trans ((add_le_add a.hi a.lo).trans (by
    linarith only [hy1, y0, show ((2 : ℝ) ^ 64 * 1040 + 520) * 2 ≤ 2 ^ 80 by norm_num,
      show (2 : ℝ) ^ 80 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num)])))
  refine ⟨g, ?_⟩
  rw [e]
  refine rn_mix (a.err.trans ?_)
  have m1 := le_max_left 1 |lB (val x) (val y)|
  have m2 := le_max_right 1 |lB (val x) (val y)|
  have a0 := abs_nonneg (lB (val x) (val y))
  have m : max 1 (|lB (val x) (val y)| / 746) ≤ max 1 |lB (val x) (val y)| := max_le_max le_rfl (by linarith only [a0])
  linarith only [m, m1]

/-! ## `beta` -/

def wM745 : ℕ := 0xc087480000000000
def wP200E : ℕ := 0x4c70000000000000
def wM200 : ℕ := 0x3370000000000000

/-- `beta`, `2^-70 ≤ b ≤ 2^11`. -/
def bMid (f : Bool) (K : Ker64) (T Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  let N := normP (lPair f T Td x y)
  if N.1 < d64 wM745 then d64 0
  else ((exPair K (d64 wP200E) N.1 N.2).1 + (exPair K (d64 wP200E) N.1 N.2).2) * d64 wM200

private theorem c_ok : (Fin64 (d64 wM745) ∧ val (d64 wM745) = -745) ∧ (Fin64 (d64 wP200E) ∧ val (d64 wP200E) = 2 ^ 200) ∧
    (Fin64 (d64 wM200) ∧ val (d64 wM200) = 2 ^ (-200 : ℤ)) ∧ Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have h1 := of_decodes (w := wM745) (q := -745) (by decide +kernel)
  have h2 := of_decodes (w := wP200E) (q := 2 ^ 200) (by decide +kernel)
  have h3 := of_decodes (w := wM200) (q := 2 ^ (-200 : ℤ)) (by decide +kernel)
  have h4 := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The leading part holds the value. -/
private theorem norm_ok {p : Binary64 × Binary64} {v ε M : ℝ} (a : Ap p v ε M) (hM : M ≤ 2 ^ 24) :
    Fin64 (normP p).1 ∧ Fin64 (normP p).2 ∧ |val (normP p).1 + val (normP p).2 - v| ≤ ε ∧
      |val (normP p).2| ≤ |val (normP p).1| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 199 := by
  have B : (2 : ℝ) ^ 24 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have m0 := a.nonneg
  obtain ⟨g1, g2, v1, e⟩ := t2s_spec a.f1 a.f2 (a.hi.trans (hM.trans B)) (a.lo.trans (by linarith only [hM, B, m0]))
  refine ⟨g1, g2, by unfold normP; rw [e]; exact a.err, ?_⟩
  have r := rn_err (val p.1 + val p.2)
  rw [← v1, ← e] at r
  unfold normP
  rw [show val (t2s p.1 p.2).1 - (val (t2s p.1 p.2).1 + val (t2s p.1 p.2).2) = -val (t2s p.1 p.2).2 by ring, abs_neg] at r
  have s := abs_add_le (val (t2s p.1 p.2).1) (val (t2s p.1 p.2).2)
  have t0 : (0 : ℝ) < 1 / 2 ^ 200 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 199 = 2 * (1 / 2 ^ 200) := by norm_num
  have h1 := abs_nonneg (val (t2s p.1 p.2).1)
  have h2 := abs_nonneg (val (t2s p.1 p.2).2)
  linarith only [r, s, t0, t1, h1, h2]

/-- `e^s` against `e^v`. -/
private theorem exp_near {s v δ : ℝ} (h : |s - v| ≤ δ) (hd : δ ≤ 1 / 2 ^ 50) : |Real.exp s - Real.exp v| ≤ Real.exp v * (δ * (1 + 1 / 2 ^ 49)) := by
  have v0 := Real.exp_pos v
  have d0 := (abs_nonneg _).trans h
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := s - v) (h.trans (hd.trans (by norm_num)))
  rw [show Real.exp s - Real.exp v = Real.exp v * (Real.exp (s - v) - 1) by rw [Real.exp_sub]; field_simp, abs_mul, abs_of_pos v0]
  refine mul_le_mul_of_nonneg_left ?_ v0.le
  have h2 : (s - v) ^ 2 ≤ δ * (1 / 2 ^ 50) := by
    rw [← sq_abs, sq]; exact mul_le_mul h (h.trans hd) (abs_nonneg _) d0
  have := abs_add_le (Real.exp (s - v) - 1 - (s - v)) (s - v)
  rw [sub_add_cancel] at this
  linarith only [this, h1, h2, h, d0]

/-- **`beta`**, `2^-70 ≤ b ≤ 2^11`. -/
theorem bMid_spec (f : Bool) {K : Ker64} (hK : ChKerGood K) {T Td : List (BitVec 64)} (hT : RowsOK T) (hTd : ddTabOK Td = true)
    {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hy : 1 / 2 ^ 70 ≤ val y) (hyx : val y ≤ val x) (hy1 : val y ≤ 2 ^ 11) :
    Close64 (bMid f K T Td x y) (betaR (val x) (val y)) 0 := by
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) hy
  have a := lPair_ap f hT hTd fx fy hy hyx (hy1.trans (by norm_num))
  have top := lB_top hy hyx
  rw [betaR_exp (y0.trans_le hyx) y0]
  obtain ⟨g1, g2, e, l⟩ := norm_ok a (by linarith only [hy1, show (2 : ℝ) ^ 11 * 1040 + 520 ≤ 2 ^ 24 by norm_num])
  have hbig : |lB (val x) (val y)| ≤ 2 ^ 23 := by
    have h1 := abs_le.1 a.err; have h2 := abs_le.1 a.hi; have h3 := abs_le.1 a.lo
    have m : max 1 (|lB (val x) (val y)| / 746) ≤ 1 + |lB (val x) (val y)| := max_le (by linarith only [abs_nonneg (lB (val x) (val y))])
      (by linarith only [abs_nonneg (lB (val x) (val y))])
    have := abs_sub_abs_le_abs_sub (lB (val x) (val y)) (val (lPair f T Td x y).1 + val (lPair f T Td x y).2)
    rw [abs_sub_comm] at this
    have s := abs_add_le (val (lPair f T Td x y).1) (val (lPair f T Td x y).2)
    linarith only [this, s, a.err, a.hi, a.lo, m, hy1, y0, show (2 : ℝ) ^ 23 = 8388608 by norm_num, show (2 : ℝ) ^ 11 = 2048 by norm_num]
  unfold bMid
  dsimp only
  generalize normP (lPair f T Td x y) = N at *
  generalize lB (val x) (val y) = L at *
  obtain ⟨⟨m1, m2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, z1, z2⟩ := c_ok
  have e' := abs_le.1 e
  have l0 := abs_nonneg L
  have hL := Mathri.Real.log2_lt
  have hL' := Mathri.Real.log2_gt
  have eN := lt_iff g1 m1
  rw [m2] at eN
  have E1 : 7395 / 10000 / 2 ^ 54 * max 1 (|L| / 746) ≤ 1 / 2 ^ 40 := by
    have : max 1 (|L| / 746) ≤ 2 ^ 14 := max_le (by norm_num) (by linarith only [hbig, show (2 : ℝ) ^ 23 / 746 ≤ 2 ^ 14 by norm_num])
    linarith only [this]
  have t199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  by_cases h : val N.1 < -745
  · rw [ite_eq_left (eN.2 h)]
    refine .inl ⟨z1, ?_⟩
    rw [z2, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _), zpow_zero, one_mul]
    rw [abs_of_neg (by linarith only [h] : val N.1 < 0)] at l
    have l' := abs_le.1 l
    have h1 : L ≤ -1074 * Real.log 2 := by linarith only [e'.1, E1, l'.2, h, t199, hL]
    refine (Real.exp_le_exp.2 h1).trans ?_
    have : Real.exp (-1074 * Real.log 2) = 2 ^ (-1074 : ℤ) := by
      rw [show (-1074 : ℝ) * Real.log 2 = -(((1074 : ℕ) : ℝ) * Real.log 2) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos,
        zpow_neg]; norm_cast
    rw [this]
    obtain ⟨c, hc, e, -⟩ := ulp_spec (Real.exp L)
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [ite_eq_right (fun j => h (eN.1 j))]
    have h' := not_lt.1 h
    have N1 : |val N.1| ≤ 746 := by
      by_contra hc
      have hc' := not_le.1 hc
      have p : 0 < val N.1 := by
        by_contra hn; rw [abs_of_nonpos (not_lt.1 hn)] at hc'; linarith only [hc', h']
      rw [abs_of_pos p] at hc' l
      linarith only [hc', (abs_le.1 l).1, (abs_le.1 l).2, e'.2, E1, top, t199]
    have l1 : |val N.2| ≤ 1 / 2 ^ 43 := l.trans (by linarith only [N1, t199])
    have l1' := abs_le.1 l1
    have hL1 : |L| ≤ 746 := by
      rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, E1, top, h', l1'.1, l1'.2]
    rw [max_eq_left (by linarith only [hL1] : |L| / 746 ≤ 1), mul_one] at e
    obtain ⟨r1, r2, r3, r4⟩ := exPair_wide hK (c := d64 wP200E) (n := 200) p1 p2 (by norm_num) g1 g2 (by linarith only [h', hL'])
      (by push_cast; linarith only [h', hL']) (by linarith only [e'.2, E1, top, l1'.1]) (l1.trans (by norm_num))
    have x1 := exp_near e (by norm_num)
    have x1' := abs_le.1 x1
    generalize exPair K (d64 wP200E) N.1 N.2 = R at *
    have v0 := Real.exp_pos L
    have P0 : (0 : ℝ) < 2 ^ 200 := by positivity
    have σ0 : 0 < Real.exp L * 2 ^ 200 := mul_pos v0 P0
    have x2 := mul_le_mul_of_nonneg_right x1 P0.le
    rw [← abs_of_pos P0, ← abs_mul, abs_of_pos P0, sub_mul] at x2
    generalize hs : Real.exp (val N.1 + val N.2) * 2 ^ 200 = s at *
    generalize hσ : Real.exp L * 2 ^ 200 = σ at *
    have x3 : |s - σ| ≤ σ * (7395 / 10000 / 2 ^ 54 * (1 + 1 / 2 ^ 49)) := x2.trans (le_of_eq (by rw [← hσ]; ring))
    have x3' := abs_le.1 x3
    have x4 : |val R.1 + val R.2 - σ| ≤ 3 / 2 ^ 56 * |σ| := by
      rw [abs_of_pos σ0]
      have := abs_sub_le (val R.1 + val R.2) s σ
      linarith only [this, r3, x3, x3'.2, σ0]
    have σ1 : σ ≤ 2 ^ 300 := by
      rw [← hσ]
      have : Real.exp L ≤ 2 ^ 100 := by
        have h2 := Real.exp_le_exp.2 (show L ≤ (100 : ℕ) * Real.log 2 by push_cast; linarith only [top, hL'])
        rwa [Real.exp_nat_mul, Real.exp_log two_pos] at h2
      calc Real.exp L * 2 ^ 200 ≤ 2 ^ 100 * 2 ^ 200 := mul_le_mul_of_nonneg_right this P0.le
        _ = 2 ^ 300 := by rw [← pow_add]
    obtain ⟨g3, v3, -⟩ := op_add r1 r2 (by
      have h1 := abs_le_of_sub x4
      rw [abs_of_pos σ0] at h1
      linarith only [h1, σ1, σ0, show (2 : ℝ) ^ 300 * 2 ≤ 2 ^ 1000 by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)])
    have x5 := (abs_le.1 x4).1
    rw [abs_of_pos σ0] at x5
    rw [← sback_pos g3 v3 (by linarith only [x5, σ0])]
    have fin := sback_spec g3 q1 q2 v3 (by
      rw [abs_of_pos σ0, ← hσ]
      have h2 := Real.exp_le_exp.2 (show -((1100 : ℕ) : ℝ) * Real.log 2 ≤ L by push_cast; linarith only [(abs_le.1 hL1).1, hL'])
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 P0.le
      refine le_trans (le_of_eq ?_) h3
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]; norm_num) x4
    rwa [← hσ, mul_assoc, show (2 : ℝ) ^ 200 * 2 ^ (-200 : ℤ) = 1 by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num, mul_one] at fin

end Mathri.Special.Beta.F64
