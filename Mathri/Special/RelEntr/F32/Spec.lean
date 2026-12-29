/-
**`rel_entrf` and `kl_divf` are within one ulp** (`reFn_spec`), around the logarithm of `Log.lean`:
the binary64 value is within `2^-26` relatively of the function (`ker_rel`), and one rounding follows.
-/
module

public import Mathri.Special.RelEntr.F32.Fn
public import Mathri.Special.RelEntr.F32.Log
import Mathri.Special.F32.RndClose26
import Mathri.Special.F64.CallD
import Mathri.Special.F64.NearU
import Mathri.F64.Abs
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Special.RelEntr.F32

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem t1 : (0 : ℝ) < 1 / 2 ^ 1000 ∧ (2 : ℝ) ^ 200 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 160 := by
  constructor <;> norm_num

/-- `|log r| ≤ 2^9` for `2^-300 ≤ r ≤ 2^300`. -/
private theorem log_size {r : ℝ} (h1 : 1 / 2 ^ 300 ≤ r) (h2 : r ≤ 2 ^ 300) : |Real.log r| ≤ 2 ^ 9 := by
  have p : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  have a := Real.log_le_log p h1
  have b := Real.log_le_log (p.trans_le h1) h2
  rw [one_div, Real.log_inv, Real.log_pow] at a
  rw [Real.log_pow] at b
  have L := Real.log_two_lt_d9
  push_cast at a b
  rw [abs_le]; constructor <;> linarith only [a, b, L]

/-- **Away from `x = y`.** -/
private theorem far_rel (k : Bool) {l : Binary64 → Binary64} (hl : IsLog l) {X Y D : Binary64}
    {x y : ℝ} (fX : Fin64 X) (fY : Fin64 Y) (fD : Fin64 D) (vX : val X = x) (vY : val Y = y)
    (hx1 : 1 / 2 ^ 149 ≤ x) (hx2 : x ≤ 2 ^ 128) (hy1 : 1 / 2 ^ 149 ≤ y) (hy2 : y ≤ 2 ^ 128)
    (eD : |val D - (x - y)| ≤ 1 / 2 ^ 53 * |x - y| + 1 / 2 ^ 1000) (hd : x ≤ 17 * |x - y|) :
    Fin64 (farF k l X Y D) ∧ |val (farF k l X Y D) - F k x y| ≤ 1 / 2 ^ 26 * |F k x y| + 1 / 2 ^ 152 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hy1
  obtain ⟨n0, n1⟩ := t1
  -- the quotient
  have r1 : 1 / 2 ^ 300 ≤ x / y := by
    rw [le_div_iff₀ hy]
    refine le_trans (mul_le_mul_of_nonneg_left hy2 (by positivity)) (le_trans ?_ hx1); norm_num
  have r2 : x / y ≤ 2 ^ 300 := by
    rw [div_le_iff₀ hy]
    refine hx2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hy1 (by positivity))); norm_num
  have r0 : 0 < x / y := div_pos hx hy
  have fq : Fin64 (X / Y) := div_fin fX fY (by rw [vY]; exact hy.ne') (by
    rw [vX, vY, abs_of_pos r0]; exact r2.trans (by norm_num))
  have eq := rerr (x / y)
  have vq : val (X / Y) = Formats.BinaryInterchange.Model.roundAt fmt (x / y) := by rw [div_val fY fq, vX, vY]
  rw [← vq, abs_of_pos r0] at eq
  obtain ⟨eq1, eq2⟩ := abs_le.1 eq
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (x / y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r1 (by positivity)); norm_num
  set q := val (X / Y)
  have q0 : 0 < q := by linarith only [eq1, n2, r0]
  -- its logarithm
  have hlq : |Real.log q - Real.log (x / y)| ≤ 1 / 2 ^ 51 := by
    have hs : |q / (x / y) - 1| ≤ 1 / 2 ^ 52 := by
      rw [div_sub_one r0.ne', abs_div, abs_of_pos r0, div_le_iff₀ r0, abs_le]
      constructor <;> linarith only [eq1, eq2, n2, r0]
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    have p : 0 < q / (x / y) := div_pos q0 r0
    rw [← Real.log_div q0.ne' r0.ne']
    have a := Real.log_le_sub_one_of_pos p
    have b := Real.one_sub_inv_le_log_of_pos p
    have c : (q / (x / y))⁻¹ ≤ 1 + 1 / 2 ^ 51 := by
      rw [inv_le_comm₀ p (by norm_num)]
      refine le_trans ?_ (by linarith only [s1] : (1 : ℝ) - 1 / 2 ^ 52 ≤ _); norm_num
    rw [abs_le]; constructor
    · linarith only [b, c]
    · refine a.trans (s2.trans (by norm_num))
  obtain ⟨fl, el⟩ := hl _ fq (by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 300) := by norm_num
    linarith only [this, eq1, n2, r1, r0])
  have hL := log_size r1 r2
  have hk := far_kl hx hy (by norm_num : (0 : ℝ) < 17) hd
  have hdl : |x - y| ≤ 35 * (x * Real.log (x / y) - (x - y)) + x * |Real.log (x / y)| := by
    have h1 := abs_sub (x * Real.log (x / y)) (x * Real.log (x / y) - (x - y))
    rw [show x * Real.log (x / y) - (x * Real.log (x / y) - (x - y)) = x - y by ring, abs_mul,
      abs_of_pos hx] at h1
    have h2 : 0 ≤ x * |Real.log (x / y)| := mul_nonneg hx.le (abs_nonneg _)
    have h3 : 0 ≤ x * Real.log (x / y) - (x - y) := by linarith only [hk, h2]
    rw [abs_of_nonneg h3] at h1
    linarith only [h1, h3]
  -- `|log(x/y)| ≥ 1/18`
  have hlow : x ≤ 18 * (x * |Real.log (x / y)|) := by
    rcases le_total x y with h | h
    · have := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
      rw [inv_div] at this
      have e : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
      have g0 : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div hx).2 h)
      rw [e, abs_neg, abs_of_nonneg g0]
      rw [abs_of_nonpos (by linarith only [h])] at hd
      have h3 : x / y ≤ 17 / 18 := by rw [div_le_iff₀ hy]; linarith only [hd]
      have := mul_le_mul_of_nonneg_left (show 1 / 18 ≤ Real.log (y / x) by linarith only [this, h3]) hx.le
      linarith only [this]
    · have := Real.one_sub_inv_le_log_of_pos r0
      rw [inv_div] at this
      have g0 : 0 ≤ Real.log (x / y) := Real.log_nonneg ((one_le_div hy).2 h)
      rw [abs_of_nonneg g0]
      rw [abs_of_nonneg (by linarith only [h])] at hd
      have h3 : y / x ≤ 16 / 17 := by rw [div_le_iff₀ hx]; linarith only [hd]
      have := mul_le_mul_of_nonneg_left (show 1 / 18 ≤ Real.log (x / y) by linarith only [this, h3]) hx.le
      linarith only [this]
  -- the product
  set L := Real.log (x / y)
  have eL : |val (l (X / Y)) - L| ≤ (1 / 2 ^ 32 + 1 / 2 ^ 46) * |L| := by
    have h1 := abs_sub_le (val (l (X / Y))) (Real.log q) L
    have h2 : |Real.log q| ≤ |L| + 1 / 2 ^ 51 := by
      have := abs_sub_abs_le_abs_sub (Real.log q) L; linarith only [this, hlq]
    have h3 : 1 / 18 ≤ |L| := by
      have := le_of_mul_le_mul_left (show x * 1 ≤ x * (18 * |L|) by linarith only [hlow]) hx
      linarith only [this]
    have h4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [h1, h2, h3, h4, el, hlq]
  have xL0 : 0 ≤ x * |L| := mul_nonneg hx.le (abs_nonneg _)
  have eP : |x * val (l (X / Y)) - x * L| ≤ (1 / 2 ^ 32 + 1 / 2 ^ 46) * (x * |L|) := by
    rw [← mul_sub, abs_mul, abs_of_pos hx]
    have := mul_le_mul_of_nonneg_left eL hx.le
    linarith only [this]
  have aP : |x * val (l (X / Y))| ≤ 2 * (x * |L|) := by
    have := abs_sub_abs_le_abs_sub (x * val (l (X / Y))) (x * L)
    rw [abs_mul x L, abs_of_pos hx] at this
    linarith only [this, eP, xL0]
  have big : x * |L| ≤ 2 ^ 137 := by
    refine (mul_le_mul hx2 hL (abs_nonneg _) (by positivity)).trans ?_; norm_num
  obtain ⟨fP, -, vP⟩ := op_mul fX fl (by
    rw [vX]; refine aP.trans (le_trans (mul_le_mul_of_nonneg_left big (by norm_num)) ?_); norm_num)
  rw [vX] at vP
  have n3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 160 := by norm_num
  have eP2 : |val (X * l (X / Y)) - x * L| ≤ (1 / 2 ^ 32 + 1 / 2 ^ 45) * (x * |L|) + 1 / 2 ^ 1000 := by
    have := abs_sub_le (val (X * l (X / Y))) (x * val (l (X / Y))) (x * L)
    linarith only [this, vP, eP, aP, xL0]
  unfold farF F
  cases k
  · simp only [Bool.false_eq_true, ite_false, sub_zero]
    refine ⟨fP, eP2.trans ?_⟩
    rw [abs_mul, abs_of_pos hx]
    linarith only [n3, xL0]
  · simp only [ite_true]
    set K := x * L - (x - y)
    have K0 : 0 ≤ K := by linarith only [hk, xL0]
    have hd2 : |x - y| ≤ 70 * K := by linarith only [hdl, hk, K0]
    have aD : |val D| ≤ 2 * |x - y| + 1 := by
      have := abs_sub_abs_le_abs_sub (val D) (x - y)
      have n4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
      linarith only [this, eD, n4, abs_nonneg (x - y)]
    have bd : |x - y| ≤ 2 ^ 128 := by rw [abs_le]; constructor <;> linarith only [hx, hy, hx2, hy2]
    have e3 : |val (X * l (X / Y)) - val D - K| ≤
        (1 / 2 ^ 32 + 1 / 2 ^ 45) * (x * |L|) + 1 / 2 ^ 53 * |x - y| + 2 / 2 ^ 1000 := by
      have := abs_sub (val (X * l (X / Y)) - x * L) (val D - (x - y))
      rw [show val (X * l (X / Y)) - x * L - (val D - (x - y)) = val (X * l (X / Y)) - val D - K by ring] at this
      linarith only [this, eP2, eD]
    have e4 : |val (X * l (X / Y)) - val D| ≤ 2 * K + 1 := by
      have := abs_sub_abs_le_abs_sub (val (X * l (X / Y)) - val D) K
      rw [abs_of_nonneg K0] at this
      have n4 : (2 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
      linarith only [this, e3, n4, hk, hd2, K0]
    have bK : K ≤ 2 ^ 138 := by
      have := le_abs_self (x * L); rw [abs_mul, abs_of_pos hx] at this
      have := neg_le_abs (x - y)
      have n4 : (2 : ℝ) ^ 137 + 2 ^ 128 ≤ 2 ^ 138 := by norm_num
      show x * L - (x - y) ≤ _
      linarith only [‹x * L ≤ x * |L|›, ‹-(x - y) ≤ |x - y|›, big, bd, n4]
    obtain ⟨fS, -, vS⟩ := op_sub fP fD (by
      refine e4.trans (le_trans (add_le_add_left (mul_le_mul_of_nonneg_left bK (by norm_num)) 1) ?_)
      norm_num)
    refine ⟨fS, ?_⟩
    rw [abs_of_nonneg K0]
    have := abs_sub_le (val (X * l (X / Y) - D)) (val (X * l (X / Y)) - val D) K
    have n5 : (3 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
    have vS' : |val (X * l (X / Y) - D) - (val (X * l (X / Y)) - val D)| ≤
        1 / 2 ^ 53 * |val (X * l (X / Y)) - val D| + 1 / 2 ^ 1000 := vS
    have e5 : |val (X * l (X / Y)) - val D| ≤ 2 * K + 2 / 2 ^ 1000 := by
      have := abs_sub_abs_le_abs_sub (val (X * l (X / Y)) - val D) K
      rw [abs_of_nonneg K0] at this
      linarith only [this, e3, hk, hd2, K0]
    have n6 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 152 := by norm_num
    linarith only [this, vS', e3, e5, hk, hd2, K0, n5, n6, n0]

/-- **Near `x = y`.** -/
private theorem near_rel (k b : Bool) {X D : Binary64} {x y : ℝ} (fX : Fin64 X) (fD : Fin64 D)
    (vX : val X = x) (hx1 : 1 / 2 ^ 149 ≤ x) (hx2 : x ≤ 2 ^ 128)
    (vD : val D = x - y) (hd : 15 * |x - y| ≤ x) :
    Fin64 (nearF k b X D) ∧ |val (nearF k b X D) - F k x y| ≤ 1 / 2 ^ 26 * |F k x y| + 1 / 2 ^ 152 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hW : |(x - y) / x| ≤ 1 / 15 := by
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]; linarith only [hd]
  have ser := ser_kl hx hW 8
  have sz := near_kl hx hW
  obtain ⟨n0, -⟩ := t1
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have fw : Fin64 (D / X) := div_fin fD fX (by rw [vX]; exact hx.ne') (by
    rw [vD, vX]; exact hW.trans (by norm_num))
  have ew := rerr ((x - y) / x)
  have vw : val (D / X) = Formats.BinaryInterchange.Model.roundAt fmt ((x - y) / x) := by
    rw [div_val fX fw, vD, vX]
  rw [← vw] at ew
  have hs8 : |RelEntr.ser 8 ((x - y) / x)| ≤ 3 / 5 := by
    rw [RelEntr.ser]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have t : ∀ i ∈ Finset.range 8, |((x - y) / x) ^ i / ((i : ℝ) + 2)| ≤ (1 / 15) ^ i / (i + 2) := fun i _ => by
      rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < i + 2)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hW i) (by positivity)
    refine (Finset.sum_le_sum t).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hd2 : |x - y| ≤ 2 ^ 128 := by linarith only [hd, hx2, abs_nonneg (x - y)]
  have e8 : |(x - y) / x| ^ 8 ≤ (1 / 15) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hW 8
  have hP0 : (x - y) * ((x - y) / x) = |x - y| * |(x - y) / x| := by
    rw [← abs_mul, abs_of_nonneg]
    rw [show (x - y) * ((x - y) / x) = (x - y) * (x - y) / x by ring]
    exact div_nonneg (mul_self_nonneg _) hx.le
  have hF : F k x y = x * Real.log (x / y) - (x - y) + if k then 0 else x - y := by
    unfold F; cases k <;> simp
  generalize hd' : x - y = d at *
  generalize hw' : d / x = W at *
  obtain ⟨fq, eq⟩ := q8_spec b (w := D / X) (W := W) fw hW (by
    linarith only [ew, hW, n1, show (1 : ℝ) / 2 ^ 53 * (1 / 15) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 56 by norm_num])
  -- the product `d·w`
  have aw : |val (D / X)| ≤ 1 / 14 := by
    have := abs_sub_abs_le_abs_sub (val (D / X)) W
    linarith only [this, ew, hW, n1, show (1 : ℝ) / 2 ^ 53 * (1 / 15) + 1 / 2 ^ 60 ≤ 1 / 14 - 1 / 15 by norm_num]
  have d0 := abs_nonneg d
  have bp : |d * val (D / X)| ≤ |d| * (1 / 14) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left aw d0
  obtain ⟨fp, -, vp⟩ := op_mul fD fw (by
    rw [vD]; refine bp.trans (le_trans (mul_le_mul_of_nonneg_right hd2 (by norm_num)) ?_); norm_num)
  rw [vD] at vp
  set P := d * W
  have hPa : |d * W| = P := by rw [abs_mul]; exact hP0.symm
  have P0 : 0 ≤ P := hP0 ▸ mul_nonneg d0 (abs_nonneg _)
  have ep : |val (D * (D / X)) - P| ≤ 1 / 2 ^ 51 * P + 1 / 2 ^ 800 := by
    have h1 : |d * val (D / X) - P| ≤ 1 / 2 ^ 53 * P + |d| * (1 / 2 ^ 1000) := by
      rw [show d * val (D / X) - P = d * (val (D / X) - W) by simp only [P]; ring, abs_mul]
      have := mul_le_mul_of_nonneg_left ew d0
      rw [hP0]; linarith only [this]
    have h2 := abs_sub_abs_le_abs_sub (d * val (D / X)) P
    rw [abs_of_nonneg P0] at h2
    have h3 := abs_sub_le (val (D * (D / X))) (d * val (D / X)) P
    have h4 := mul_le_mul_of_nonneg_right hd2 n0.le
    have h5 : (2 : ℝ) ^ 128 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 + 1 / 2 ^ 53 * (2 ^ 128 * (1 / 2 ^ 1000)) ≤
      1 / 2 ^ 800 := by norm_num
    linarith only [h1, h2, h3, h4, h5, vp, P0]
  have bP : P ≤ 2 ^ 128 * (1 / 15) := by
    rw [hP0]; exact mul_le_mul hd2 hW (abs_nonneg _) (by positivity)
  -- times the polynomial
  have n8 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 200 := by norm_num
  have n9 : (0 : ℝ) < 1 / 2 ^ 800 := by positivity
  set p := val (D * (D / X))
  set Q := val (q8 b (D / X))
  set S := RelEntr.ser 8 W
  have aQ : |Q| ≤ 7 / 10 := by
    have := abs_sub_abs_le_abs_sub Q S
    linarith only [this, eq, hs8, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 10 by norm_num]
  have epq : |p * Q - P * S| ≤ 1 / 2 ^ 49 * P + 1 / 2 ^ 800 := by
    rw [show p * Q - P * S = (p - P) * Q + P * (Q - S) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul P, abs_of_nonneg P0]
    have a := mul_le_mul ep aQ (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_left eq P0
    linarith only [a, b, P0, n9]
  have aPS : |P * S| ≤ 3 / 5 * P := by
    rw [abs_mul, abs_of_nonneg P0]; have := mul_le_mul_of_nonneg_left hs8 P0; linarith only [this]
  have apq : |p * Q| ≤ P + 1 / 2 ^ 800 := by
    have := abs_sub_abs_le_abs_sub (p * Q) (P * S)
    linarith only [this, epq, aPS, P0]
  have eS : |x * Real.log (x / y) - d - P * S| ≤ 1 / 2 ^ 31 * P := by
    refine ser.trans ?_
    have := mul_le_mul_of_nonneg_left (show |W| ^ 8 * (15 / 14) ≤ 1 / 2 ^ 31 by
      linarith only [e8, show ((1 : ℝ) / 15) ^ 8 * (15 / 14) ≤ 1 / 2 ^ 31 by norm_num]) P0
    linarith only [this]
  set G := x * Real.log (x / y) - d
  have big : (1 : ℝ) + 2 ^ 128 + 1 ≤ 2 ^ 1000 := by norm_num
  have n10 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  have n11 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have n12 : (1 : ℝ) / 2 ^ 200 * 8 ≤ 1 / 2 ^ 152 := by norm_num
  unfold nearF
  dsimp only
  rw [hF]
  cases k
  · -- `d + d·w·q`
    simp only [Bool.false_eq_true, ite_false]
    -- one or two roundings
    have hma : Fin64 (ma b (D * (D / X)) (q8 b (D / X)) D) ∧
        |val (ma b (D * (D / X)) (q8 b (D / X)) D) - (p * Q + d)| ≤
          1 / 2 ^ 53 * (3 * |p * Q| + |d|) + 1 / 2 ^ 200 := by
      cases b
      · obtain ⟨f1, -, v1⟩ := op_mul fp fq (by
          refine apq.trans ?_; linarith only [bP, n8, n10, big, show (2 : ℝ) ^ 128 * (1 / 15) ≤ 2 ^ 128 by norm_num])
        have a1 := abs_sub_abs_le_abs_sub (val (D * (D / X) * q8 false (D / X))) (p * Q)
        obtain ⟨f2, -, v2⟩ := op_add f1 fD (by
          rw [vD]; refine (abs_add_le _ _).trans ?_
          linarith only [a1, v1, apq, bP, n8, n10, n11, big, hd2,
            show 4 * (2 : ℝ) ^ 128 + 4 ≤ 2 ^ 1000 by norm_num, P0])
        rw [vD] at v2
        refine ⟨f2, ?_⟩
        have a2 := abs_add_le (val (D * (D / X) * q8 false (D / X))) d
        have a3 := abs_sub_le (val (D * (D / X) * q8 false (D / X) + D))
          (val (D * (D / X) * q8 false (D / X)) + d) (p * Q + d)
        rw [show val (D * (D / X) * q8 false (D / X)) + d - (p * Q + d) =
          val (D * (D / X) * q8 false (D / X)) - p * Q by ring] at a3
        change |val (D * (D / X) * q8 false (D / X) + D) - _| ≤ _
        have n13 : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
        linarith only [a1, a2, a3, v1, v2, n13, n0, abs_nonneg (p * Q)]
      · have hb : |p * Q + val D| ≤ 2 ^ (1023 : ℤ) := by
          rw [vD]; refine (abs_add_le _ _).trans (le_trans ?_ big900)
          linarith only [apq, bP, n8, n10, big, hd2, show 2 * (2 : ℝ) ^ 128 + 4 ≤ 2 ^ 1000 by norm_num]
        have f2 : Fin64 (ExecFloat.Binary.fma (D * (D / X)) (q8 true (D / X)) D) := fma_fin fp fq fD hb
        refine ⟨f2, ?_⟩
        have := rerr (p * Q + val D)
        rw [← fma_val f2, vD] at this
        change |val (ExecFloat.Binary.fma (D * (D / X)) (q8 true (D / X)) D) - _| ≤ _
        have a2 := abs_add_le (p * Q) d
        linarith only [this, a2, n11, abs_nonneg (p * Q)]
    refine ⟨hma.1, ?_⟩
    rw [show G + d = x * Real.log (x / y) by simp only [G]; ring] at *
    have e6 : |p * Q + d - x * Real.log (x / y)| ≤ 1 / 2 ^ 30 * P + 1 / 2 ^ 800 := by
      have := abs_sub_le (p * Q) (P * S) G
      rw [abs_sub_comm (P * S) G] at this
      rw [show p * Q + d - x * Real.log (x / y) = p * Q - G by simp only [G]; ring]
      linarith only [this, epq, eS, P0]
    have hPd : P ≤ |d| * (1 / 15) := by rw [hP0]; exact mul_le_mul_of_nonneg_left hW d0
    -- `|x·log(x/y)| ≥ |d|/2`
    have hlow : |d| ≤ 2 * |x * Real.log (x / y)| := by
      have := abs_sub (x * Real.log (x / y)) G
      rw [show x * Real.log (x / y) - G = d by simp only [G]; ring] at this
      have h1 : |G| ≤ 11 / 20 * P := by rw [abs_le]; constructor <;> linarith only [sz.1, sz.2, P0]
      linarith only [this, h1, hPd, d0]
    have := abs_sub_le (val (ma b (D * (D / X)) (q8 b (D / X)) D)) (p * Q + d) (x * Real.log (x / y))
    linarith only [this, hma.2, e6, apq, hPd, hlow, n8, n12, d0, P0]
  · -- `d·w·q`
    simp only [ite_true, add_zero]
    obtain ⟨f1, -, v1⟩ := op_mul fp fq (by
      refine apq.trans ?_; linarith only [bP, n8, n10, big, show (2 : ℝ) ^ 128 * (1 / 15) ≤ 2 ^ 128 by norm_num])
    refine ⟨f1, ?_⟩
    have g0 : 0 ≤ G := le_trans (by linarith only [P0]) sz.1
    rw [abs_of_nonneg g0]
    have a := abs_sub_le (val (D * (D / X) * q8 b (D / X))) (p * Q) G
    have a2 := abs_sub_le (p * Q) (P * S) G
    rw [abs_sub_comm (P * S) G] at a2
    linarith only [a, a2, v1, epq, apq, eS, sz.1, P0, n8, n11, n12]

private theorem val_bounds {x : Binary32} (fx : F32.Fin32 x) (hx : 0 < F32.val x) :
    1 / 2 ^ 149 ≤ F32.val x ∧ F32.val x ≤ 2 ^ 128 := by
  constructor
  · obtain ⟨n, e, hn, -, he⟩ := F32.onGrid_val fx
    have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
    have hn0 : 0 < (n : ℝ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) p.le
      rw [hn] at hx; linarith only [this, hx]
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 < n := by exact_mod_cast hn0
      exact_mod_cast this
    rw [hn, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]
    refine (zpow_le_zpow_right₀ (by norm_num) he).trans ?_
    have := mul_le_mul_of_nonneg_right hn1 p.le
    linarith only [this]
  · refine (le_abs_self _).trans ((F32.abs_val_le_max fx).trans ?_)
    rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **The kernel is faithful.** -/
theorem ker_spec (k b : Bool) {l : Binary64 → Binary64} (hl : IsLog l) {x y : Binary32}
    (fx : F32.Fin32 x) (fy : F32.Fin32 y) (hx : 0 < F32.val x) (hy : 0 < F32.val y) :
    Pow.Close32 (ker k b l x y) (F k (F32.val x) (F32.val y)) 0 := by
  obtain ⟨fX, vX⟩ := ext_spec fx
  obtain ⟨fY, vY⟩ := ext_spec fy
  obtain ⟨x1, x2⟩ := val_bounds fx hx
  obtain ⟨y1, y2⟩ := val_bounds fy hy
  unfold ker
  dsimp only
  set X := extF x
  set Y := extF y
  set x' := F32.val x
  set y' := F32.val y
  have bd : |x' - y'| ≤ 2 ^ 128 := by rw [abs_le]; constructor <;> linarith only [hx, hy, x2, y2]
  obtain ⟨fD, vD, eD⟩ := op_sub fX fY (by rw [vX, vY]; exact bd.trans (by norm_num))
  rw [vX, vY] at vD eD
  obtain ⟨fA, vA⟩ : Fin64 (absF (X - Y)) ∧ val (absF (X - Y)) = |val (X - Y)| := by
    unfold absF; rw [Mathri.F64.absW_eq]; exact ⟨abs_fin fD, val_abs fD⟩
  have h16 : Fin64 (d64 w16) ∧ val (d64 w16) = 16 := by
    have := of_decodes (w := w16) (q := 16) (by decide +kernel); exact_mod_cast this
  have n0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 149) := by norm_num
  have aD := abs_sub_abs_le_abs_sub (val (X - Y)) (x' - y')
  have aD' := abs_sub_abs_le_abs_sub (x' - y') (val (X - Y))
  rw [abs_sub_comm (x' - y')] at aD'
  have d0 := abs_nonneg (x' - y')
  obtain ⟨fM, -, eM⟩ := op_mul h16.1 fA (by
    rw [vA, h16.2, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith only [aD, eD, bd, d0, n0, show 20 * (2 : ℝ) ^ 128 + 20 ≤ 2 ^ 1000 by norm_num,
      show (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 149) ≤ 1 by norm_num])
  rw [vA, h16.2, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg (val (X - Y))) :
    (0 : ℝ) ≤ 16 * |val (X - Y)|)] at eM
  obtain ⟨m1, m2⟩ := abs_le.1 eM
  split_ifs with h
  · have h' := (lt_iff fX fM).1 h
    rw [vX] at h'
    obtain ⟨f, e⟩ := far_rel k hl fX fY fD vX vY x1 x2 y1 y2 eD (by
      linarith only [h', m2, aD, eD, d0, n0, x1])
    exact rnd_close26 f e
  · have h' := not_lt.1 (fun h' => h ((lt_iff fX fM).2 h'))
    rw [vX] at h'
    have hd : 15 * |x' - y'| ≤ x' := by linarith only [h', m1, aD', eD, d0, n0, x1]
    obtain ⟨s1, s2⟩ := abs_le.1 (show |x' - y'| ≤ x' / 15 by linarith only [hd])
    have vD' : val (X - Y) = x' - y' := by
      rw [vD, ← vX, ← vY]
      exact sterbenz (onGrid_val fX) (onGrid_val fY) (by rw [vX, vY]; linarith only [s2, hx, s1])
        (by rw [vX, vY]; linarith only [s1, hx])
    obtain ⟨f, e⟩ := near_rel k b fX fD vX x1 x2 vD' hd
    exact rnd_close26 f e

/-- **The program is within one ulp**, around a logarithm `IsLog`. -/
theorem reFn_spec (k b : Bool) (nm sfx : String) {l : Fn1D} (hl : IsLog l.run) (name : String) :
    Spec32 k (reFn k b nm sfx l name).run 0 := by
  rw [show (reFn k b nm sfx l name).run = shell k (ker k b l.run) from
    funext₂ fun x y => reFn_run k b nm sfx l name x y]
  exact ⟨fun x y fx fy hx hy => by
    rw [shell_main k _ fx fy hx hy]; exact ker_spec k b hl fx fy hx hy, shell_ends k _⟩

end Mathri.Special.RelEntr.F32
