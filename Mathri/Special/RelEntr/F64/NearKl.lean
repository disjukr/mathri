/-
`kl_div` near `x = y` (`near_kl'`): the last operation rounds a real within `3·2^-56` relatively of the
function, which is at least `9/20·P`, `P = d·w`, `w = d/x`. The errors of `p = RN(d·w)` and of `w` are computed.
-/
module

public import Mathri.Special.RelEntr.F64.Near
import Mathri.Special.RelEntr.F64.Arith
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The error of `w·r` for the remainder `r` near `R1 = w·X - D`. -/
private theorem wr_err {u' P D W w r R1 : ℝ} (hP : P = |D| * |W|) (u0 : 0 ≤ u') (us : u' ≤ 1 / 100000)
    (P0 : 0 ≤ P) (ew' : |w - W| ≤ 101 / 100 * u' * |W|) (eR0 : |R1| ≤ 101 / 100 * u' * |D|)
    (er : |r - R1| ≤ u' * |R1| + 1 / 2 ^ 1000)
    (tD : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10000 * (u' * |D|)) :
    |w * r - W * R1| ≤ 1 / 4000 * (u' * P) ∧ |w * r| ≤ 51 / 50 * (u' * P) := by
  have D0 := abs_nonneg D
  have uD : 0 ≤ u' * |D| := mul_nonneg u0 D0
  have uP : 0 ≤ u' * P := mul_nonneg u0 P0
  have uuP : u' * (u' * P) ≤ 1 / 100000 * (u' * P) := mul_le_mul_of_nonneg_right us uP
  have er2 : |r - R1| ≤ 1 / 5000 * (u' * |D|) := by
    have := mul_le_mul_of_nonneg_left eR0 u0
    have := mul_le_mul_of_nonneg_right us uD
    linarith only [er, tD, ‹u' * |R1| ≤ u' * (101 / 100 * u' * |D|)›, this, uD]
  have ar : |r| ≤ 51 / 50 * (u' * |D|) := by
    have := abs_sub_abs_le_abs_sub r R1; linarith only [this, er2, eR0, uD]
  have uPe : u' * |D| * |W| = u' * P := by rw [hP]; ring
  have ewr : |w * r - W * R1| ≤ 1 / 4000 * (u' * P) := by
    rw [show w * r - W * R1 = (w - W) * r + W * (r - R1) by ring]
    have k1 := pm ew' ar
    have k2 := pm (le_refl |W|) er2
    have := abs_add_le ((w - W) * r) (W * (r - R1))
    rw [show 101 / 100 * u' * |W| * (51 / 50 * (u' * |D|)) = 101 / 100 * (51 / 50) * (u' * (u' * |D| * |W|)) by ring,
      uPe] at k1
    rw [show |W| * (1 / 5000 * (u' * |D|)) = 1 / 5000 * (u' * |D| * |W|) by ring, uPe] at k2
    linarith only [this, k1, k2, uuP, uP]
  have awr0 : |W * R1| ≤ 101 / 100 * (u' * P) := by
    have := pm (le_refl |W|) eR0
    rw [show |W| * (101 / 100 * u' * |D|) = 101 / 100 * (u' * |D| * |W|) by ring, uPe] at this; exact this
  have awr : |w * r| ≤ 51 / 50 * (u' * P) := by
    have := abs_sub_abs_le_abs_sub (w * r) (W * R1); linarith only [this, ewr, awr0, uP]
  exact ⟨ewr, awr⟩

/-- The error of `A`, half of `s = e - m` rounded, `m` the rounded `w·r`. -/
private theorem half_err {u' P E1 W R1 w r e m s A : ℝ} (P0 : 0 ≤ P) (u0 : 0 ≤ u') (us : u' ≤ 1 / 100000)
    (tP' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10000 * (u' * P)) (eE1 : |E1| ≤ 101 / 100 * (u' * P))
    (ee : |e - E1| ≤ u' * |E1| + 1 / 2 ^ 1000)
    (awr : |w * r| ≤ 51 / 50 * (u' * P)) (ewr : |w * r - W * R1| ≤ 1 / 4000 * (u' * P))
    (a3' : |s| ≤ 21 / 10 * (u' * P)) (e1 : |m - w * r| ≤ u' * |w * r| + 1 / 2 ^ 1000)
    (e2 : |s - (e - m)| ≤ u' * |e - m| + 1 / 2 ^ 1000)
    (k2 : u' * |e - m| ≤ u' * (51 / 50 * (u' * P) + 52 / 50 * (u' * P)))
    (e3 : |A - s * (1 / 2)| ≤ u' * (|s| * (1 / 2)) + 1 / 2 ^ 1000) :
    |A - (E1 - W * R1) / 2| ≤ 1 / 500 * (u' * P) := by
  have uP : 0 ≤ u' * P := mul_nonneg u0 P0
  have uuP : u' * (u' * P) ≤ 1 / 100000 * (u' * P) := mul_le_mul_of_nonneg_right us uP
  have ke := mul_le_mul_of_nonneg_left eE1 u0
  have kr := mul_le_mul_of_nonneg_left awr u0
  have k3 := mul_le_mul_of_nonneg_left a3' u0
  have t1 := abs_sub_le A (s * (1 / 2)) ((E1 - W * R1) / 2)
  have t2 : |s * (1 / 2) - (E1 - W * R1) / 2| ≤
      1 / 2 * (|s - (e - m)| + |e - E1| +
        |m - w * r| + |w * r - W * R1|) := by
    rw [show s * (1 / 2) - (E1 - W * R1) / 2 =
      1 / 2 * ((s - (e - m)) + (e - E1) +
        -(m - w * r) + -(w * r - W * R1)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (abs_add4 _ _ _ _).trans ?_
    rw [abs_neg, abs_neg]
  linarith only [t1, t2, e1, e2, e3, ee, ewr, ke, kr, k2, k3, uuP, tP', uP]

/-- The error of `pw·q`, `pw` the rounded `p·w`. -/
private theorem pwq_err {u' P W S p w q pw : ℝ} (u0 : 0 ≤ u') (P0 : 0 ≤ P)
    (tP' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10000 * (u' * P)) (e4 : |pw - p * w| ≤ u' * |p * w| + 1 / 2 ^ 1000)
    (epw : |p * w - P * W| ≤ 7 / 2 * u' * (P * |W|)) (apw0 : |p * w| ≤ 5 / 4 * (P * |W|)) (bq : |q| ≤ 41 / 100)
    (eqS : |q - S| ≤ 23 / 16 * u') :
    |pw * q - P * W * S| ≤ 17 / 5 * (u' * (P * |W|)) + 1 / 10000 * (u' * P) := by
  have uP : 0 ≤ u' * P := mul_nonneg u0 P0
  have uPa0 : 0 ≤ u' * (P * |W|) := mul_nonneg u0 (mul_nonneg P0 (abs_nonneg W))
  have k4 := mul_le_mul_of_nonneg_left apw0 u0
  rw [show pw * q - P * W * S = (pw - P * W) * q + P * W * (q - S) by ring]
  have t := abs_sub_le pw (p * w) (P * W)
  have k5 := pm (show |pw - P * W| ≤ 19 / 4 * (u' * (P * |W|)) + 1 / 10000 * (u' * P) by
    linarith only [t, e4, epw, k4, tP', uPa0]) bq
  have k6 := pm (show |P * W| ≤ P * |W| by rw [abs_mul, abs_of_nonneg P0]) eqS
  have := abs_add_le ((pw - P * W) * q) (P * W * (q - S))
  linarith only [this, k5, k6, uPa0, uP]

/-- **`kl_div` near `x = y`.** -/
theorem near_kl' (b : Bool) {x d : Binary64} {y : ℝ} (fx : Fin64 x) (fd : Fin64 d)
    (vd : val d = val x - y) (hX1 : 1 / 2 ^ 428 ≤ val x) (hX2 : val x ≤ 2 ^ 480)
    (hd : 32 * |val x - y| ≤ val x) (h0 : val x / 2 ^ 55 ≤ |val x - y|) :
    Good (nearK true b x d) (F true (val x) y) := by
  obtain ⟨a1, a2, hP, tP, hP3, fw, ew, fp, ep1, ep⟩ := head fx fd rfl vd hX1 hX2 hd h0
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  obtain ⟨s1, s2, -, -⟩ := series hX a2
  have hS := ser1_le a2
  obtain ⟨fq, eq⟩ := q13_spec b (w := d / x) (W := (val x - y) / val x) fw (a2.trans (by norm_num)) (by
    refine ew.trans (le_trans (mul_le_mul_of_nonneg_left a2 (by positivity)) ?_); norm_num)
  have hW : (val x - y) / val x * val x = val x - y := div_mul_cancel₀ _ hX.ne'
  have hM : |(val x - y) / val x| * val x = |val x - y| := by
    rw [abs_div, abs_of_pos hX, div_mul_cancel₀ _ hX.ne']
  set X := val x
  generalize X - y = D at *
  set W := D / X
  set P := D * W
  set S := ser1 W
  obtain ⟨u', hu⟩ : ∃ u' : ℝ, u' = 1 / 2 ^ 53 := ⟨_, rfl⟩
  have u0 : 0 ≤ u' := by rw [hu]; positivity
  have a0 : 0 ≤ |W| := abs_nonneg _
  have D0 := abs_nonneg D
  have P0 : 0 ≤ P := hP ▸ mul_nonneg D0 a0
  have ew' : |val (d / x) - W| ≤ 101 / 100 * u' * |W| := by rw [hu]; linarith only [ew]
  obtain ⟨bw, bp, bq, -, epw⟩ := prods (P := P) (W := W) (S := S) (w := val (d / x))
    (p := val (d * (d / x))) (q := val (q13 b (d / x))) hu rfl P0 hS ew'
    (by rw [hu]; linarith only [ep]) (by rw [hu]; linarith only [eq])
  have lw : 9 / 10 * |W| ≤ |val (d / x)| := by
    have := abs_sub_abs_le_abs_sub W (val (d / x))
    rw [abs_sub_comm] at this; linarith only [this, ew, a0]
  have uP : 0 ≤ u' * P := mul_nonneg u0 P0
  have tP' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10000 * (u' * P) := by
    refine tP.trans ?_
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 390 ≤ 1 / 10000 * (1 / 2 ^ 53)) P0; rw [hu]; linarith only [this]
  have us : u' ≤ 1 / 100000 := by rw [hu]; norm_num
  have uuP : u' * (u' * P) ≤ 1 / 100000 * (u' * P) := mul_le_mul_of_nonneg_right us uP
  have e484 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by rw [zpow_neg, one_div]; norm_cast
  have e500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast
  have pP : (0 : ℝ) < 2 ^ 480 := by positivity
  have n1 : (2 : ℝ) ^ 480 * 100 ≤ 2 ^ 500 := by norm_num
  have n2 : (2 : ℝ) ^ 480 * 100 ≤ 2 ^ 998 := by norm_num
  have n3 : (2 : ℝ) ^ 480 * 100 ≤ 2 ^ 1000 := by norm_num
  have dw0 : (1 : ℝ) / 2 ^ 484 ≤ |val (d / x)| := le_trans (by norm_num) ((mul_le_mul_of_nonneg_left a1 (by norm_num)).trans lw)
  have dD0 : (1 : ℝ) / 2 ^ 484 ≤ |D| := by
    refine le_trans ?_ h0
    rw [div_eq_mul_one_div X]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)); norm_num
  have dX0 : (1 : ℝ) / 2 ^ 484 ≤ |X| := by rw [abs_of_pos hX]; exact le_trans (by norm_num) hX1
  have bw1 : |val (d / x)| ≤ 1 := by linarith only [bw, a2]
  -- the error of `p`
  have aDw : 9 / 10 * P ≤ |D * val (d / x)| := by
    rw [abs_mul, hP]; have := mul_le_mul_of_nonneg_left lw D0; linarith only [this]
  have eE1 : |D * val (d / x) - val (d * (d / x))| ≤ 101 / 100 * (u' * P) := by
    rw [abs_sub_comm, hu]; linarith only [ep1]
  obtain ⟨fe, ee⟩ := res_spec b fd fw fp (by rw [vd, e484]; exact dD0)
    (by rw [vd, e500]; linarith only [hd, hX2, n1, D0, pP])
    (by rw [e484]; exact dw0) (by rw [e500]; linarith only [bw1, n1, one_le_pow₀ (n := 480) (by norm_num : (1 : ℝ) ≤ 2)])
    (by rw [vd]; refine eE1.trans ?_; rw [hu]; linarith only [aDw, P0])
  rw [vd, ← hu] at ee
  -- the error of `w`
  have hR : D * val (d / x) - P = W * (val (d / x) * X - D) := by
    simp only [P]; rw [← hW]; ring
  have eR0 : |val (d / x) * X - D| ≤ 101 / 100 * u' * |D| := by
    rw [show val (d / x) * X - D = (val (d / x) - W) * X by rw [sub_mul, hW], abs_mul, abs_of_pos hX]
    refine (mul_le_mul_of_nonneg_right ew' hX.le).trans (le_of_eq ?_)
    rw [mul_assoc, hM]
  have awX : 9 / 10 * |D| ≤ |val (d / x) * X| := by
    rw [abs_mul, abs_of_pos hX]; have := mul_le_mul_of_nonneg_right lw hX.le; linarith only [this, hM]
  obtain ⟨fr, er⟩ := res_spec b fw fx fd (by rw [e484]; exact dw0)
    (by rw [e500]; linarith only [bw1, n1, one_le_pow₀ (n := 480) (by norm_num : (1 : ℝ) ≤ 2)])
    (by rw [e484]; exact dX0) (by rw [e500, abs_of_pos hX]; linarith only [hX2, n1, pP])
    (by rw [vd]; refine eR0.trans ?_; rw [hu]; linarith only [awX, D0])
  rw [vd, ← hu] at er
  set e := res b d (d / x) (d * (d / x))
  set r := res b (d / x) x d
  set w := val (d / x)
  set p := val (d * (d / x))
  set q := val (q13 b (d / x))
  set E1 := D * w - p
  set R1 := w * X - D
  have tD : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 10000 * (u' * |D|) := by
    refine tP'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ u0) (by norm_num))
    rw [hP]; exact mul_le_of_le_one_right D0 (by linarith only [a2])
  obtain ⟨ewr, awr⟩ := wr_err hP u0 us P0 ew' eR0 er tD
  have uP3 : u' * P ≤ 2 ^ 480 := (mul_le_of_le_one_left P0 (by linarith only [us])).trans hP3
  -- their combination, halved
  obtain ⟨f1, -, e1⟩ := op_mul fw fr (by linarith only [awr, uP3, n3, pP])
  have ke := mul_le_mul_of_nonneg_left eE1 u0
  have kr := mul_le_mul_of_nonneg_left awr u0
  rw [← hu] at e1
  have ae : |val e| ≤ 51 / 50 * (u' * P) := by
    have := abs_sub_abs_le_abs_sub (val e) E1; linarith only [this, ee, eE1, ke, uuP, tP', uP]
  have a1' : |val ((d / x) * r)| ≤ 52 / 50 * (u' * P) := by
    have := abs_sub_abs_le_abs_sub (val ((d / x) * r)) (w * val r); linarith only [this, e1, awr, kr, uuP, tP', uP]
  have a2' := abs_sub (val e) (val ((d / x) * r))
  obtain ⟨f2, -, e2⟩ := op_sub fe f1 (by linarith only [a2', ae, a1', uP3, n3, pP, uP])
  obtain ⟨fH, vH⟩ := half_spec
  have k2 := mul_le_mul_of_nonneg_left (a2'.trans (add_le_add ae a1')) u0
  rw [← hu] at e2
  have a3' : |val (e - (d / x) * r)| ≤ 21 / 10 * (u' * P) := by
    have := abs_sub_abs_le_abs_sub (val (e - (d / x) * r)) (val e - val ((d / x) * r))
    linarith only [this, e2, a2', ae, a1', k2, uuP, tP', uP]
  obtain ⟨f3, -, e3⟩ := op_mul f2 fH (by
    rw [vH, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [a3', uP3, n3, pP, uP])
  rw [vH, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hu] at e3
  set A := (e - (d / x) * r) * d64 wH
  have k3 := mul_le_mul_of_nonneg_left a3' u0
  have eA := half_err P0 u0 us tP' eE1 ee awr ewr a3' e1 e2 k2 e3
  have aA : |val A| ≤ 6 / 5 * (u' * P) := by
    have := abs_sub_abs_le_abs_sub (val A) (val (e - (d / x) * r) * (1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [this, e3, a3', k3, uuP, tP', uP]
  -- `p·w` and the tail
  have hPa : 0 ≤ P * |W| := mul_nonneg P0 a0
  have hPa1 : P * |W| ≤ 1 / 32 * P := by
    have := mul_le_mul_of_nonneg_left a2 P0; linarith only [this]
  have uPa : u' * (P * |W|) ≤ 1 / 32 * (u' * P) := by
    have := mul_le_mul_of_nonneg_left hPa1 u0; linarith only [this]
  have uPa0 := mul_nonneg u0 hPa
  have apw0 : |p * w| ≤ 5 / 4 * (P * |W|) := by have := pm bp bw; linarith only [this, hPa]
  obtain ⟨f4, -, e4⟩ := op_mul fp fw (by linarith only [apw0, hPa1, hP3, n3, pP])
  rw [← hu] at e4
  set pw := val (d * (d / x) * (d / x))
  have k4 := mul_le_mul_of_nonneg_left apw0 u0
  have e5 := pwq_err u0 P0 tP' e4 epw apw0 bq (by rw [hu]; linarith only [eq] : |q - S| ≤ 23 / 16 * u')
  have apw : |pw| ≤ 13 / 10 * (P * |W|) + 1 / 10000 * (u' * P) := by
    have := abs_sub_abs_le_abs_sub pw (p * w)
    have := mul_le_mul_of_nonneg_right us hPa
    linarith only [‹|pw| - |p * w| ≤ |pw - p * w|›, this, e4, apw0, k4, tP', hPa]
  have uP2 : u' * P ≤ 1 / 100000 * P := mul_le_mul_of_nonneg_right us P0
  have apq : |pw * q| ≤ 27 / 50 * (1 / 32 * P) := by
    have := pm apw bq; linarith only [this, hPa1, uP2, P0, uP]
  obtain ⟨f5, e6⟩ := ma_err b f4 fq f3 (by linarith only [apq, hP3, n2, pP, P0])
    (by linarith only [aA, uP3, n2, pP, uP])
  rw [← hu] at e6
  set t := ma b (d * (d / x) * (d / x)) (q13 b (d / x)) A
  have t3 : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 3000 * (u' * P) := by linarith only [tP', uP]
  have k7 := mul_le_mul_of_nonneg_left apq u0
  have k8 := mul_le_mul_of_nonneg_left aA u0
  have e7 : |val t - (P * W * S + (E1 - W * R1) / 2)| ≤ 4 / 25 * (u' * P) := by
    have t1 := abs_sub_le (val t) (pw * q + val A) (P * W * S + (E1 - W * R1) / 2)
    have t2 := abs_add_le (pw * q - P * W * S) (val A - (E1 - W * R1) / 2)
    rw [show pw * q - P * W * S + (val A - (E1 - W * R1) / 2) =
      pw * q + val A - (P * W * S + (E1 - W * R1) / 2) by ring] at t2
    linarith only [t1, t2, e5, e6, eA, k7, k8, uuP, t3, uPa, uP]
  -- the sum
  have lp : 9 / 10 * P ≤ |p| := by
    have := abs_sub_abs_le_abs_sub P p
    rw [abs_sub_comm, abs_of_nonneg P0] at this; linarith only [this, ep, P0]
  have hPl : (1 : ℝ) / 2 ^ 610 ≤ P := by
    have := tP; rw [hP]
    refine le_trans ?_ (mul_le_mul dD0 a1 (by positivity) D0); norm_num
  have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
  have n4 : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 100 * (1 / 2 ^ 610) := by norm_num
  have apu : |p * (1 / 2)| = 1 / 2 * |p| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have fph : Fin64 (d * (d / x) * d64 wH) ∧ val (d * (d / x) * d64 wH) = p * (1 / 2) := by
    obtain ⟨f, v, -⟩ := op_mul fp fH (by rw [vH, apu]; linarith only [bp, hP3, n3, pP, P0])
    refine ⟨f, ?_⟩
    rw [v, vH, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num,
      roundAt_mul_two_zpow (-1) (by rw [e22]; linarith only [lp, hPl, n4, P0])
        (by rw [e22, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, apu]; linarith only [lp, hPl, n4, P0]),
      roundAt_of_onGrid (onGrid_val fp)]
  have at' : |val t| ≤ P := by
    have t1 := abs_sub_abs_le_abs_sub (val t) (pw * q + val A)
    have t2 := abs_add_le (pw * q) (val A)
    linarith only [t1, t2, e6, apq, aA, k7, k8, uuP, t3, uP2, uP, P0]
  obtain ⟨f6, v6, -⟩ := op_add fph.1 f5 (by
    rw [fph.2]; have := abs_add_le (p * (1 / 2)) (val t)
    rw [apu] at this; linarith only [this, bp, at', hP3, n3, pP, P0])
  have hkey : nearK true b x d = d * (d / x) * d64 wH + t := rfl
  rw [hkey]
  refine ⟨f6, _, v6, ?_⟩
  rw [fph.2]
  have id1 : p * (1 / 2) + val t - P * (1 / 2 + W * S) = val t - (P * W * S + (E1 - W * R1) / 2) := by
    rw [← hR]; simp only [E1]; ring
  have t1 := abs_sub_le (p * (1 / 2) + val t) (P * (1 / 2 + W * S)) (F true X y)
  rw [id1, abs_sub_comm (P * (1 / 2 + W * S))] at t1
  have s1' : |F true X y - P * (1 / 2 + W * S)| ≤ 1 / 1000 * (u' * P) := by
    refine s1.trans ?_; rw [hu]; linarith only [P0]
  have low := le_abs_self (F true X y)
  have fin : |p * (1 / 2) + val t - F true X y| ≤ 161 / 1000 * (u' * P) := by linarith only [t1, e7, s1', uP]
  refine fin.trans ?_
  rw [hu]; linarith only [low, s2, P0]

end Mathri.Special.RelEntr.F64
