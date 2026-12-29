/-
`rel_entr` near `x = y` (`near_rel`): the last operation rounds a real within `3·2^-56` relatively of the
function (`Good`). With `P = d·w`, `w = d/x`, every error is a small multiple of `2^-53·P`, and the function
is at least `9/10·|d|`. `NearKl` does the same for `kl_div`, on `head`, `prods` and `series`.
-/
module

public import Mathri.Special.RelEntr.F64.Fn
import Mathri.Special.RelEntr.F64.Arith
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounding of a real within `3·2^-56` relatively of `σ`. -/
def Good (K : Binary64) (σ : ℝ) : Prop :=
  Fin64 K ∧ ∃ z, val K = Model.roundAt fmt z ∧ |z - σ| ≤ 3 / 2 ^ 56 * |σ|

/-- The size of the series. -/
theorem ser1_le {W : ℝ} (h : |W| ≤ 1 / 32) : |ser1 W| ≤ 2 / 5 := by
  rw [ser1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have t : ∀ i ∈ Finset.range 13, |W ^ i / ((i : ℝ) + 3)| ≤ (1 / 32) ^ i / (i + 3) := fun i _ => by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < i + 3)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h i) (by positivity)
  refine (Finset.sum_le_sum t).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

/-- The constant `1/2`. -/
theorem half_spec : Fin64 (d64 wH) ∧ val (d64 wH) = 1 / 2 := by
  have := of_decodes (w := wH) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- The quotient `w` and `p = RN(d·w)`, for the rounding errors that follow. -/
theorem head {x d : Binary64} {X D : ℝ} (fx : Fin64 x) (fd : Fin64 d) (vx : val x = X)
    (vd : val d = D) (hX1 : 1 / 2 ^ 428 ≤ X) (hX2 : X ≤ 2 ^ 480) (hd : 32 * |D| ≤ X) (h0 : X / 2 ^ 55 ≤ |D|) :
    let a := |D / X|
    let P := D * (D / X)
    let c : ℝ := 101 / 100 / 2 ^ 53
    1 / 2 ^ 55 ≤ a ∧ a ≤ 1 / 32 ∧ P = |D| * a ∧ 1 / 2 ^ 1000 ≤ 1 / 2 ^ 390 * P ∧ P ≤ 2 ^ 480 ∧
    Fin64 (d / x) ∧ |val (d / x) - D / X| ≤ c * a ∧
    Fin64 (d * (d / x)) ∧ |val (d * (d / x)) - D * val (d / x)| ≤ c * P ∧
    |val (d * (d / x)) - P| ≤ 21 / 10 / 2 ^ 53 * P := by
  intro a P c
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have ha1 : 1 / 2 ^ 55 ≤ a := by
    simp only [a]; rw [abs_div, abs_of_pos hX, le_div_iff₀ hX]; linarith only [h0]
  have ha2 : a ≤ 1 / 32 := by
    simp only [a]; rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; linarith only [hd]
  have a0 : 0 ≤ a := abs_nonneg _
  have D0 := abs_nonneg D
  have hP : P = |D| * a := by
    simp only [P, a]
    rw [← abs_mul, abs_of_nonneg]
    rw [show D * (D / X) = D * D / X by ring]; exact div_nonneg (mul_self_nonneg _) hX.le
  have hD1 : 1 / 2 ^ 535 ≤ |D| := by
    refine le_trans ?_ h0
    rw [div_eq_mul_one_div X]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)); norm_num
  have hP1 : 1 / 2 ^ 590 ≤ P := by
    rw [hP]; refine le_trans ?_ (mul_le_mul hD1 ha1 (by positivity) D0); norm_num
  have hP2 : P ≤ |D| * (1 / 32) := by rw [hP]; exact mul_le_mul_of_nonneg_left ha2 D0
  have tP : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 390 * P := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP1 (by positivity)); norm_num
  have ta : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 390 * a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha1 (by positivity)); norm_num
  have fw : Fin64 (d / x) := div_fin fd fx (by rw [vx]; exact hX.ne') (by
    rw [vd, vx]; exact ha2.trans (le_trans (by norm_num) big900))
  have ew := rerr (D / X)
  have vw : val (d / x) = Model.roundAt fmt (D / X) := by rw [div_val fx fw, vd, vx]
  rw [← vw] at ew
  have ew' : |val (d / x) - D / X| ≤ c * a := by
    refine ew.trans ?_
    show _ ≤ 101 / 100 / 2 ^ 53 * a
    linarith only [ta, a0]
  have ed : |D * val (d / x) - P| ≤ c * P := by
    rw [show D * val (d / x) - P = D * (val (d / x) - D / X) by simp only [P]; ring, abs_mul, hP]
    have := mul_le_mul_of_nonneg_left ew' D0; linarith only [this]
  have P0 : 0 ≤ P := le_trans (by positivity) hP1
  have ed2 : |D * val (d / x) - P| ≤ 101 / 100 / 2 ^ 53 * P := ed
  have aDw : |D * val (d / x)| ≤ P * (1 + 1 / 2 ^ 50) := by
    have := abs_sub_abs_le_abs_sub (D * val (d / x)) P
    rw [abs_of_nonneg P0] at this; linarith only [this, ed2, P0]
  have hP3 : P ≤ 2 ^ 480 := by linarith only [hP2, hd, hX2, D0]
  obtain ⟨fp, -, ep⟩ := op_mul fd fw (by
    rw [vd]; refine aDw.trans (le_trans (mul_le_mul_of_nonneg_right hP3 (by positivity)) ?_); norm_num)
  rw [vd] at ep
  have ep1 : |val (d * (d / x)) - D * val (d / x)| ≤ c * P := by
    refine ep.trans ?_
    show _ ≤ 101 / 100 / 2 ^ 53 * P
    linarith only [aDw, tP, P0]
  refine ⟨ha1, ha2, hP, tP, hP3, fw, ew', fp, ep1, ?_⟩
  have := abs_sub_le (val (d * (d / x))) (D * val (d / x)) P
  have ep2 : |val (d * (d / x)) - D * val (d / x)| ≤ 101 / 100 / 2 ^ 53 * P := ep1
  linarith only [this, ep2, ed2, P0]

/-- `w·q` and its product with `p`, near the series. -/
theorem prods {a P S W w p q u' : ℝ} (hu : u' = 1 / 2 ^ 53) (ha : |W| = a) (P0 : 0 ≤ P)
    (hS : |S| ≤ 2 / 5) (ew : |w - W| ≤ 101 / 100 * u' * a) (ep : |p - P| ≤ 21 / 10 * u' * P)
    (eq : |q - S| ≤ 23 / 16 * u') :
    |w| ≤ 11 / 10 * a ∧ |p| ≤ 11 / 10 * P ∧ |q| ≤ 41 / 100 ∧ |w * q - W * S| ≤ 2 * u' * a ∧
      |p * w - P * W| ≤ 7 / 2 * u' * (P * a) := by
  have a0 : 0 ≤ a := ha ▸ abs_nonneg W
  have u0 : 0 ≤ u' := by rw [hu]; positivity
  have ua := mul_nonneg u0 a0
  have uP := mul_nonneg u0 P0
  have us : u' ≤ 1 / 1000 := by rw [hu]; norm_num
  have ua1 : u' * a ≤ 1 / 1000 * a := mul_le_mul_of_nonneg_right us a0
  have uP1 : u' * P ≤ 1 / 1000 * P := mul_le_mul_of_nonneg_right us P0
  have bw : |w| ≤ 11 / 10 * a := by
    have := abs_sub_abs_le_abs_sub w W; rw [ha] at this; linarith only [this, ew, ua1, a0]
  have bp : |p| ≤ 11 / 10 * P := by
    have := abs_sub_abs_le_abs_sub p P; rw [abs_of_nonneg P0] at this; linarith only [this, ep, uP1, P0]
  have bq : |q| ≤ 41 / 100 := by
    have := abs_sub_abs_le_abs_sub q S; linarith only [this, eq, hS, us]
  refine ⟨bw, bp, bq, ?_, ?_⟩
  · rw [show w * q - W * S = (w - W) * q + W * (q - S) by ring]
    have h1 := pm ew bq
    have h2 := pm ha.le eq
    have := abs_add_le ((w - W) * q) (W * (q - S))
    linarith only [this, h1, h2, ua]
  · rw [show p * w - P * W = (p - P) * w + P * (w - W) by ring]
    have h1 := pm ep bw
    have h2 := pm (abs_of_nonneg P0).le ew
    have := abs_add_le ((p - P) * w) (P * (w - W))
    have uPa : 0 ≤ u' * (P * a) := mul_nonneg u0 (mul_nonneg P0 a0)
    linarith only [this, h1, h2, uPa]

/-- The function by `P`, `W` and the series. -/
theorem series {X y : ℝ} (hX : 0 < X) (h : |(X - y) / X| ≤ 1 / 32) :
    |F true X y - (X - y) * ((X - y) / X) * (1 / 2 + (X - y) / X * ser1 ((X - y) / X))| ≤
        1 / 2 ^ 69 * ((X - y) * ((X - y) / X)) ∧
      9 / 20 * ((X - y) * ((X - y) / X)) ≤ F true X y ∧ F true X y ≤ 11 / 20 * ((X - y) * ((X - y) / X)) ∧
      F false X y = F true X y + (X - y) := by
  have h' := h.trans (by norm_num : (1 : ℝ) / 32 ≤ 1 / 15)
  have hF : F true X y = X * Real.log (X / y) - (X - y) := by simp [F]
  have s := ser_kl hX h' 14
  obtain ⟨n1, n2⟩ := near_kl hX h'
  rw [ser_14] at s
  rw [hF]
  have hP : 0 ≤ (X - y) * ((X - y) / X) := by
    rw [show (X - y) * ((X - y) / X) = (X - y) * (X - y) / X by ring]
    exact div_nonneg (mul_self_nonneg _) hX.le
  refine ⟨s.trans ?_, n1, n2, by simp [F]⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hP
  have := pow_le_pow_left₀ (abs_nonneg _) h 14
  refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans ?_
  norm_num

/-- **`rel_entr` near `x = y`.** -/
theorem near_rel (b : Bool) {x d : Binary64} {y : ℝ} (fx : Fin64 x) (fd : Fin64 d)
    (vd : val d = val x - y) (hX1 : 1 / 2 ^ 428 ≤ val x) (hX2 : val x ≤ 2 ^ 480)
    (hd : 32 * |val x - y| ≤ val x) (h0 : val x / 2 ^ 55 ≤ |val x - y|) :
    Good (nearK false b x d) (F false (val x) y) := by
  obtain ⟨a1, a2, hP, tP, hP3, fw, ew, fp, -, ep⟩ := head fx fd rfl vd hX1 hX2 hd h0
  obtain ⟨s1, s2, s3, s4⟩ := series (lt_of_lt_of_le (by positivity) hX1) a2
  have hS := ser1_le a2
  obtain ⟨fq, eq⟩ := q13_spec b (w := d / x) (W := (val x - y) / val x) fw (a2.trans (by norm_num)) (by
    refine ew.trans (le_trans (mul_le_mul_of_nonneg_left a2 (by positivity)) ?_); norm_num)
  set X := val x
  generalize X - y = D at *
  set W := D / X
  set P := D * W
  set S := ser1 W
  obtain ⟨u', hu⟩ : ∃ u' : ℝ, u' = 1 / 2 ^ 53 := ⟨_, rfl⟩
  have us : u' ≤ 1 / 2 ^ 53 := hu.le
  have a0 : 0 ≤ |W| := abs_nonneg _
  have D0 := abs_nonneg D
  have P0 : 0 ≤ P := hP ▸ mul_nonneg D0 a0
  have hPD : P ≤ 1 / 32 * |D| := by rw [hP, mul_comm]; exact mul_le_mul_of_nonneg_right a2 D0
  obtain ⟨bw, bp, bq, e1, -⟩ := prods (P := P) (W := W) (S := S) (w := val (d / x))
    (p := val (d * (d / x))) (q := val (q13 b (d / x))) hu rfl P0 hS
    (by rw [hu]; linarith only [ew]) (by rw [hu]; linarith only [ep]) (by rw [hu]; linarith only [eq])
  obtain ⟨fH, vH⟩ := half_spec
  have aws := pm bw bq
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (3 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  obtain ⟨fh, eh⟩ := ma_err b fw fq fH (by
    refine aws.trans (le_trans ?_ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))); linarith only [a2])
    (by rw [vH]; exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  rw [vH, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hu] at eh
  set h := ma b (d / x) (q13 b (d / x)) (d64 wH)
  have u0 : 0 ≤ u' := by rw [hu]; positivity
  have eh2 : |val h - (1 / 2 + W * S)| ≤ 3 / 4 * u' := by
    have t2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 * u' := by rw [hu]; norm_num
    have t := abs_sub_le (val h) (val (d / x) * val (q13 b (d / x)) + 1 / 2) (1 / 2 + W * S)
    rw [show val (d / x) * val (q13 b (d / x)) + 1 / 2 - (1 / 2 + W * S) =
      val (d / x) * val (q13 b (d / x)) - W * S by ring] at t
    have k1 := mul_le_mul_of_nonneg_left a2 u0
    have k2 := mul_le_mul_of_nonneg_left (aws.trans (by linarith only [a2] : _ ≤ (1 : ℝ) / 64)) u0
    linarith only [t, eh, e1, k1, k2, t1, t2, u0]
  have bWS : |W * S| ≤ 1 / 64 := (pm a2 hS).trans (by norm_num)
  have bh : |val h| ≤ 13 / 25 := by
    have t := abs_sub_abs_le_abs_sub (val h) (1 / 2 + W * S)
    have t2 := abs_add_le (1 / 2) (W * S)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
    have : u' ≤ 1 / 1000 := us.trans (by norm_num)
    linarith only [t, t2, eh2, bWS, this]
  have bph := pm bp bh
  have big : (2 : ℝ) ^ 480 * 2 ≤ 2 ^ 998 := by norm_num
  have bD : |D| ≤ 2 ^ 480 := by linarith only [hd, hX2, D0]
  obtain ⟨fr, z, vz, ez⟩ := ma_rn b fp fh fd (bph.trans (by linarith only [hP3, big, P0]))
    (by rw [vd]; linarith only [bD, big, D0])
  rw [vd, ← hu] at ez
  refine ⟨fr, z, vz, ?_⟩
  -- the error in units of `u'·P`
  have uP : 0 ≤ u' * P := mul_nonneg u0 P0
  have e2 : |val (d * (d / x)) * val h - P * (1 / 2 + W * S)| ≤ 2 * (u' * P) := by
    rw [show val (d * (d / x)) * val h - P * (1 / 2 + W * S) =
      (val (d * (d / x)) - P) * val h + P * (val h - (1 / 2 + W * S)) by ring]
    have k1 := pm (show |val (d * (d / x)) - P| ≤ 21 / 10 * (u' * P) by rw [hu]; linarith only [ep]) bh
    have k2 := pm (abs_of_nonneg P0).le eh2
    have := abs_add_le ((val (d * (d / x)) - P) * val h) (P * (val h - (1 / 2 + W * S)))
    linarith only [this, k1, k2, uP]
  have k3 := mul_le_mul_of_nonneg_left bph u0
  have t := abs_sub_le z (val (d * (d / x)) * val h + D) (F false X y)
  have t3 := abs_sub_le (val (d * (d / x)) * val h) (P * (1 / 2 + W * S)) (F true X y)
  rw [abs_sub_comm (P * (1 / 2 + W * S))] at t3
  rw [s4, show val (d * (d / x)) * val h + D - (F true X y + D) = val (d * (d / x)) * val h - F true X y by ring] at t
  have low : 9 / 10 * |D| ≤ |F false X y| := by
    have := abs_sub (F false X y) (F true X y)
    rw [s4, add_sub_cancel_left] at this
    rw [s4]
    have g : |F true X y| ≤ 11 / 20 * P := by
      rw [abs_le]; constructor
      · linarith only [s2, P0]
      · exact s3
    linarith only [this, g, hPD, D0]
  rw [← s4] at t
  have s1' : |F true X y - P * (1 / 2 + W * S)| ≤ 1 / 1000 * (u' * P) := by
    refine s1.trans ?_; rw [hu]; linarith only [P0]
  have tP' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 1000 * (u' * P) := by
    refine tP.trans ?_
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 390 ≤ 1 / 1000 * (1 / 2 ^ 53)) P0; rw [hu]; linarith only [this]
  have uD : u' * P ≤ 1 / 32 * (u' * |D|) := by
    have := mul_le_mul_of_nonneg_left hPD u0; linarith only [this]
  have uD0 := mul_nonneg u0 D0
  have fin : |z - F false X y| ≤ 1 / 5 * (u' * |D|) := by linarith only [t, t3, e2, s1', ez, k3, tP', uD, uP, uD0]
  refine fin.trans ?_
  rw [hu]; linarith only [low, D0]

end Mathri.Special.RelEntr.F64
