/-
The error of the kernel of `rcbrtf` and `rcbrt` (`Mathri.Special.Rcbrt.rV`) on a normal binary64 `x`, in
round-to-nearest, with FMA or without: relative `2^-26` with the quadratic (`rV_d2`), and within one
ulp of `1/∛x` with the sextic (`rV_d6`).
-/
module

public import Mathri.Special.Rcbrt.Red
import Mathri.Cbrt.F64.Tab
import Mathri.F64.EFT
import Mathri.F64.Tight

@[expose] public section

namespace Mathri.Special.Rcbrt

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Cbrt (cbQ cbQ_spec)
open Mathri.Cbrt.F64 (dNormal)

set_option exponentiation.threshold 2000

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

/-- The roundings of the quadratic. -/
private theorem p2_err (b : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (p2 b t) ∧ |val (p2 b t) - Data.poly2 (val t)| ≤ 1 / 2 ^ 52 := by
  obtain ⟨f1, q1, b1⟩ := coef Data.q2_1_ok (1 / 2) (by unfold Data.q2_1; norm_num [abs_le])
  obtain ⟨f2, q2, b2⟩ := coef Data.q2_2_ok (1 / 4) (by unfold Data.q2_2; norm_num [abs_le])
  push_cast at b1 b2
  unfold p2
  obtain ⟨fc, hc⟩ := maE b f2 ft f1 q2 (self _) q1 b2 ht b1 (by norm_num)
  replace hc := hc.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have kc : |val (ma b (d64 Data.w2_2) t (d64 Data.w2_1))| ≤ 1 :=
    (abs_le_of_sub hc).trans ((add_le_add_left ((abs_add_le _ _).trans (add_le_add (pm b2 ht) b1))
      _).trans (by norm_num))
  generalize ma b (d64 Data.w2_2) t (d64 Data.w2_1) = c at *
  obtain ⟨fP, eP, -⟩ := rn_mul ft fc ht kc (by norm_num)
  refine ⟨fP, ?_⟩
  rw [show val (t * c) - Data.poly2 (val t) = (val (t * c) - val t * val c) +
    val t * (val c - ((Data.q2_2 : ℝ) * val t + Data.q2_1)) by unfold Data.poly2; ring]
  refine (abs_add_le _ _).trans ?_
  have k1 := mul_le_mul_of_nonneg_left (pm ht kc) (by norm_num [u] : (0 : ℝ) ≤ u)
  exact (add_le_add (eP.trans (add_le_add_left k1 _)) (pm ht hc)).trans (by norm_num [u, η])

/-- The roundings of the sextic. -/
private theorem p6_err (b : Bool) {t lam : Binary64} (ft : Fin64 t) (fl : Fin64 lam)
    (ht : |val t| ≤ 1 / 200) (hl : |val lam| ≤ 1 / 2 ^ 53) :
    Fin64 (p6 b t lam) ∧ |val (p6 b t lam) - (val lam + Data.poly6 (val t))| ≤ 1 / 80 / 2 ^ 53 := by
  obtain ⟨f1, e1, b1⟩ := coef Data.q6_1_ok (334 / 1000) (by unfold Data.q6_1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef Data.q6_2_ok (1 / 4) (by unfold Data.q6_2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef Data.q6_3_ok (1 / 4) (by unfold Data.q6_3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef Data.q6_4_ok (1 / 4) (by unfold Data.q6_4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef Data.q6_5_ok (1 / 4) (by unfold Data.q6_5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef Data.q6_6_ok (1 / 4) (by unfold Data.q6_6; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5 b6
  obtain ⟨g2, h2, k2⟩ := Cbrt.F64.sq_err ft ht
  unfold p6
  -- `t⁴`
  obtain ⟨gq, hq, -⟩ := rn_mul g2 g2 (abs_le_of_sub h2 |>.trans (add_le_add_left k2 _))
    (abs_le_of_sub h2 |>.trans (add_le_add_left k2 _)) (by norm_num)
  have hq' : |val (t * t * (t * t)) - val t * val t * (val t * val t)| ≤ 1 / 2 ^ 80 := by
    rw [show val (t * t * (t * t)) - val t * val t * (val t * val t) =
      (val (t * t * (t * t)) - val (t * t) * val (t * t)) +
        (val (t * t) - val t * val t) * (val (t * t) - val t * val t) +
        2 * (val t * val t * (val (t * t) - val t * val t)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul 2]
    have k1 := mul_le_mul_of_nonneg_left (pm (abs_le_of_sub h2 |>.trans (add_le_add_left k2 _))
      (abs_le_of_sub h2 |>.trans (add_le_add_left k2 _))) (by norm_num [u] : (0 : ℝ) ≤ u)
    exact (add_le_add (add_le_add (hq.trans (add_le_add_left k1 _)) (pm h2 h2))
      (mul_le_mul_of_nonneg_left (pm k2 h2) (abs_nonneg _))).trans (by norm_num [u, η])
  have kq : |val t * val t * (val t * val t)| ≤ 1 / 40000 * (1 / 40000) := pm k2 k2
  -- the coefficients in pairs
  obtain ⟨g3, h3⟩ := maE b f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k3 : |(Data.q6_3 : ℝ) * val t + Data.q6_2| ≤ 252 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maE b f5 ft f4 e5 (self _) e4 b5 ht b4 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k4 : |(Data.q6_5 : ℝ) * val t + Data.q6_4| ≤ 252 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b5 ht) b4).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maE b f6 g2 g4 e6 h2 h4 b6 k2 k4 (by norm_num)
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have k5 := (abs_add_le _ _).trans ((add_le_add (pm b6 k2) k4).trans
    (show _ ≤ (253 / 1000 : ℝ) by norm_num))
  obtain ⟨g6, h6⟩ := maE b f1 ft fl e1 (self _) (self _) b1 ht hl (by norm_num)
  replace h6 := h6.trans (show _ ≤ (1 : ℝ) / 190 / 2 ^ 53 by norm_num)
  have k6 : |(Data.q6_1 : ℝ) * val t + val lam| ≤ 168 / 100000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b1 ht) hl).trans (by norm_num))
  obtain ⟨g7, h7⟩ := maE b g2 g3 g6 h2 h3 h6 k2 k3 k6 (by norm_num)
  replace h7 := h7.trans (show _ ≤ (1 : ℝ) / 120 / 2 ^ 53 by norm_num)
  have k7 := (abs_add_le _ _).trans ((add_le_add (pm k2 k3) k6).trans
    (show _ ≤ (169 / 100000 : ℝ) by norm_num))
  obtain ⟨g8, h8⟩ := maE b gq g5 g7 hq' h5 h7 kq k5 k7 (by norm_num)
  refine ⟨g8, ?_⟩
  rw [show val lam + Data.poly6 (val t) = val t * val t * (val t * val t) *
      ((Data.q6_6 : ℝ) * (val t * val t) + ((Data.q6_5 : ℝ) * val t + Data.q6_4)) +
      (val t * val t * ((Data.q6_3 : ℝ) * val t + Data.q6_2) + ((Data.q6_1 : ℝ) * val t + val lam)) by
    unfold Data.poly6; ring]
  exact h8.trans (by norm_num)

/-- `|t|` of the reduction. -/
private theorem t_le {t : ℝ} {X : ℝ} (hX : |X - 1| ≤ 299 / 65536) (et : |t - (X - 1)| ≤ 101 / 100 / 2 ^ 53) :
    |t| ≤ 29901 / 6553600 :=
  (abs_le_of_sub et).trans ((add_le_add_left hX _).trans (by norm_num))

/-- `|h|` against `|1/∛x|`. -/
private theorem h_le {v h W : ℝ} (hv : v = h * (1 + W)) (hW : |W| ≤ 16 / 10000) : 998 / 1000 * |h| ≤ |v| := by
  have hW' := abs_le.1 hW
  rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
  have := mul_le_mul_of_nonneg_left hW'.1 (abs_nonneg h)
  linarith only [this, abs_nonneg h]

/-- **The kernel of binary32** on a normal `x`. -/
theorem rV_d2 (b : Bool) {x : Binary64} (hn : dNormal (bits64 x)) :
    Fin64 (rV b (bits64 x) .d2) ∧
      |val (rV b (bits64 x) .d2) - rcbrtR (val x)| ≤ 1 / 2 ^ 25 * |rcbrtR (val x)| := by
  obtain ⟨-, -, W, V, R⟩ := red hn
  obtain ⟨ft, et⟩ := Cbrt.F64.t_err b R.fs R.fr R.t
  change Fin64 (rT b (bits64 x)) at ft
  change |val (rT b (bits64 x)) - _| ≤ _ at et
  have ht := t_le R.t et
  obtain ⟨fP, eP⟩ := p2_err b ft (ht.trans (by norm_num))
  have hP : |Data.poly2 (val (rT b (bits64 x)))| ≤ 1 / 100 := by
    unfold Data.poly2 Data.q2_1 Data.q2_2
    have := abs_le.1 ht
    have s := pm ht ht
    have s' := abs_le.1 s
    rw [pow_one, sq, abs_le]
    push_cast
    norm_num at this s' ⊢
    constructor <;> linarith only [this.1, this.2, s'.1, s'.2]
  have e2 := near (R.vs.trans (by norm_num)) R.t hP (Data.cube2 ht) et R.vc (by norm_num)
  have eW : |val (p2 b (rT b (bits64 x))) - W| ≤ 9 / 10 / 2 ^ 26 := by
    rw [show val (p2 b (rT b (bits64 x))) - W = (val (p2 b (rT b (bits64 x))) -
        Data.poly2 (val (rT b (bits64 x)))) + (Data.poly2 (val (rT b (bits64 x))) - V) +
      -(val (rL (bits64 x)) * (1 + V)) by linear_combination -R.wv]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have hV := abs_le.1 R.vs
    exact (add_le_add (add_le_add eP e2) (pm R.l (show |1 + V| ≤ 2 by
      rw [abs_le]; constructor <;> linarith only [hV.1, hV.2]))).trans (by norm_num)
  have hg0 := abs_nonneg (val (rH (bits64 x)))
  unfold rV
  obtain ⟨z, f, vy, hz⟩ := Cbrt.F64.out_err (E := 9 / 10 / 2 ^ 26) b R.fh fP R.fh R.h1 R.h2 (by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left eW hg0) (by norm_num) R.w
  refine ⟨f, ?_⟩
  rw [← R.v] at hz
  have hh := h_le R.v R.w
  have e := roundAt_err z
  rw [← vy, show u = 1 / 2 ^ 53 by norm_num [u]] at e
  have hη : η ≤ 1 / 2 ^ 100 * |val (rH (bits64 x))| := by
    have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
    have h1 := R.h1
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at *
    generalize η = n at *
    linarith only [this, h1]
  have h3 := abs_le_of_sub hz
  refine (abs_sub_le _ z _).trans ?_
  generalize η = n at *
  linarith only [e, hz, h3, hh, hη, hg0]

/-- **The kernel of binary64** on a normal `x`. -/
theorem rV_d6 (b : Bool) {x : Binary64} (hn : dNormal (bits64 x)) :
    Fin64 (rV b (bits64 x) .d6) ∧
      |val (rV b (bits64 x) .d6) - rcbrtR (val x)| ≤ ulp (rcbrtR (val x)) := by
  obtain ⟨-, -, W, V, R⟩ := red hn
  obtain ⟨ft, et⟩ := Cbrt.F64.t_err b R.fs R.fr R.t
  change Fin64 (rT b (bits64 x)) at ft
  change |val (rT b (bits64 x)) - _| ≤ _ at et
  have ht := t_le R.t et
  have ht' : |val (rT b (bits64 x))| ≤ 1 / 200 := ht.trans (by norm_num)
  obtain ⟨fP, eP⟩ := p6_err b ft R.fl ht' R.l
  have hP : |Data.poly6 (val (rT b (bits64 x)))| ≤ 1 / 100 := by
    unfold Data.poly6 Data.q6_1 Data.q6_2 Data.q6_3 Data.q6_4 Data.q6_5 Data.q6_6
    have a : ∀ n : ℕ, |val (rT b (bits64 x)) ^ (n + 1)| ≤ (1 / 200) ^ (n + 1) := fun n => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht' _
    have a1 := abs_le.1 (a 0)
    have a2 := abs_le.1 (a 1)
    have a3 := abs_le.1 (a 2)
    have a4 := abs_le.1 (a 3)
    have a5 := abs_le.1 (a 4)
    have a6 := abs_le.1 (a 5)
    rw [abs_le]
    push_cast
    norm_num at a1 a2 a3 a4 a5 a6 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  have e2 := near (R.vs.trans (by norm_num)) R.t hP (Data.cube6 ht) et R.vc (by norm_num)
  have eW : |val (p6 b (rT b (bits64 x)) (rL (bits64 x))) - W| ≤ 45 / 100 / 2 ^ 53 := by
    rw [show val (p6 b (rT b (bits64 x)) (rL (bits64 x))) - W =
      (val (p6 b (rT b (bits64 x)) (rL (bits64 x))) -
        (val (rL (bits64 x)) + Data.poly6 (val (rT b (bits64 x))))) +
      (Data.poly6 (val (rT b (bits64 x))) - V) + -(val (rL (bits64 x)) * V) by
        linear_combination -R.wv]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add (add_le_add eP e2) (pm R.l R.vs)).trans (by norm_num)
  have hg0 := abs_nonneg (val (rH (bits64 x)))
  unfold rV
  obtain ⟨z, f, vy, hz⟩ := Cbrt.F64.out_err (E := 45 / 100 / 2 ^ 53) b R.fh fP R.fh R.h1 R.h2 (by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left eW hg0) (by norm_num) R.w
  refine ⟨f, ?_⟩
  rw [vy]
  refine rn_one ?_
  rw [← R.v] at hz
  have hu := ulp_ge (rcbrtR (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hh := h_le R.v R.w
  linarith only [hz, hu, hh, hg0]

end Mathri.Special.Rcbrt
