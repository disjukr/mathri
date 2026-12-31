/-
`v²·H(v²)` of the binary64 `invgd` (`Mathri.Special.Invgd.F64.hF`), within `(0.0758 + 0.145·v²)·2^-53` for
`0 ≤ v ≤ 0.781`.
-/
module

public import Mathri.Special.Invgd.F64.Small
import Mathri.F64.Tight
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 Mathri.Atan Mathri.Real Mathri.Special.Logcosh.F64 FloatLib.Floats
open Mathri.Special.Invgd (invgd)
open FloatLib.Floats.Formats.BinaryInterchange Mathri.Real.Cheb

variable {fu : Bool}

/-! ## The arm from `0.79` on -/

/-- `H` with the doubles of the program, without its first coefficient. -/
def Ht : List ℚ := [Data.hd1, Data.hd2, Data.hd3, Data.hd4, Data.hd5, Data.hd6, Data.hd7, Data.hd8,
  Data.hd9]

private theorem Hc_lip : plip Hc (5 / 8) ≤ 1 / 100 := by decide +kernel

private theorem Hc_abs : pabs Hc (5 / 8) ≤ 890 / 10000 := by decide +kernel

private theorem Hd_Hc : pabs (psub (Data.hd0 :: Ht) Hc) (5 / 8) ≤ 45 / 1000 / 2 ^ 53 := by
  decide +kernel

private theorem Ht_abs : pabs Ht (5 / 8) ≤ 1 / 100 := by decide +kernel

private theorem estH_spec {w w2 w4 w8 : Binary64} {s : ℝ} (hz : Near w s (5 / 8) 0)
    (hz2 : Near w2 (s ^ 2) (25 / 64) (40 / 100 / 2 ^ 53))
    (hz4 : Near w4 (s ^ 4) (16 / 100) (48 / 100 / 2 ^ 53))
    (hz8 : Near w8 (s ^ 8) (24 / 1000) (42 / 100 / 2 ^ 53)) :
    Near (estH fu w w2 w4 w8) (pv Ht s) (1 / 50) (41 / 1000 / 2 ^ 53) := by
  have c : ∀ {w : ℕ} {q : ℚ} (_ : decodes w q = true) {M : ℝ}, |(q : ℝ)| ≤ M → Near (d64 w) q M 0 :=
    fun h _ hM => (near_word h).mono hM le_rfl
  have c1 := c Data.hw1_ok (M := 84 / 10000) (by norm_num [Data.hd1, abs_of_nonneg])
  have c2 := c Data.hw2_ok (M := 9 / 10000) (by norm_num [Data.hd2, abs_of_nonneg])
  have c3 := c Data.hw3_ok (M := 1 / 10000) (by norm_num [Data.hd3, abs_of_nonneg, abs_of_neg])
  have c4 := c Data.hw4_ok (M := 1 / 10000) (by norm_num [Data.hd4, abs_of_nonneg, abs_of_neg])
  have c5 := c Data.hw5_ok (M := 1 / 10000) (by norm_num [Data.hd5, abs_of_nonneg, abs_of_neg])
  have c6 := c Data.hw6_ok (M := 1 / 10000) (by norm_num [Data.hd6, abs_of_nonneg, abs_of_neg])
  have c7 := c Data.hw7_ok (M := 1 / 10000) (by norm_num [Data.hd7, abs_of_nonneg, abs_of_neg])
  have c8 := c Data.hw8_ok (M := 1 / 10000) (by norm_num [Data.hd8, abs_of_nonneg, abs_of_neg])
  have c9 := c Data.hw9_ok (M := 1 / 10000) (by norm_num [Data.hd9, abs_of_nonneg, abs_of_neg])
  have t0 := (near_ma (fu := fu) c1 hz c2 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 90 / 10000) (e' := 11 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t1 := (near_ma (fu := fu) c3 hz c4 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t2 := (near_ma (fu := fu) c5 hz c6 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t3 := (near_ma (fu := fu) c7 hz c8 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u0 := (near_ma (fu := fu) t0 hz2 t1 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 92 / 10000) (e' := 21 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u1 := (near_ma (fu := fu) t2 hz2 t3 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 3 / 10000) (e' := 2 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have v0 := (near_ma (fu := fu) u0 hz4 u1 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 93 / 10000) (e' := 31 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have r := (near_ma (fu := fu) v0 hz8 c9 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 1 / 50) (e' := 41 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have e : pv Ht s =
      ((((Data.hd1 : ℝ) + s * Data.hd2) + s ^ 2 * (Data.hd3 + s * Data.hd4)) +
          s ^ 4 * ((Data.hd5 + s * Data.hd6) + s ^ 2 * (Data.hd7 + s * Data.hd8))) +
        s ^ 8 * Data.hd9 := by
    simp only [Ht, pv_cons, pv_nil]; ring
  rw [e]; exact r

/-- `v²·H(v²)`. -/
theorem h_spec {V : Binary64} (fv : Fin64 V) (h0 : 0 ≤ val V) (h1 : val V ≤ 781 / 1000) :
    Fin64 (hF fu V) ∧ 0 ≤ val (hF fu V) ∧ val (hF fu V) ≤ 6 / 100 ∧
      |val (hF fu V) - val V ^ 2 * pv Hc (val V ^ 2)| ≤ (758 / 10000 + 145 / 1000 * val V ^ 2) / 2 ^ 53 ∧
      val V ^ 2 / 13 ≤ val V ^ 2 * pv Hc (val V ^ 2) ∧
      val V ^ 2 * pv Hc (val V ^ 2) ≤ 890 / 10000 * val V ^ 2 := by
  set v := val V with hv
  have w1 : v * v ≤ 61 / 100 := by
    have := mul_le_mul h1 h1 h0 (by norm_num); exact this.trans (by norm_num)
  have w0 : 0 ≤ v * v := mul_self_nonneg _
  obtain ⟨fw, vw⟩ := mul_ok fv fv (by
    rw [← hv, abs_of_nonneg w0]; exact w1.trans (by norm_num))
  rw [← hv] at vw
  set W := V * V with hW
  set s := val W with hs
  have z0 : 0 ≤ s := by rw [vw]; exact rn_nonneg w0
  have z1 : s ≤ 5 / 8 := by rw [vw]; exact rn_le grid58 (w1.trans (by norm_num))
  have nz : Near W s (5 / 8) 0 := ⟨fw, by rw [← hs, sub_self, abs_zero], by rw [abs_of_nonneg z0]; exact z1⟩
  have n2 : Near (W * W) (s ^ 2) (25 / 64) (40 / 100 / 2 ^ 53) := by
    rw [pow_two]
    exact (near_mul nz nz (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have n4 : Near (W * W * (W * W)) (s ^ 4) (16 / 100) (48 / 100 / 2 ^ 53) := by
    rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
    exact (near_mul n2 n2 (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have n8 : Near (W * W * (W * W) * (W * W * (W * W))) (s ^ 8) (27 / 1000) (42 / 100 / 2 ^ 53) := by
    rw [show s ^ 8 = s ^ 4 * s ^ 4 by ring]
    exact (near_mul n4 n4 (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have n8' : Near (W * W * (W * W) * (W * W * (W * W))) (s ^ 8) (24 / 1000) (42 / 100 / 2 ^ 53) := by
    refine ⟨n8.1, n8.2.1, ?_⟩
    rw [abs_of_nonneg (pow_nonneg z0 8)]
    exact (pow_le_pow_left₀ z0 z1 8).trans (by norm_num)
  have E := estH_spec (fu := fu) nz n2 n4 n8'
  set R := estH fu W (W * W) (W * W * (W * W)) (W * W * (W * W) * (W * W * (W * W))) with hR
  obtain ⟨fr, er, -⟩ := E
  have hsabs : |s| ≤ ((5 / 8 : ℚ) : ℝ) := by rw [abs_of_nonneg z0]; push_cast; exact z1
  have pt := (abs_pv_le hsabs Ht).trans ((Rat.cast_le (K := ℝ)).2 Ht_abs)
  push_cast at pt
  have rb : |val R| ≤ 1 / 80 := by
    have := abs_sub_abs_le_abs_sub (val R) (pv Ht s)
    have n : (41 : ℝ) / 1000 / 2 ^ 53 ≤ 1 / 1000 := by norm_num
    linarith only [this, er, pt, n]
  have zr : |s * val R| ≤ 1 / 128 := by
    rw [abs_mul, abs_of_nonneg z0]
    exact (mul_le_mul z1 rb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨ft, vt⟩ := mul_ok fw fr (by rw [← hs]; exact zr.trans (by norm_num))
  rw [← hs] at vt
  have et : |val (W * R) - s * val R| ≤ 1 / 2 ^ 61 := by
    rw [vt]
    exact (rn_half (-7) (by norm_num) (zr.trans_eq (by norm_num))).trans_eq (by norm_num)
  obtain ⟨f0, v0⟩ := word_val Data.hw0_ok
  have d0 : |(Data.hd0 : ℝ)| ≤ 834 / 10000 := by norm_num [Data.hd0, abs_of_nonneg]
  have tb : |val (W * R)| ≤ 1 / 128 := by
    rw [vt]
    have g : OnGrid (1 / 128) := by
      have := grid_pow 7 (by norm_num); norm_num at this ⊢; exact this
    rw [abs_le]; exact ⟨rn_ge (onGrid_neg g) (abs_le.1 zr).1, rn_le g (abs_le.1 zr).2⟩
  have sum : |val (d64 Data.hw0) + val (W * R)| ≤ 1 / 8 := by
    refine (abs_add_le _ _).trans ?_
    rw [v0]; exact (add_le_add d0 tb).trans (by norm_num)
  obtain ⟨fp, vp⟩ := add_ok f0 ft (sum.trans (by norm_num))
  set Q := d64 Data.hw0 + W * R with hQ
  have ep : |val Q - (Data.hd0 + val (W * R))| ≤ 1 / 2 ^ 57 := by
    rw [← v0, vp]
    exact (rn_half (-3) (by norm_num) (sum.trans_eq (by norm_num))).trans_eq (by norm_num)
  have dif := (abs_pv_le hsabs (psub (Data.hd0 :: Ht) Hc)).trans ((Rat.cast_le (K := ℝ)).2 Hd_Hc)
  rw [pv_psub, pv_cons] at dif
  push_cast at dif
  have zer : |s * (val R - pv Ht s)| ≤ 5 / 8 * (41 / 1000 / 2 ^ 53) := by
    rw [abs_mul, abs_of_nonneg z0]; exact mul_le_mul z1 er (abs_nonneg _) (by norm_num)
  have ws : |s - v ^ 2| ≤ 1 / 2 ^ 54 := by
    have := rn_half (z := v * v) 0 (by norm_num) (by
      rw [abs_of_nonneg w0, zpow_zero]; exact w1.trans (by norm_num))
    rw [← vw, ← pow_two] at this
    exact this.trans_eq (by norm_num)
  have v2 : |v ^ 2| ≤ ((5 / 8 : ℚ) : ℝ) := by
    rw [abs_of_nonneg (sq_nonneg v), pow_two]; push_cast; exact w1.trans (by norm_num)
  have lip : |pv Hc s - pv Hc (v ^ 2)| ≤ 1 / 100 * (1 / 2 ^ 54) := by
    have l := abs_pv_sub_le (R := 5 / 8) hsabs v2 Hc
    have ll := (Rat.cast_le (K := ℝ)).2 Hc_lip
    push_cast at ll
    exact l.trans (mul_le_mul ll ws (abs_nonneg _) (by norm_num))
  have err : |val Q - pv Hc (v ^ 2)| ≤ 145 / 1000 / 2 ^ 53 := by
    have e : val Q - pv Hc (v ^ 2) = (val Q - (Data.hd0 + val (W * R))) + (val (W * R) - s * val R) +
        s * (val R - pv Ht s) + (Data.hd0 + s * pv Ht s - pv Hc s) + (pv Hc s - pv Hc (v ^ 2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ep et)) zer)) dif)) lip) ?_)
    norm_num
  have hup : |pv Hc (v ^ 2)| ≤ 890 / 10000 := by
    have h := (abs_pv_le v2 Hc).trans ((Rat.cast_le (K := ℝ)).2 Hc_abs)
    push_cast at h; exact h
  have hlo : 1 / 13 ≤ pv Hc (v ^ 2) := by
    have h := abs_pv_sub_le (R := 5 / 8) (x := v ^ 2) (y := 0) v2 (by norm_num) Hc
    have l := (Rat.cast_le (K := ℝ)).2 Hc_lip
    push_cast at l
    rw [show pv Hc 0 = (Data.hq0 : ℝ) by simp [Hc], sub_zero, abs_of_nonneg (sq_nonneg v)] at h
    have vv : v ^ 2 ≤ 61 / 100 := by rw [pow_two]; exact w1
    have m := mul_le_mul l vv (sq_nonneg v) (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have q : 8333 / 100000 ≤ (Data.hq0 : ℝ) := by norm_num [Data.hq0]
    have := (abs_le.1 h).1
    linarith only [this, m, q]
  have qup : val Q ≤ 891 / 10000 := by
    have a1 := (abs_le.1 err).2
    have a2 := (abs_le.1 hup).2
    have n : (145 : ℝ) / 1000 / 2 ^ 53 ≤ 1 / 10000 := by norm_num
    linarith only [a1, a2, n]
  have qlo : 0 ≤ val Q := by
    have a1 := (abs_le.1 err).1
    have n : (145 : ℝ) / 1000 / 2 ^ 53 ≤ 1 / 13 := by norm_num
    linarith only [a1, hlo, n]
  have pr : s * val Q ≤ 1 / 16 := (mul_le_mul z1 qup qlo (by norm_num)).trans (by norm_num)
  have pr0 : 0 ≤ s * val Q := mul_nonneg z0 qlo
  obtain ⟨fh, vh⟩ := mul_ok fw fp (by
    rw [← hs, abs_of_nonneg pr0]; exact pr.trans (by norm_num))
  rw [← hs] at vh
  have eh : |val (W * Q) - s * val Q| ≤ 1 / 2 ^ 58 := by
    rw [vh]
    exact (rn_half (-4) (by norm_num) (by rw [abs_of_nonneg pr0]; exact pr.trans (by norm_num))).trans_eq
      (by norm_num)
  have e : hF fu V = W * Q := rfl
  have vv : v ^ 2 ≤ 61 / 100 := by rw [pow_two]; exact w1
  have main : |val (W * Q) - v ^ 2 * pv Hc (v ^ 2)| ≤ (758 / 10000 + 145 / 1000 * v ^ 2) / 2 ^ 53 := by
    have id : val (W * Q) - v ^ 2 * pv Hc (v ^ 2) = (val (W * Q) - s * val Q) + (s - v ^ 2) * val Q +
        v ^ 2 * (val Q - pv Hc (v ^ 2)) := by ring
    rw [id]
    have b2 : |(s - v ^ 2) * val Q| ≤ 1 / 2 ^ 54 * (891 / 10000) := by
      rw [abs_mul, abs_of_nonneg qlo]; exact mul_le_mul ws qup qlo (by positivity)
    have b3 : |v ^ 2 * (val Q - pv Hc (v ^ 2))| ≤ v ^ 2 * (145 / 1000 / 2 ^ 53) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg v)]; exact mul_le_mul_of_nonneg_left err (sq_nonneg v)
    refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add eh b2)) b3) ?_)
    have n : (1 : ℝ) / 2 ^ 58 + 1 / 2 ^ 54 * (891 / 10000) ≤ 758 / 10000 / 2 ^ 53 := by norm_num
    have r : (758 / 10000 + 145 / 1000 * v ^ 2) / 2 ^ 53 =
        758 / 10000 / 2 ^ 53 + v ^ 2 * (145 / 1000 / 2 ^ 53) := by ring
    rw [r]; exact add_le_add n le_rfl
  have low : v ^ 2 / 13 ≤ v ^ 2 * pv Hc (v ^ 2) :=
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hlo (sq_nonneg v))
  have up : v ^ 2 * pv Hc (v ^ 2) ≤ 890 / 10000 * v ^ 2 :=
    (mul_le_mul_of_nonneg_left (le_of_abs_le hup) (sq_nonneg v)).trans_eq (mul_comm _ _)
  rw [e]
  refine ⟨fh, by rw [vh]; exact rn_nonneg pr0, ?_, main, low, up⟩
  have a1 := (abs_le.1 main).2
  have n : (758 / 10000 + 145 / 1000 * v ^ 2) / 2 ^ 53 ≤ 1 / 1000 := by
    refine le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left vv (by norm_num))) (by positivity)) (by norm_num)
  linarith only [a1, up, vv, n]

end Mathri.Special.Invgd.F64
