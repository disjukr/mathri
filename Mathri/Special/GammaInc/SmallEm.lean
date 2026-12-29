/-
`e^(-W) - 1 + W` for `W` up to `2^-8`, where `1 - e^(-W)` would cancel: a polynomial (`em2`).
-/
module

public import Mathri.Special.GammaInc.Tem
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `1 - e^(-W)` below `2^-8` -/

private theorem hstep {c z E : Binary64} {C Z : ℝ} (fc : Fin64 c) (fz : Fin64 z) (fE : Fin64 E) (hc : |val c - C| ≤ 1 / 2 ^ 54) (hz : |val z - Z| ≤ 1 / 2 ^ 51) (_C1 : |C| ≤ 1 / 2)
    (Z1 : |Z| ≤ 1 / 2) (E1 : |val E| ≤ 101 / 100 / 2 ^ 8) (h1 : |C - val E * Z| ≤ 1 / 2) : Fin64 (c - E * z) ∧ |val (c - E * z) - (C - val E * Z)| ≤ 1 / 2 ^ 51 := by
  have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := by norm_num
  have z1 : |val z| ≤ 51 / 100 := by have := abs_le_of_sub hz; linarith only [this, Z1, n]
  have m : |val E * val z| ≤ 1 / 2 ^ 8 := by rw [abs_mul]; exact (mul_le_mul E1 z1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g1, -, e1⟩ := op_mul fE fz (m.trans (by norm_num))
  have d : |val E * val z - val E * Z| ≤ 101 / 100 / 2 ^ 8 * (1 / 2 ^ 51) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul E1 hz (abs_nonneg _) (by positivity)
  have k : |val c - val (E * z) - (C - val E * Z)| ≤ 1 / 2 ^ 53 := by
    have k1 := abs_sub (val c - C) (val (E * z) - val E * Z)
    have k2 := abs_add_le (val (E * z) - val E * val z) (val E * val z - val E * Z)
    rw [show val c - C - (val (E * z) - val E * Z) = val c - val (E * z) - (C - val E * Z) by ring] at k1
    rw [sub_add_sub_cancel] at k2
    have n2 : (1 : ℝ) / 2 ^ 54 + 1 / 2 ^ 53 * (1 / 2 ^ 8) + 1 / 2 ^ 80 + 101 / 100 / 2 ^ 8 * (1 / 2 ^ 51) ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [k1, k2, hc, e1, m, d, t, n2]
  have n3 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
  have s : |val c - val (E * z)| ≤ 51 / 100 := by have := abs_le_of_sub k; linarith only [this, h1, n3]
  obtain ⟨g2, -, e2⟩ := op_sub fc g1 (s.trans (by norm_num))
  refine ⟨g2, ?_⟩
  have := abs_sub_le (val (c - E * z)) (val c - val (E * z)) (C - val E * Z)
  have n4 : (1 : ℝ) / 2 ^ 53 * (51 / 100) + 1 / 2 ^ 80 + 1 / 2 ^ 53 ≤ 1 / 2 ^ 51 := by norm_num
  linarith only [this, e2, s, k, t, n4]

/-- `e^(-(E + El)) - 1 + E`, for `E` below `2^-8`. -/
def em2 (E El : Binary64) : Binary64 :=
  E * E * (d64 4602678819172646912 - E * (d64 4595172819793696085 - E * (d64 4586165620538955093 - E * (d64 4575957461383581969 - E * d64 4564047942368979991)))) - El

private theorem em2_real {e W El x : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 8) (eW : |e - W| ≤ 101 / 100 * (1 / 2 ^ 53) * W) (W0 : 0 ≤ W)
    (sum : |e + El - W| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * W) (hl : |El| ≤ 101 / 100 * (1 / 2 ^ 53) * W)
    (hx : |x - e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))| ≤ 1 / 2 ^ 58 * e + 1 / 2 ^ 998) :
    |e - (x - El) - (1 - Real.exp (-W))| ≤ 9 / 10 / 2 ^ 57 * W + 1 / 2 ^ 998 := by
  have eW' := abs_le.1 eW
  have W1 : W ≤ 1 / 200 := by linarith only [eW'.1, e1, W0]
  have T := Real.exp_bound (x := -e) (by rw [abs_neg, abs_of_nonneg e0]; linarith only [e1]) (n := 7) (by norm_num)
  rw [abs_neg, abs_of_nonneg e0] at T
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at T
  push_cast at T
  have T7 : e ^ 7 ≤ 1 / 2 ^ 48 * e := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e0 e1 6) e0
    rw [show e ^ 7 = e ^ 6 * e by ring]; refine this.trans (le_of_eq (by norm_num))
  have Ee : Real.exp (-e) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [e0])
  have Ee' : 1 - e ≤ Real.exp (-e) := by have := Real.add_one_le_exp (-e); linarith only [this]
  have D := Real.abs_exp_sub_one_sub_id_le (x := e - W) (eW.trans (by linarith only [W1, W0]))
  have sq : (e - W) ^ 2 ≤ 1 / 2 ^ 100 * W := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) eW 2).trans ?_
    have := mul_le_mul_of_nonneg_left W1 (by positivity : (0 : ℝ) ≤ (101 / 100 * (1 / 2 ^ 53)) ^ 2 * W)
    have n := mul_le_mul_of_nonneg_right (by norm_num : ((101 : ℝ) / 100 * (1 / 2 ^ 53)) ^ 2 * (1 / 200) ≤ 1 / 2 ^ 100) W0
    linarith only [this, n]
  have split : Real.exp (-W) = Real.exp (-e) * Real.exp (e - W) := by rw [← Real.exp_add]; ring_nf
  have key : e - (x - El) - (1 - Real.exp (-W)) = (Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720))))))) +
      -(x - e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))) + Real.exp (-e) * (Real.exp (e - W) - 1 - (e - W)) +
      Real.exp (-e) * (e + El - W) + (1 - Real.exp (-e)) * El := by rw [split]; ring
  rw [key]
  have k1 := abs_add_le (Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))))
    (-(x - e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))))
  have k2 := abs_add_le ((Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720))))))) +
      -(x - e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720))))))) (Real.exp (-e) * (Real.exp (e - W) - 1 - (e - W)))
  have k3 := abs_add_le ((Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720))))))) +
      -(x - e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))) + Real.exp (-e) * (Real.exp (e - W) - 1 - (e - W))) (Real.exp (-e) * (e + El - W))
  have k4 := abs_add_le ((Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720))))))) +
      -(x - e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))) + Real.exp (-e) * (Real.exp (e - W) - 1 - (e - W)) + Real.exp (-e) * (e + El - W))
      ((1 - Real.exp (-e)) * El)
  have t1 : |Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720))))))| ≤ 1 / 2 ^ 60 * e := by
    have r : Real.exp (-e) - (1 - e + e ^ 2 * (1 / 2 - e * (1 / 6 - e * (1 / 24 - e * (1 / 120 - e * (1 / 720)))))) =
      Real.exp (-e) - (0 + (-e) ^ 0 / 1 + (-e) ^ 1 / 1 + (-e) ^ 2 / 2 + (-e) ^ 3 / 6 + (-e) ^ 4 / 24 + (-e) ^ 5 / 120 + (-e) ^ 6 / 720) := by ring
    rw [r]
    norm_num at T ⊢
    linarith only [T, T7, e0]
  have E0 := Real.exp_pos (-e)
  have t2 : |Real.exp (-e) * (Real.exp (e - W) - 1 - (e - W))| ≤ 1 / 2 ^ 100 * W := by
    rw [abs_mul, abs_of_pos E0]; exact (mul_le_of_le_one_left (abs_nonneg _) Ee).trans (D.trans sq)
  have t3 : |Real.exp (-e) * (e + El - W)| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * W := by
    rw [abs_mul, abs_of_pos E0]; exact (mul_le_of_le_one_left (abs_nonneg _) Ee).trans sum
  have t4 : |(1 - Real.exp (-e)) * El| ≤ 1 / 2 ^ 8 * (101 / 100 * (1 / 2 ^ 53) * W) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [Ee] : 0 ≤ 1 - Real.exp (-e))]
    exact mul_le_mul (by linarith only [Ee', e1]) hl (abs_nonneg _) (by positivity)
  rw [abs_neg] at k1
  linarith only [k1, k2, k3, k4, t1, t2, t3, t4, hx, eW'.2, W0]

theorem em2_near {E El : Binary64} {W : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (hE : val E ≤ 1 / 2 ^ 8) :
    Fin64 (em2 E El) ∧ |val (em2 E El)| ≤ 102 / 100 / 2 ^ 9 * W + 1 / 2 ^ 990 ∧ |val E - val (em2 E El) - (1 - Real.exp (-W))| ≤ 1 / 2 ^ 57 * W + 1 / 2 ^ 990 := by
  obtain ⟨a1, a1'⟩ : Fin64 (d64 4602678819172646912) ∧ |val (d64 4602678819172646912) - 1 / 2| ≤ 1 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 4602678819172646912) = _ from v, abs_le]; push_cast; constructor <;> norm_num⟩
  obtain ⟨a2, a2'⟩ : Fin64 (d64 4595172819793696085) ∧ |val (d64 4595172819793696085) - 1 / 6| ≤ 1 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := 4595172819793696085) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 4595172819793696085) = _ from v, abs_le]; push_cast; constructor <;> norm_num⟩
  obtain ⟨a3, a3'⟩ : Fin64 (d64 4586165620538955093) ∧ |val (d64 4586165620538955093) - 1 / 24| ≤ 1 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := 4586165620538955093) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 4586165620538955093) = _ from v, abs_le]; push_cast; constructor <;> norm_num⟩
  obtain ⟨a4, a4'⟩ : Fin64 (d64 4575957461383581969) ∧ |val (d64 4575957461383581969) - 1 / 120| ≤ 1 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := 4575957461383581969) (q := 4803839602528529 / 576460752303423488) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 4575957461383581969) = _ from v, abs_le]; push_cast; constructor <;> norm_num⟩
  obtain ⟨a5, a5'⟩ : Fin64 (d64 4564047942368979991) ∧ |val (d64 4564047942368979991) - 1 / 720| ≤ 1 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := 4564047942368979991) (q := 6405119470038039 / 4611686018427387904) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 4564047942368979991) = _ from v, abs_le]; push_cast; constructor <;> norm_num⟩
  have fE := H.fE
  have fl := H.fl
  have h1 := H.hi
  have h2 := H.lo
  have h3 := H.sum
  clear H
  unfold em2
  generalize d64 4602678819172646912 = c1 at *
  generalize d64 4595172819793696085 = c2 at *
  generalize d64 4586165620538955093 = c3 at *
  generalize d64 4575957461383581969 = c4 at *
  generalize d64 4564047942368979991 = c5 at *
  have h1' := abs_le.1 h1
  have e0 : 0 ≤ val E := by linarith only [h1'.1, W0]
  have aE : |val E| ≤ 101 / 100 / 2 ^ 8 := by rw [abs_of_nonneg e0]; linarith only [hE]
  have en : (101 : ℝ) / 100 / 2 ^ 8 ≤ 1 / 200 := by norm_num
  have M : ∀ {Z : ℝ}, |Z| ≤ 1 / 2 → |val E * Z| ≤ 1 / 200 * (1 / 2) := fun h => by rw [abs_mul]; exact mul_le_mul (aE.trans en) h (abs_nonneg _) (by norm_num)
  obtain ⟨b4, d4⟩ := hstep a4 a5 fE a4' (a5'.trans (by norm_num)) (by norm_num [abs_le]) (by norm_num [abs_le]) aE (by
    have := abs_le.1 (M (Z := 1 / 720) (by norm_num [abs_le])); exact abs_le.2 ⟨by linarith only [this.2], by linarith only [this.1]⟩)
  have m4 := abs_le.1 (M (Z := 1 / 720) (by norm_num [abs_le]))
  have B4 : |1 / 120 - val E * (1 / 720)| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [m4.2], by linarith only [m4.1]⟩
  have m3 := abs_le.1 (M B4)
  have B3 : |1 / 24 - val E * (1 / 120 - val E * (1 / 720))| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [m3.2], by linarith only [m3.1]⟩
  have m2 := abs_le.1 (M B3)
  have B2 : |1 / 6 - val E * (1 / 24 - val E * (1 / 120 - val E * (1 / 720)))| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [m2.2], by linarith only [m2.1]⟩
  have m1 : 0 ≤ val E * (1 / 6 - val E * (1 / 24 - val E * (1 / 120 - val E * (1 / 720)))) := mul_nonneg e0 (by linarith only [m2.2])
  have m1' := abs_le.1 (M B2)
  have B1 : |1 / 2 - val E * (1 / 6 - val E * (1 / 24 - val E * (1 / 120 - val E * (1 / 720))))| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [m1'.2], by linarith only [m1]⟩
  obtain ⟨b3, d3⟩ := hstep a3 b4 fE a3' d4 (by norm_num [abs_le]) B4 aE B3
  obtain ⟨b2, d2⟩ := hstep a2 b3 fE a2' d3 (by norm_num [abs_le]) B3 aE B2
  obtain ⟨b1, d1⟩ := hstep a1 b2 fE a1' d2 (by norm_num [abs_le]) B2 aE B1
  clear d2 d3 d4 b2 b3 b4 m1 m1' m2 m3 m4 B2 B3 B4 a1' a2' a3' a4' a5' M
  generalize c1 - E * (c2 - E * (c3 - E * (c4 - E * c5))) = p at *
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / 2 - val E * (1 / 6 - val E * (1 / 24 - val E * (1 / 120 - val E * (1 / 720)))) := ⟨_, rfl⟩
  rw [← hZ] at d1 B1
  have sq0 : 0 ≤ val E * val E := mul_nonneg e0 e0
  have sq1 : val E * val E ≤ 1 / 2 ^ 8 * val E := mul_le_mul_of_nonneg_right hE e0
  have t : (1 : ℝ) / 2 ^ 1000 * 2 = 1 / 2 ^ 999 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  obtain ⟨g1, -, e1⟩ := op_mul fE fE (by rw [abs_of_nonneg sq0]; exact (sq1.trans (mul_le_mul_of_nonneg_left hE (by positivity))).trans (by norm_num))
  rw [abs_of_nonneg sq0] at e1
  generalize E * E = h at *
  have p1 : |val p| ≤ 51 / 100 := by
    have := abs_le_of_sub d1; have n : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
    linarith only [this, B1, n]
  have h' : |val h| ≤ 1001 / 1000 * (val E * val E) + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub e1; rw [abs_of_nonneg sq0] at this; linarith only [this, sq0]
  have hp : |val h * val p| ≤ 511 / 1000 * (val E * val E) + 1 / 2 ^ 1000 := by
    rw [abs_mul]
    have := mul_le_mul h' p1 (abs_nonneg _) (by positivity)
    linarith only [this, sq0, t0]
  have hp1 : 511 / 1000 * (val E * val E) + 1 / 2 ^ 1000 ≤ 1 := by
    have n : (1 : ℝ) / 2 ^ 8 * (1 / 2 ^ 8) ≤ 1 / 100 := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
    linarith only [sq1, hE, n, n2]
  obtain ⟨g2, -, e2⟩ := op_mul g1 b1 ((hp.trans hp1).trans (by norm_num))
  have X : |val (h * p) - val E ^ 2 * Z| ≤ 6 / 2 ^ 53 * (val E * val E) + 1 / 2 ^ 999 := by
    have k1 := abs_add_le (val (h * p) - val h * val p) ((val h - val E * val E) * val p)
    have k2 := abs_add_le (val (h * p) - val h * val p + (val h - val E * val E) * val p) (val E * val E * (val p - Z))
    rw [show val (h * p) - val h * val p + (val h - val E * val E) * val p + val E * val E * (val p - Z) = val (h * p) - val E ^ 2 * Z by ring] at k2
    rw [abs_mul (val E * val E), abs_of_nonneg sq0] at k2
    rw [abs_mul (val h - _)] at k1
    have j1 := mul_le_mul e1 p1 (abs_nonneg _) (by positivity)
    have j2 := mul_le_mul_of_nonneg_left d1 sq0
    linarith only [k1, k2, j1, j2, e2, hp, t, t0, sq0]
  have eW : val E ≤ 1001 / 1000 * W := by linarith only [h1'.2, W0]
  have x1 : |val (h * p)| ≤ 1001 / 1000 / 2 ^ 9 * val E + 1 / 2 ^ 999 := by
    have := abs_le_of_sub X
    rw [abs_mul (val E ^ 2), abs_of_nonneg (sq_nonneg (val E)), pow_two] at this
    have j := mul_le_mul_of_nonneg_left B1 sq0
    linarith only [this, j, sq1, sq0]
  have t' : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 990 / 2 := by norm_num
  have t'' : (1 : ℝ) / 2 ^ 999 * 2 = 1 / 2 ^ 998 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 100 := by norm_num
  have y1 : |val (h * p) - val El| ≤ 1011 / 1000 / 2 ^ 9 * W + 1 / 2 ^ 999 := (abs_sub _ _).trans (by linarith only [x1, h2, eW, W0])
  have W1 : W ≤ 1 / 100 := by linarith only [h1'.1, hE, W0]
  obtain ⟨g3, -, e3⟩ := op_sub g2 fl (y1.trans (le_trans (b := 1) (by linarith only [W1, W0, t', t'', t1, t0]) (by norm_num)))
  have R := em2_real e0 hE h1 W0 h3 h2 (x := val (h * p)) (by rw [← hZ]; linarith only [X, sq1, e0, t'', t0, t])
  refine ⟨g3, ?_, ?_⟩
  · have := abs_le_of_sub e3; linarith only [this, y1, t', t'', t0, W0]
  · have := abs_sub (val E - (val (h * p) - val El) - (1 - Real.exp (-W))) (val (h * p - El) - (val (h * p) - val El))
    rw [show val E - (val (h * p) - val El) - (1 - Real.exp (-W)) - (val (h * p - El) - (val (h * p) - val El)) = val E - val (h * p - El) - (1 - Real.exp (-W)) by ring] at this
    linarith only [this, R, e3, y1, t', t'', t0, W0]

/-! ## The pieces of `1 - e^(-W)·(1 + m)` -/
end Mathri.Special.GammaInc
