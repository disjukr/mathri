/-
The reduced argument of the rows of `p = √(2(ex + 1))` of the binary64 `lambertw0` and `lambertwm1`: `pz`, `(ph - c) + r·v`
against `p - c`, `v ≈ 1/(2c)` (`pz_spec`, `pz_zero`).
-/
module

public import Mathri.Special.Lambertw0.F64.ArgP
public import Mathri.Special.F64.PairSum
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Sqrt
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Erf Mathri.Atan Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(ph - c) + r·v`. -/
def pz (s : Binary64 × Binary64) (wc wv : Binary64) : Binary64 := s.1 - wc + s.2 * wv

/-- **The reduced argument** in the row `i ≥ 1`. -/
theorem pz_spec {i : ℕ} (hi : 1 ≤ i) {c v : ℚ} {C : RowCert} (h : pOK i c v C = true) {s : Binary64 × Binary64} {wc wv : Binary64} {p : ℝ}
    (f1 : Fin64 s.1) (f2 : Fin64 s.2) (fc : Fin64 wc) (vc : val wc = c) (fv : Fin64 wv) (vv : val wv = v)
    (h2 : val s.1 ≤ 3 / 2) (hp0 : 0 < p) (e1 : |val s.1 ^ 2 + val s.2 - p ^ 2| ≤ p ^ 2 / 2 ^ 95 + 1 / 2 ^ 100)
    (e2 : |val s.2| ≤ 49 / 10 / 2 ^ 53 * p ^ 2 + 1 / 2 ^ 100) (hj : |val s.1 - i / 16| ≤ 1 / 32) :
    |p - c| ≤ (C.rn : ℝ) / 2 ^ 40 ∧ Fin64 (pz s wc wv) ∧ |val (pz s wc wv) - (p - c)| ≤ C.ez / 2 ^ 256 := by
  simp only [pOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, hr⟩, hv⟩, hrc⟩, hz⟩ := h
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  have hv' := (Rat.cast_le (K := ℝ)).2 hv
  have hrc' := (Rat.cast_le (K := ℝ)).2 hrc
  have hz' := (Rat.cast_le (K := ℝ)).2 hz
  push_cast at c1' c2' hr' hv' hrc' hz'
  set P := val s.1
  set R := val s.2
  set c' := (c : ℝ)
  set r := (C.r : ℝ)
  set y := (v : ℝ)
  have p0 := hp0
  have j1 := abs_le.1 hj
  have hP : 1 / 32 ≤ P := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith only [j1.1, this]
  have h0 : 0 < P := by linarith only [hP]
  have hr1 := abs_le.1 (show |(i : ℝ) / 16 - c'| ≤ r - 1 / 32 - 1 / 2 ^ 40 by linarith only [hr'])
  have r0 : 1 / 32 ≤ r := by linarith only [hr1.1, hr1.2]
  have hPc : |P - c'| ≤ r - 1 / 2 ^ 40 := by
    rw [abs_le]; constructor <;> linarith only [j1.1, j1.2, hr1.1, hr1.2]
  have hPc' := abs_le.1 hPc
  -- `p` against `P`
  have hd : p - P = (p ^ 2 - P ^ 2) / (p + P) := by
    rw [eq_div_iff (by linarith only [p0, h0])]; ring
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have p2 : p ≤ 2 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith only [hc, e1'.1, e2'.2, h2, h0]
  have e3 : |p ^ 2 - P ^ 2| ≤ 495 / 100 / 2 ^ 53 * p ^ 2 + 1 / 2 ^ 99 := by
    rw [abs_le]; constructor <;> nlinarith only [e1'.1, e1'.2, e2'.1, e2'.2, p0]
  have dP : |p - P| ≤ 5 / 2 / 2 ^ 53 * p + 1 / 2 ^ 88 := by
    have p1 : P * (1 - 1 / 2 ^ 30) ≤ p := by
      by_contra hc
      rw [not_le] at hc
      nlinarith only [hc, e1'.1, e1'.2, e2'.1, e2'.2, hP, p0, p2]
    have p3 : p * (1 - 1 / 2 ^ 48) ≤ P := by
      by_contra hc
      rw [not_le] at hc
      have a := mul_lt_mul_of_pos_left hc p0
      have b := mul_lt_mul_of_pos_left hc h0
      nlinarith only [a, b, e1'.1, e1'.2, e2'.1, e2'.2, hP, p0, p1]
    rw [hd, abs_div, abs_of_pos (by linarith only [p0, h0] : 0 < p + P), div_le_iff₀ (by linarith only [p0, h0])]
    refine e3.trans ?_
    have g := mul_le_mul_of_nonneg_left p3 p0.le
    nlinarith only [g, p0, hP]
  have dP' := abs_le.1 dP
  have hpc : |p - c'| ≤ r := by
    rw [abs_le]; constructor <;> linarith only [dP'.1, dP'.2, hPc'.1, hPc'.2, p2]
  refine ⟨by rw [← C.r_cast]; exact hpc, ?_⟩
  have hpc' := abs_le.1 hpc
  have pc : p ≤ c' + r := by linarith only [hpc'.2]
  have cpos : 0 < c' := by linarith only [c1']
  -- the operations
  have hv1 := abs_le.1 hv'
  have y1 : |y - 1 / (2 * c')| ≤ 1 / 2 ^ 52 * (1 / (2 * c')) := by
    rw [show y - 1 / (2 * c') = (y * (2 * c') - 1) * (1 / (2 * c')) by field_simp, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * c'))]
    exact mul_le_mul_of_nonneg_right hv' (by positivity)
  have iv : 1 / (2 * c') ≤ 10 := by rw [div_le_iff₀ (by positivity)]; linarith only [c1']
  have iv0 : 0 < 1 / (2 * c') := by positivity
  have y2 : |y| ≤ 11 := by
    have := abs_le_of_sub y1; rw [abs_of_pos iv0] at this; linarith only [this, iv]
  have R1 : |R| ≤ 1 / 2 ^ 48 := by nlinarith only [e2, p2, p0]
  have Ry : |R * y| ≤ 11 / 2 ^ 48 := by
    rw [abs_mul]; refine (mul_le_mul R1 y2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g1, w1⟩ := sub_ok f1 fc (by rw [vc]; linarith only [hPc, hrc', c2'])
  have k1 := rn_err (P - val wc)
  rw [← w1, vc] at k1
  obtain ⟨g2, w2⟩ := mul_ok f2 fv (by rw [vv]; exact Ry.trans (by norm_num))
  have k2 := rn_err (R * val wv)
  rw [← w2, vv] at k2
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  have Ry' := abs_le.1 Ry
  have a3 : |val (s.1 - wc) + val (s.2 * wv)| ≤ r * (1 + 1 / 2 ^ 20) := by
    rw [abs_le]
    constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, Ry'.1, Ry'.2, Ry, hPc'.1, hPc'.2, hPc, r0]
  obtain ⟨g3, w3⟩ := add_ok g1 g2 (a3.trans (by linarith only [hrc', c2']))
  have k3 := rn_err (val (s.1 - wc) + val (s.2 * wv))
  rw [← w3] at k3
  have k3' := abs_le.1 k3
  refine ⟨g3, ?_⟩
  -- the correction
  have m1 : |R * y - (p - P)| ≤ 5 / 2 / 2 ^ 53 * r * (c' + r) / c' + 1 / 2 ^ 84 := by
    have h1 : |R * y - R * (1 / (2 * c'))| ≤ 1 / 2 ^ 95 := by
      rw [← mul_sub, abs_mul]
      refine (mul_le_mul R1 (y1.trans (mul_le_mul_of_nonneg_left iv (by positivity))) (abs_nonneg _) (by positivity)).trans ?_
      norm_num
    have h2 : |(R - (p ^ 2 - P ^ 2)) * (1 / (2 * c'))| ≤ 1 / 2 ^ 88 := by
      rw [abs_mul, abs_of_pos iv0]
      have : |R - (p ^ 2 - P ^ 2)| ≤ 1 / 2 ^ 92 := by
        rw [show R - (p ^ 2 - P ^ 2) = P ^ 2 + R - p ^ 2 by ring]; nlinarith only [e1, p2, p0]
      refine (mul_le_mul this iv iv0.le (by positivity)).trans (by norm_num)
    have h3 : |(p ^ 2 - P ^ 2) * (1 / (2 * c')) - (p - P)| ≤ 5 / 2 / 2 ^ 53 * r * (c' + r) / c' + 1 / 2 ^ 86 := by
      rw [show (p ^ 2 - P ^ 2) * (1 / (2 * c')) - (p - P) = (p - P) * (p + P - 2 * c') / (2 * c') by field_simp; ring,
        abs_div, abs_mul, abs_of_pos (by linarith only [cpos] : 0 < 2 * c'), div_le_iff₀ (by linarith only [cpos])]
      have a : |p + P - 2 * c'| ≤ 2 * r := by
        rw [abs_le]; constructor <;> linarith only [hpc'.1, hpc'.2, hPc'.1, hPc'.2]
      have b : |p - P| ≤ 5 / 2 / 2 ^ 53 * (c' + r) + 1 / 2 ^ 88 := by linarith only [dP, pc]
      refine (mul_le_mul b a (abs_nonneg _) (by positivity)).trans ?_
      have e : (5 / 2 / 2 ^ 53 * r * (c' + r) / c' + 1 / 2 ^ 86) * (2 * c') =
        5 / 2 / 2 ^ 53 * (c' + r) * (2 * r) + 1 / 2 ^ 86 * (2 * c') := by field_simp
      rw [e]
      linarith only [hrc', cpos]
    have t1 := abs_le.1 h1
    have t2 := abs_le.1 h2
    have t3 := abs_le.1 h3
    rw [sub_mul] at t2
    rw [abs_le]
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
  have m1' := abs_le.1 m1
  refine le_trans ?_ hz'
  generalize 5 / 2 / 2 ^ 53 * r * (c' + r) / c' = K at m1' ⊢
  show |val (s.1 - wc + s.2 * wv) - (p - c')| ≤ _
  rw [abs_le]
  constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, k3'.1, k3'.2, m1'.1, m1'.2, a3, Ry, hPc, r0]

/-- **The reduced argument** in the first row. -/
theorem pz_zero {v : ℚ} {C : RowCert} (h : p0OK v C = true) {s : Binary64 × Binary64} {wc wv : Binary64} {p : ℝ}
    (f1 : Fin64 s.1) (f2 : Fin64 s.2) (fc : Fin64 wc) (vc : val wc = 0) (fv : Fin64 wv) (vv : val wv = v)
    (h0 : 0 < val s.1) (hp0 : 1 / 2 ^ 28 ≤ p) (e1 : |val s.1 ^ 2 + val s.2 - p ^ 2| ≤ p ^ 2 / 2 ^ 95 + 1 / 2 ^ 100)
    (e2 : |val s.2| ≤ 49 / 10 / 2 ^ 53 * p ^ 2 + 1 / 2 ^ 100) (hj : val s.1 ≤ 1 / 32) :
    p ≤ (C.rn : ℝ) / 2 ^ 40 ∧ Fin64 (pz s wc wv) ∧ |val (pz s wc wv) - p| ≤ C.ez / 2 ^ 256 := by
  simp only [p0OK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hz⟩, hv⟩ := h
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  have hz' := (Rat.cast_le (K := ℝ)).2 hz
  push_cast at hr' hz'
  rw [hv, Rat.cast_zero] at vv
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp0
  obtain ⟨g1, w1⟩ := sub_ex f1 fc (by rw [vc, sub_zero]; exact onGrid_val f1)
    (by rw [vc, sub_zero, abs_of_pos h0]; linarith only [hj])
  obtain ⟨g2, w2⟩ := mul_ok f2 fv (by rw [vv, mul_zero, abs_zero]; positivity)
  rw [vv, mul_zero, roundAt_of_onGrid onGrid_zero] at w2
  rw [vc, sub_zero] at w1
  obtain ⟨g3, w3⟩ := add_ex g1 g2 (by rw [w1, w2, add_zero]; exact onGrid_val f1)
    (by rw [w1, w2, add_zero, abs_of_pos h0]; linarith only [hj])
  rw [w1, w2, add_zero] at w3
  have dP : |val s.1 - p| ≤ 5 / 2 / 2 ^ 53 * p + 1 / 2 ^ 71 := by
    have hd : val s.1 - p = (val s.1 ^ 2 - p ^ 2) / (val s.1 + p) := by
      rw [eq_div_iff (by linarith only [p0, h0])]; ring
    rw [hd, abs_div, abs_of_pos (by linarith only [p0, h0] : 0 < val s.1 + p), div_le_iff₀ (by linarith only [p0, h0])]
    have e3 : |val s.1 ^ 2 - p ^ 2| ≤ 495 / 100 / 2 ^ 53 * p ^ 2 + 1 / 2 ^ 99 := by
      rw [abs_le]; constructor <;> linarith only [e1'.1, e1'.2, e2'.1, e2'.2, sq_nonneg p]
    have e3' := abs_le.1 e3
    have p2 : 1 / 2 ^ 56 ≤ p ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hp0
      norm_num at this ⊢; linarith only [this]
    have p3 : p * (1 - 1 / 2 ^ 40) ≤ val s.1 := by
      by_contra hc
      rw [not_le] at hc
      have a := mul_self_lt_mul_self h0.le hc
      linarith only [a, e3'.1, p2]
    refine e3.trans ?_
    have g := mul_le_mul_of_nonneg_left p3 p0.le
    linarith only [g, h0, hp0, p2]
  have dP' := abs_le.1 dP
  have p1 : p ≤ 1 / 31 := by linarith only [dP'.1, hj]
  refine ⟨by rw [← C.r_cast]; linarith only [dP'.1, hj, hr', p1], g3, ?_⟩
  show |val (s.1 - wc + s.2 * wv) - p| ≤ _
  rw [w3]
  exact dP.trans (le_trans (by linarith only [dP'.1, hj, hr', p1]) hz')

end Mathri.Special.Lambertw0.F64
