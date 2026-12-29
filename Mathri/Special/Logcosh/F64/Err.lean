/-
The two paths of `logcosh` below `1/2`: `a²/2` for `a < 2^-26` (`tinyF_spec`), and `h + (e + a⁴·P(a²))`
with `h` exact (`smallF_spec`).
-/
module

public import Mathri.Special.F64.NearU
public import Mathri.Special.Logcosh.F64.Fn
public import Mathri.Special.Logcosh.F64.Poly
public import Mathri.Special.Logcosh.Spec
public import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Log1p.F64.P0.Spec
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Logcosh.F64

open Mathri.F64 Mathri.Real Mathri.Sinh FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (hi)

set_option exponentiation.threshold 2000

/-! ## Errors of operations on values of moderate size -/

/-- `r` is within `e` of `v`, `|v| ≤ M`. -/
def Near (r : Binary64) (v M e : ℝ) : Prop := Fin64 r ∧ |val r - v| ≤ e ∧ |v| ≤ M

theorem near_word {w : ℕ} {q : ℚ} (h : decodes w q = true) : Near (d64 w) q |(q : ℝ)| 0 := by
  obtain ⟨f, v⟩ := of_decodes h
  have v' : val (d64 w) = (q : ℝ) := v
  exact ⟨f, by rw [v', sub_self, abs_zero], le_rfl⟩

private theorem near_rn {z v M e : ℝ} (hv : |v| ≤ M) (hz : |z - v| ≤ e) :
    |Model.roundAt fmt z - v| ≤ e + (M + e) / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h := rn_err z
  have h1 : |z| ≤ M + e := by
    have := abs_sub_abs_le_abs_sub z v; linarith only [this, hz, hv]
  have h2 := abs_sub_le (Model.roundAt fmt z) z v
  linarith only [h, h1, h2, hz]

theorem near_add {a b : Binary64} {va vb Ma Mb ea eb : ℝ} (ha : Near a va Ma ea) (hb : Near b vb Mb eb)
    (hM : Ma + ea + (Mb + eb) ≤ 2 ^ 32) :
    Near (a + b) (va + vb) (Ma + Mb) (ea + eb + (Ma + Mb + (ea + eb)) / 2 ^ 53 + 1 / 2 ^ 200) := by
  obtain ⟨fa, h1, h2⟩ := ha
  obtain ⟨fb, h3, h4⟩ := hb
  have hz : |val a + val b - (va + vb)| ≤ ea + eb := by
    rw [show val a + val b - (va + vb) = val a - va + (val b - vb) by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)
  have hv : |va + vb| ≤ Ma + Mb := (abs_add_le _ _).trans (add_le_add h2 h4)
  have hs : |val a + val b| ≤ 2 ^ 64 := by
    have := abs_sub_abs_le_abs_sub (val a + val b) (va + vb)
    have c : (2 : ℝ) ^ 32 ≤ 2 ^ 64 := by norm_num
    linarith only [this, hz, hv, hM, c]
  obtain ⟨f, v⟩ := add_ok fa fb hs
  exact ⟨f, v ▸ near_rn hv hz, hv⟩

theorem near_mul {a b : Binary64} {va vb Ma Mb ea eb : ℝ} (ha : Near a va Ma ea) (hb : Near b vb Mb eb)
    (hMa : Ma + ea ≤ 2 ^ 32) (hMb : Mb + eb ≤ 2 ^ 32) :
    Near (a * b) (va * vb) (Ma * Mb)
      (ea * Mb + (Ma * eb + ea * eb) + (Ma * Mb + (ea * Mb + (Ma * eb + ea * eb))) / 2 ^ 53 +
        1 / 2 ^ 200) := by
  obtain ⟨fa, h1, h2⟩ := ha
  obtain ⟨fb, h3, h4⟩ := hb
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans h1
  have eb0 : 0 ≤ eb := (abs_nonneg _).trans h3
  have Ma0 : 0 ≤ Ma := (abs_nonneg _).trans h2
  have Mb0 : 0 ≤ Mb := (abs_nonneg _).trans h4
  have hz : |val a * val b - va * vb| ≤ ea * Mb + (Ma * eb + ea * eb) := by
    rw [show val a * val b - va * vb = (val a - va) * vb + (va * (val b - vb) +
      (val a - va) * (val b - vb)) by ring]
    refine (abs_add_le _ _).trans (add_le_add (pm h1 h4) ?_)
    exact (abs_add_le _ _).trans (add_le_add (pm h2 h3) (pm h1 h3))
  have hv : |va * vb| ≤ Ma * Mb := pm h2 h4
  have hs : |val a * val b| ≤ 2 ^ 64 := by
    have k1 : |val a| ≤ 2 ^ 32 := by
      have := abs_sub_abs_le_abs_sub (val a) va; linarith only [this, h1, h2, hMa]
    have k2 : |val b| ≤ 2 ^ 32 := by
      have := abs_sub_abs_le_abs_sub (val b) vb; linarith only [this, h3, h4, hMb]
    exact (pm k1 k2).trans (by norm_num)
  obtain ⟨f, v⟩ := mul_ok fa fb hs
  exact ⟨f, v ▸ near_rn hv hz, hv⟩

theorem Near.mono {r : Binary64} {v M e M' e' : ℝ} (h : Near r v M e) (hM : M ≤ M') (he : e ≤ e') :
    Near r v M' e' := ⟨h.1, h.2.1.trans he, h.2.2.trans hM⟩

/-! ## The polynomial -/

/-- `q₀ ≤ P(s) ≤ 0` for `0 ≤ s ≤ 1/4`. -/
theorem Pc_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : |pv Pc s| ≤ 8334 / 100000 := by
  have hs : |s| ≤ ((1 / 4 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have b := abs_pv_le hs Pc.tail.tail
  have c : pabs Pc.tail.tail (1 / 4) ≤ 2 / 100 := by decide +kernel
  have b' := b.trans ((Rat.cast_le (K := ℝ)).2 c)
  push_cast at b'
  have e : pv Pc s = (Data.q0 : ℝ) + s * ((Data.q1 : ℝ) + s * pv Pc.tail.tail s) := by
    simp only [Pc, List.tail, pv_cons]
  have q0 : (Data.q0 : ℝ) ≤ -(8333 / 100000) ∧ -(8334 / 100000) ≤ (Data.q0 : ℝ) := by
    norm_num [Data.q0]
  have q1 : 222 / 10000 ≤ (Data.q1 : ℝ) ∧ (Data.q1 : ℝ) ≤ 223 / 10000 := by norm_num [Data.q1]
  have m := mul_le_mul h1 b' (abs_nonneg _) (by norm_num)
  have ab : |s * pv Pc.tail.tail s| ≤ 1 / 4 * (2 / 100) := by rw [abs_mul, abs_of_nonneg h0]; exact m
  obtain ⟨l, r⟩ := abs_le.1 ab
  have t0 : 0 ≤ (Data.q1 : ℝ) + s * pv Pc.tail.tail s := by linarith only [l, q1.1]
  have t1 : (Data.q1 : ℝ) + s * pv Pc.tail.tail s ≤ 3 / 100 := by linarith only [r, q1.2]
  have u0 := mul_nonneg h0 t0
  have u1 := mul_le_mul h1 t1 t0 (by norm_num)
  rw [e, abs_le]; constructor <;> linarith only [u0, u1, q0.1, q0.2]

/-- `estP w (w·w)` against `P(a²)`, `w ≈ a² ≤ 1/4`. -/
theorem estP_spec {w w2 : Binary64} {s : ℝ} (hw : Near w s (1 / 4) (1 / 2 ^ 54))
    (hw2 : Near w2 (s ^ 2) (1 / 16) (1 / 2 ^ 55)) (hs0 : 0 ≤ s) :
    Near (estP w w2) (pv Pc s) (8334 / 100000) (27 / 100 / 2 ^ 53) := by
  have c0 := (near_word Data.q0_ok).mono (M' := 8334 / 100000) (e' := 0)
    (by norm_num [Data.q0, abs_of_neg]) le_rfl
  have c1 := (near_word Data.q1_ok).mono (M' := 2223 / 100000) (e' := 0)
    (by norm_num [Data.q1, abs_of_nonneg]) le_rfl
  have c2 := (near_word Data.q2_ok).mono (M' := 9 / 1000) (e' := 0)
    (by norm_num [Data.q2, abs_of_neg]) le_rfl
  have c3 := (near_word Data.q3_ok).mono (M' := 4 / 1000) (e' := 0)
    (by norm_num [Data.q3, abs_of_nonneg]) le_rfl
  have c4 := (near_word Data.q4_ok).mono (M' := 2 / 1000) (e' := 0)
    (by norm_num [Data.q4, abs_of_neg]) le_rfl
  have c5 := (near_word Data.q5_ok).mono (M' := 1 / 1000) (e' := 0)
    (by norm_num [Data.q5, abs_of_nonneg]) le_rfl
  have c6 := (near_word Data.q6_ok).mono (M' := 1 / 1000) (e' := 0)
    (by norm_num [Data.q6, abs_of_neg]) le_rfl
  have c7 := (near_word Data.q7_ok).mono (M' := 1 / 1000) (e' := 0)
    (by norm_num [Data.q7, abs_of_nonneg]) le_rfl
  have c8 := (near_word Data.q8_ok).mono (M' := 1 / 1000) (e' := 0)
    (by norm_num [Data.q8, abs_of_neg]) le_rfl
  have c9 := (near_word Data.q9_ok).mono (M' := 1 / 1000) (e' := 0)
    (by norm_num [Data.q9, abs_of_nonneg]) le_rfl
  have c10 := (near_word Data.q10_ok).mono (M' := 1 / 1000) (e' := 0)
    (by norm_num [Data.q10, abs_of_neg]) le_rfl
  have w4 := (near_mul hw2 hw2 (by norm_num) (by norm_num)).mono (M' := 1 / 256) (e' := 1 / 2 ^ 57)
    (by norm_num) (by norm_num)
  have t12 := (near_add c1 (near_mul hw c2 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 245 / 10000) (e' := 40 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t34 := (near_add c3 (near_mul hw c4 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 45 / 10000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have t56 := (near_add c5 (near_mul hw c6 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 13 / 10000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have t78 := (near_add c7 (near_mul hw c8 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 13 / 10000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have t9a := (near_add c9 (near_mul hw c10 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 13 / 10000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num)
  have u1 := (near_add t12 (near_mul hw2 t34 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 25 / 1000) (e' := 80 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u2 := (near_add t56 (near_mul hw2 t78 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 14 / 10000) (e' := 1 / 2 ^ 58) (by norm_num) (by norm_num)
  have u3 := (near_add u2 (near_mul w4 t9a (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 15 / 10000) (e' := 1 / 2 ^ 57) (by norm_num) (by norm_num)
  have v1 := (near_add u1 (near_mul w4 u3 (by norm_num) (by norm_num)) (by norm_num)).mono
    (M' := 26 / 1000) (e' := 120 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have m := (near_mul hw v1 (by norm_num) (by norm_num)).mono
    (M' := 65 / 10000) (e' := 85 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have r := (near_add c0 m (by norm_num)).mono
    (M' := 9 / 100) (e' := 18 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
  have e : pv Pc s = (Data.q0 : ℝ) + s * (((Data.q1 + s * Data.q2) + s ^ 2 * (Data.q3 + s * Data.q4)) +
      s ^ 2 * s ^ 2 * (((Data.q5 + s * Data.q6) + s ^ 2 * (Data.q7 + s * Data.q8)) +
        s ^ 2 * s ^ 2 * (Data.q9 + s * Data.q10))) := by
    simp only [Pc, pv_cons, pv_nil]; ring
  refine ⟨r.1, ?_, Pc_le hs0 ((le_abs_self s).trans hw.2.2)⟩
  rw [e]; exact r.2.1.trans (by norm_num)

/-! ## `log(cosh a)` near `0` -/

/-- `L = log(cosh a)` against `a²/2 + a⁴·P(a²)`, and its size, on `0 ≤ a ≤ 1/2`. -/
theorem lc_near {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    |logcosh a - (a ^ 2 / 2 + a ^ 4 * pv Pc (a ^ 2))| ≤ a ^ 2 / 2 ^ 57 ∧
      |a ^ 4 * pv Pc (a ^ 2)| ≤ a ^ 4 * (8334 / 100000) ∧ a ^ 4 ≤ a ^ 2 / 4 ∧
      a ^ 2 * (1 / 2 - 1 / 2 ^ 57) - a ^ 4 * (8334 / 100000) ≤ logcosh a := by
  have s0 : 0 ≤ a ^ 2 := sq_nonneg a
  have s1 : a ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
  have A := approx h0 h1
  have p := Pc_le s0 s1
  have b0 : 0 ≤ a ^ 4 := by positivity
  have q : |a ^ 4 * pv Pc (a ^ 2)| ≤ a ^ 4 * (8334 / 100000) := by
    rw [abs_mul, abs_of_nonneg b0]; exact mul_le_mul_of_nonneg_left p b0
  have c : a ^ 4 ≤ a ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left s1 s0
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]; linarith only [this]
  refine ⟨A, q, c, ?_⟩
  have e1 := (abs_le.1 A).1
  have e2 := (abs_le.1 q).1
  unfold logcosh
  linarith only [e1, e2]

/-- **`a < 2^-26`**: `a²/2`. -/
theorem tinyF_spec {A : Binary64} (fa : Fin64 A) (h0 : 0 ≤ val A) (h1 : val A < 1 / 2 ^ 26) :
    Fin64 (tinyF A) ∧ |val (tinyF A) - logcosh (val A)| ≤ ulp (logcosh (val A)) := by
  set a := val A with ha
  obtain ⟨n1, n2, -, n4⟩ := lc_near h0 (h1.le.trans (by norm_num))
  obtain ⟨fh, vh⟩ : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
    have := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have s0 : 0 ≤ a ^ 2 := sq_nonneg a
  have s1 : a ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ h0 h1.le 2
    exact this.trans (by norm_num)
  have b : a ^ 4 ≤ a ^ 2 * (1 / 2 ^ 52) := by
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left s1 s0
  have low : a ^ 2 * (4999 / 10000) ≤ logcosh a := by linarith only [n4, b, s0]
  unfold tinyF
  by_cases hs : (2 : ℝ) ^ (-1000 : ℤ) ≤ a
  · obtain ⟨f1, v1⟩ := half_exact fa (by rw [← ha, abs_of_nonneg h0]; exact hs)
      (by rw [← ha, abs_of_nonneg h0]; exact h1.le.trans (by norm_num))
    change Fin64 (A * d64 wHalf64) at f1
    change val (A * d64 wHalf64) = a / 2 at v1
    obtain ⟨f2, v2⟩ := mul_ok f1 fa (by
      rw [v1, ← ha, abs_of_nonneg (mul_nonneg (by linarith only [h0]) h0),
        show a / 2 * a = a ^ 2 / 2 by ring]
      exact le_trans (by linarith only [s1]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    refine ⟨f2, ?_⟩
    rw [v2, v1, ← ha]
    refine Mathri.Log1p.rn_faith ?_
    have L0 : 0 ≤ logcosh a := le_trans (mul_nonneg s0 (by norm_num)) low
    rw [abs_of_nonneg L0, show a / 2 * a = a ^ 2 / 2 by ring]
    have e1 := abs_le.1 n1
    have e2 := abs_le.1 n2
    rw [abs_le]; constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, b, s0, low]
  · have hs' : a ≤ (2 : ℝ) ^ (-1000 : ℤ) := (not_le.1 hs).le
    have z : (2 : ℝ) ^ (-1000 : ℤ) * 2 ^ (-1000 : ℤ) ≤ 2 ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have g : OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := by
      simpa using onGrid_of_int 1 (-1074) (by norm_num) (by norm_num)
    have p0 : (0 : ℝ) < 2 ^ (-1000 : ℤ) := two_zpow_pos _
    have p1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := by
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨f1, v1⟩ := mul_ok fa fh (by
      rw [← ha, vh, abs_of_nonneg (mul_nonneg h0 (by norm_num))]
      exact le_trans (by linarith only [hs', p1]) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    rw [← ha, vh] at v1
    have r0 : 0 ≤ val (A * d64 wHalf64) := by
      rw [v1]; exact rn_ge (by simpa using onGrid_int 0 (by norm_num)) (mul_nonneg h0 (by norm_num))
    have r1 : val (A * d64 wHalf64) ≤ 2 ^ (-1000 : ℤ) := by
      rw [v1]
      have og : OnGrid ((2 : ℝ) ^ (-1000 : ℤ)) := by
        have := onGrid_of_int 1 (-1000) (by norm_num) (by norm_num)
        rwa [Int.cast_one, one_mul] at this
      refine rn_le og ?_
      exact (show a * (1 / 2) ≤ a by linarith only [h0]).trans hs'
    have m1 : val (A * d64 wHalf64) * a ≤ 2 ^ (-1074 : ℤ) :=
      (mul_le_mul r1 hs' h0 p0.le).trans z
    have m0 : 0 ≤ val (A * d64 wHalf64) * a := mul_nonneg r0 h0
    have q1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨f2, v2⟩ := mul_ok f1 fa (by
      rw [← ha, abs_of_nonneg m0]
      exact le_trans (m1.trans q1) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    rw [← ha] at v2
    refine ⟨f2, le_trans ?_ (ulp64_ge_min _)⟩
    have y0 : 0 ≤ val (A * d64 wHalf64 * A) := by
      rw [v2]; exact rn_ge (by simpa using onGrid_int 0 (by norm_num)) m0
    have y1 : val (A * d64 wHalf64 * A) ≤ 2 ^ (-1074 : ℤ) := by rw [v2]; exact rn_le g m1
    have sz : a ^ 2 ≤ 2 ^ (-1074 : ℤ) := by
      rw [pow_two]; exact (mul_le_mul hs' hs' h0 p0.le).trans z
    have L0 : 0 ≤ logcosh a := le_trans (mul_nonneg s0 (by norm_num)) low
    have L1 : logcosh a ≤ a ^ 2 := by
      have e1 := (abs_le.1 n1).2
      have e2 := (abs_le.1 n2).2
      linarith only [e1, e2, b, s0]
    rw [abs_le]; constructor <;> linarith only [y0, y1, L0, L1, sz]

/-- **`2^-26 ≤ a < 1/2`**. -/
theorem smallF_spec {A : Binary64} (fa : Fin64 A) (h0 : 1 / 2 ^ 26 ≤ val A) (h1 : val A < 1 / 2) :
    Fin64 (smallF A) ∧ |val (smallF A) - logcosh (val A)| ≤ ulp (logcosh (val A)) := by
  set a := val A with ha
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨n1, n2, n3, n4⟩ := lc_near a0.le h1.le
  have s0 : 0 ≤ a ^ 2 := sq_nonneg a
  have s1 : a ^ 2 ≤ 1 / 4 := by nlinarith only [a0, h1]
  have sl : 1 / 2 ^ 52 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h0 2
    exact le_trans (by norm_num) this
  have b0 : 0 ≤ a ^ 4 := by positivity
  have bl : 1 / 2 ^ 104 ≤ a ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) h0 4
    exact le_trans (by norm_num) this
  obtain ⟨fh, ⟨M, e, hv, hM, -⟩, gd, hd, hle⟩ := Mathri.NoFma.hi_spec fa
    (.inr (by rw [← ha, abs_of_pos a0]; exact le_trans (by norm_num) h0)) 27 ⟨by norm_num, by norm_num⟩
  have hh0 : (0 : ℝ) < 2 ^ ((27 : ℕ) : ℤ) := two_zpow_pos _
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num, ← ha, abs_of_pos a0] at hd
  rw [← ha] at gd
  rw [← ha, abs_of_pos a0] at hle
  unfold smallF
  dsimp only
  generalize hi A 27 = H at *
  set h := val H with hhd
  have hdd := abs_le.1 hd
  have hlo : a * (1 - 1 / 2 ^ 25) ≤ h := by linarith only [hdd.2]
  have h00 : 0 < h := lt_of_lt_of_le (mul_pos a0 (by norm_num)) hlo
  have hha : h ≤ a := le_trans (le_abs_self h) hle
  have h27 : 1 / 2 ^ 27 ≤ h := by linarith only [hlo, h0]
  -- `h·h` is exact
  have e53 : -53 ≤ e := by
    by_contra hc
    have p : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have m : |(M : ℝ)| ≤ 2 ^ 26 := by exact_mod_cast hM.le
    have : |h| ≤ 2 ^ 26 * 2 ^ (-54 : ℤ) := by
      rw [hv, abs_mul, abs_of_pos (two_zpow_pos e)]
      exact mul_le_mul m p (two_zpow_pos e).le (by positivity)
    rw [abs_of_pos h00] at this
    norm_num at this h27
    linarith only [this, h27]
  have gsq : OnGrid (h * h) := by
    have := onGrid_of_int (M * M) (e + e) (by
      rw [abs_mul]
      exact lt_of_le_of_lt (Int.mul_le_mul hM.le hM.le (abs_nonneg _) (by norm_num)) (by norm_num))
      (by omega)
    rw [hv, show (M : ℝ) * 2 ^ e * ((M : ℝ) * 2 ^ e) = ((M * M : ℤ) : ℝ) * 2 ^ (e + e) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
    exact this
  have hh1 : h * h ≤ a ^ 2 := by rw [pow_two]; exact mul_le_mul hha hha h00.le a0.le
  obtain ⟨f1, v1⟩ := mul_ok fh fh (by
    rw [← hhd, abs_of_nonneg (mul_nonneg h00.le h00.le)]
    exact le_trans (hh1.trans s1) (by norm_num))
  rw [← hhd, roundAt_of_onGrid gsq] at v1
  have hsl : (2 : ℝ) ^ (-1000 : ℤ) ≤ h * h := by
    have := mul_le_mul h27 h27 (by norm_num) h00.le
    refine le_trans ?_ this
    rw [show (1 : ℝ) / 2 ^ 27 * (1 / 2 ^ 27) = 2 ^ (-54 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f2, v2⟩ := half_exact f1 (by rw [v1, abs_of_nonneg (mul_nonneg h00.le h00.le)]; exact hsl)
    (by rw [v1, abs_of_nonneg (mul_nonneg h00.le h00.le)]; exact le_trans (hh1.trans s1) (by norm_num))
  change Fin64 (H * H * d64 wHalf64) at f2
  change val (H * H * d64 wHalf64) = val (H * H) / 2 at v2
  rw [v1] at v2
  -- `e = (a - h)·(a + h)/2`
  obtain ⟨f3, v3⟩ := sub_ex fa fh (by rw [← ha, ← hhd]; exact gd)
    (by rw [← ha, ← hhd]; exact le_trans hd (by
      refine le_trans ?_ (show (1 : ℝ) ≤ 2 ^ 64 by norm_num); linarith only [h1, a0]))
  rw [← ha, ← hhd] at v3
  obtain ⟨f4, v4⟩ := add_ok fa fh (by
    rw [← ha, ← hhd, abs_of_pos (add_pos a0 h00)]
    exact le_trans (show a + h ≤ 1 by linarith only [h1, hha]) (by norm_num))
  rw [← ha, ← hhd] at v4
  have r4 := rn_err (a + h)
  rw [← v4, abs_of_pos (add_pos a0 h00)] at r4
  have p4 : |val (A + H)| ≤ a * (21 / 10) := by
    have k := abs_sub_abs_le_abs_sub (val (A + H)) (a + h)
    rw [abs_of_pos (add_pos a0 h00)] at k
    have : (1 : ℝ) / 2 ^ 200 ≤ a / 2 ^ 100 := by
      have := mul_le_mul_of_nonneg_right h0 (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
      refine le_trans (by norm_num) (this.trans_eq (by ring))
    linarith only [k, r4, this, hha, a0]
  have d3 : |val (A - H)| ≤ a * (1 / 2 ^ 25) := by rw [v3]; exact hd.trans_eq (by ring)
  have m5 : |val (A - H) * val (A + H)| ≤ a ^ 2 * (21 / 10 / 2 ^ 25) := by
    exact (pm d3 p4).trans_eq (by ring)
  obtain ⟨f5, v5⟩ := mul_ok f3 f4 (m5.trans (le_trans (mul_le_mul_of_nonneg_right s1 (by positivity))
    (by norm_num)))
  have r5 := rn_err (val (A - H) * val (A + H))
  rw [← v5] at r5
  have t200 : (1 : ℝ) / 2 ^ 200 ≤ a ^ 2 / 2 ^ 148 := by
    have := mul_le_mul_of_nonneg_right sl (show (0 : ℝ) ≤ 1 / 2 ^ 148 by positivity)
    refine le_trans (by norm_num) (this.trans_eq (by ring))
  have p5 : |val ((A - H) * (A + H))| ≤ a ^ 2 * (22 / 10 / 2 ^ 25) := by
    have k := abs_sub_abs_le_abs_sub (val ((A - H) * (A + H))) (val (A - H) * val (A + H))
    linarith only [k, r5, m5, t200, s0]
  obtain ⟨f6, v6⟩ := mul_ok f5 (of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).1 (by
    rw [show val (d64 wHalf64) = 1 / 2 by
        rw [(of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).2]; norm_num, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine le_trans (mul_le_mul_of_nonneg_right p5 (by norm_num)) (le_trans ?_
      (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    linarith only [s1, s0])
  rw [show val (d64 wHalf64) = 1 / 2 by
    rw [(of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).2]; norm_num] at v6
  have r6 := rn_err (val ((A - H) * (A + H)) * (1 / 2))
  change val ((A - H) * (A + H) * d64 wHalf64) = _ at v6
  change Fin64 ((A - H) * (A + H) * d64 wHalf64) at f6
  rw [← v6] at r6
  set E := val ((A - H) * (A + H) * d64 wHalf64) with hE
  have ee : |E - (a - h) * (a + h) / 2| ≤ a ^ 2 / 2 ^ 70 := by
    have r4' : |val (A + H) - (a + h)| ≤ a / 2 ^ 51 := by
      have : (1 : ℝ) / 2 ^ 200 ≤ a / 2 ^ 100 := by
        have := mul_le_mul_of_nonneg_right h0 (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
        refine le_trans (by norm_num) (this.trans_eq (by ring))
      linarith only [r4, this, hha, a0]
    have m : |val (A - H) * val (A + H) - (a - h) * (a + h)| ≤ a ^ 2 / 2 ^ 76 := by
      rw [v3, ← mul_sub, abs_mul]
      refine (mul_le_mul hd r4' (abs_nonneg _) (mul_nonneg (by positivity) a0.le)).trans_eq (by ring)
    have k : |val ((A - H) * (A + H)) * (1 / 2)| ≤ a ^ 2 * (11 / 10 / 2 ^ 25) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [p5]
    have x1 := abs_le.1 r5
    have x2 := abs_le.1 r6
    have x3 := abs_le.1 m
    have x5 : |val ((A - H) * (A + H)) * (1 / 2)| / 2 ^ 53 ≤ a ^ 2 * (11 / 10 / 2 ^ 78) := by
      linarith only [k]
    have x6 : |val (A - H) * val (A + H)| / 2 ^ 53 ≤ a ^ 2 * (21 / 10 / 2 ^ 78) := by
      linarith only [m5]
    rw [abs_le]; constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x5, x6, t200, s0]
  have eb : |(a - h) * (a + h) / 2| ≤ a ^ 2 / 2 ^ 25 := by
    have d : |a - h| ≤ a * (1 / 2 ^ 25) := hd.trans_eq (by ring)
    have pp : |a + h| ≤ a * 2 := by
      rw [abs_of_pos (add_pos a0 h00)]; linarith only [hha]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := pm d pp
    rw [show a * (1 / 2 ^ 25) * (a * 2) = a ^ 2 / 2 ^ 25 * 2 by ring] at this
    linarith only [this]
  -- `w`, `w²` and the polynomial
  obtain ⟨fw, vw⟩ := mul_ok fa fa (by
    rw [← ha, ← pow_two, abs_of_nonneg s0]; exact s1.trans (by norm_num))
  rw [← ha, ← pow_two] at vw
  have rw1 := rn_err (a ^ 2)
  rw [← vw, abs_of_nonneg s0] at rw1
  have nw : Near (A * A) (a ^ 2) (1 / 4) (1 / 2 ^ 54) := by
    refine ⟨fw, rw1.trans ?_, by rw [abs_of_nonneg s0]; exact s1⟩
    have c : (1 : ℝ) / 4 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [s1, c]
  have pw : |val (A * A)| ≤ a ^ 2 * (1 + 1 / 2 ^ 52) := by
    have k := abs_sub_abs_le_abs_sub (val (A * A)) (a ^ 2)
    rw [abs_of_nonneg s0] at k
    linarith only [k, rw1, t200, s0]
  obtain ⟨fw2, vw2⟩ := mul_ok fw fw (by
    refine (pm pw pw).trans (le_trans ?_ (show (1 : ℝ) ≤ 2 ^ 64 by norm_num))
    have := mul_le_mul_of_nonneg_right s1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by positivity)
    exact (mul_le_mul this this (by positivity) (by positivity)).trans (by norm_num))
  have rw2 := rn_err (val (A * A) * val (A * A))
  rw [← vw2] at rw2
  have b4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
  have t200b : (1 : ℝ) / 2 ^ 200 ≤ a ^ 4 / 2 ^ 96 := by
    have := mul_le_mul_of_nonneg_right bl (show (0 : ℝ) ≤ 1 / 2 ^ 96 by positivity)
    refine le_trans (by norm_num) (this.trans_eq (by ring))
  have ww : |val (A * A) * val (A * A) - a ^ 4| ≤ a ^ 4 * (2001 / 1000 / 2 ^ 53) := by
    have d : |val (A * A) - a ^ 2| ≤ a ^ 2 * (10001 / 10000 / 2 ^ 53) := by
      linarith only [rw1, t200, s0]
    have s : |val (A * A) + a ^ 2| ≤ a ^ 2 * (2 + 1 / 2 ^ 52) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg s0]; linarith only [pw]
    rw [show val (A * A) * val (A * A) - a ^ 4 = (val (A * A) - a ^ 2) * (val (A * A) + a ^ 2) by ring]
    refine (pm d s).trans ?_
    rw [show a ^ 2 * (10001 / 10000 / 2 ^ 53) * (a ^ 2 * (2 + 1 / 2 ^ 52)) =
      a ^ 4 * (10001 / 10000 / 2 ^ 53 * (2 + 1 / 2 ^ 52)) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) b0
  have ww2 : |val (A * A * (A * A)) - a ^ 4| ≤ a ^ 4 * (3002 / 1000 / 2 ^ 53) := by
    have k : |val (A * A) * val (A * A)| ≤ a ^ 4 * (1 + 1 / 2 ^ 50) := by
      have := abs_sub_abs_le_abs_sub (val (A * A) * val (A * A)) (a ^ 4)
      rw [abs_of_nonneg b0] at this
      linarith only [this, ww, b0]
    have := abs_sub_le (val (A * A * (A * A))) (val (A * A) * val (A * A)) (a ^ 4)
    linarith only [this, rw2, k, ww, t200b, b0]
  have nw2 : Near (A * A * (A * A)) ((a ^ 2) ^ 2) (1 / 16) (1 / 2 ^ 55) := by
    have b16 : a ^ 4 ≤ 1 / 16 := by linarith only [n3, s1]
    refine ⟨fw2, ?_, ?_⟩
    · rw [show (a ^ 2) ^ 2 = a ^ 4 by ring]
      refine ww2.trans ?_
      refine (mul_le_mul_of_nonneg_right b16 (by positivity)).trans (by norm_num)
    · rw [show (a ^ 2) ^ 2 = a ^ 4 by ring, abs_of_nonneg b0]; exact b16
  obtain ⟨fP, eP, mP⟩ := estP_spec nw nw2 s0
  set P := pv Pc (a ^ 2) with hP
  set Ph := val (estP (A * A) (A * A * (A * A))) with hPh
  set W2 := val (A * A * (A * A)) with hW2
  have pPh : |Ph| ≤ 8335 / 100000 := by
    have := abs_sub_abs_le_abs_sub Ph P
    have c : (27 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 100000 := by norm_num
    linarith only [this, eP, mP, c]
  have pW2 : |W2| ≤ a ^ 4 * (10001 / 10000) := by
    have := abs_sub_abs_le_abs_sub W2 (a ^ 4)
    rw [abs_of_nonneg b0] at this
    linarith only [this, ww2, b0]
  have mq : |W2 * Ph| ≤ a ^ 4 * (8337 / 100000) := by
    refine (pm pW2 pPh).trans ?_
    rw [show a ^ 4 * (10001 / 10000) * (8335 / 100000) = a ^ 4 * (10001 / 10000 * (8335 / 100000)) by
      ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) b0
  obtain ⟨fq, vq⟩ := mul_ok fw2 fP (mq.trans (by
    refine le_trans (mul_le_mul_of_nonneg_right (show a ^ 4 ≤ 1 by linarith only [n3, s1])
      (by positivity)) (by norm_num)))
  have rq := rn_err (W2 * Ph)
  rw [← vq] at rq
  set q := val (A * A * (A * A) * estP (A * A) (A * A * (A * A))) with hq
  have eq1 : |q - a ^ 4 * P| ≤ a ^ 4 * (62 / 100 / 2 ^ 53) := by
    have d1 : |(W2 - a ^ 4) * Ph| ≤ a ^ 4 * (3002 / 1000 / 2 ^ 53) * (8335 / 100000) := pm ww2 pPh
    have d2 : |a ^ 4 * (Ph - P)| ≤ a ^ 4 * (27 / 100 / 2 ^ 53) :=
      pm (le_of_eq (abs_of_nonneg b0)) eP
    have x1 := abs_le.1 d1
    have x2 := abs_le.1 d2
    have x3 := abs_le.1 rq
    have x4 : |W2 * Ph| / 2 ^ 53 ≤ a ^ 4 * (8337 / 100000 / 2 ^ 53) := by linarith only [mq]
    have e : W2 * Ph - a ^ 4 * P = (W2 - a ^ 4) * Ph + a ^ 4 * (Ph - P) := by ring
    rw [abs_le]
    constructor <;> linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4, t200b, b0, e]
  have qb : |q| ≤ a ^ 4 * (8335 / 100000) := by
    have := abs_sub_abs_le_abs_sub q (a ^ 4 * P)
    linarith only [this, eq1, n2, b0]
  -- the two additions
  have Eb : |E| ≤ a ^ 2 / 2 ^ 24 := by
    have := abs_sub_abs_le_abs_sub E ((a - h) * (a + h) / 2)
    linarith only [this, ee, eb, s0]
  have s1b : |E + q| ≤ a ^ 2 * (20838 / 1000000 + 1 / 2 ^ 24) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [Eb, qb.trans (mul_le_mul_of_nonneg_right n3 (by norm_num : (0 : ℝ) ≤ 8335 / 100000)), s0]
  obtain ⟨ft, vt⟩ := add_ok f6 fq (by
    rw [← hE, ← hq]
    exact s1b.trans (le_trans (mul_le_mul_of_nonneg_right s1 (by positivity)) (by norm_num)))
  rw [← hE, ← hq] at vt
  have rt := rn_err (E + q)
  rw [← vt] at rt
  set t := val ((A - H) * (A + H) * d64 wHalf64 + A * A * (A * A) * estP (A * A) (A * A * (A * A)))
    with ht
  have tb : |t| ≤ a ^ 2 * (3 / 100) := by
    have := abs_sub_abs_le_abs_sub t (E + q)
    linarith only [this, rt, s1b, t200, s0]
  have hb : |h * h / 2| ≤ a ^ 2 / 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg h00.le h00.le) (by norm_num))]
    linarith only [hh1]
  obtain ⟨fy, vy⟩ := add_ok f2 ft (by
    rw [v2, ← ht]
    refine (abs_add_le _ _).trans (le_trans (add_le_add hb tb) ?_)
    refine le_trans ?_ (show (1 : ℝ) ≤ 2 ^ 64 by norm_num)
    linarith only [s1])
  rw [v2, ← ht] at vy
  refine ⟨fy, ?_⟩
  rw [vy]
  refine Mathri.Log1p.rn_faith ?_
  have L0 : a ^ 2 * (479 / 1000) ≤ logcosh a := by linarith only [n4, n3, s0]
  rw [abs_of_nonneg (le_trans (mul_nonneg s0 (by norm_num)) L0)]
  have e0 : h * h / 2 + (a - h) * (a + h) / 2 = a ^ 2 / 2 := by ring
  have x1 := abs_le.1 rt
  have x2 := abs_le.1 ee
  have x3 := abs_le.1 eq1
  have x4 := abs_le.1 n1
  have x5 : |E + q| / 2 ^ 53 ≤ a ^ 2 * ((20838 / 1000000 + 1 / 2 ^ 24) / 2 ^ 53) := by
    linarith only [s1b]
  have x6 : a ^ 4 * (62 / 100 / 2 ^ 53) ≤ a ^ 2 * (155 / 1000 / 2 ^ 53) := by linarith only [n3]
  rw [abs_le]
  constructor <;>
    linarith only [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2, x5, x6, t200, s0, L0, e0]

end Mathri.Special.Logcosh.F64
