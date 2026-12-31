/-
The arm of the binary64 `invgd` below `0.79` (`Mathri.Special.Invgd.F64.smallF`) is faithful: the sum `a + T`,
`T ≈ a³·P(a²)`, is rounded once, `T` is within `0.45·2^-53` of `a³P(a²)` and `asinh(tan a) ≥ 1/2` from `1/2` on;
below `1/2` the errors are relative to `a`.
-/
module

public import Mathri.Special.Invgd.F64.Fn
public import Mathri.Special.Invgd.F64.Poly
public import Mathri.Special.Logcosh.F64.Err
import Mathri.Log1p.F64.P0.Spec
import Mathri.F64.Tight
import Mathlib.Tactic.Linarith

import all Mathri.Special.Logcosh.F64.Err

@[expose] public section

namespace Mathri.Special.Invgd.F64

open Mathri.F64 Mathri.Atan Mathri.Real Mathri.Special.Logcosh.F64 Mathri.Log1p FloatLib.Floats
open Mathri.Special.Invgd (invgd)
open FloatLib.Floats.Formats.BinaryInterchange Mathri.Real.Cheb

variable {fu : Bool}

theorem rn_abs_le (y : ℝ) : |Model.roundAt fmt y - y| ≤ |y| := by
  simpa using round_nearest onGrid_zero y

theorem rn_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ Model.roundAt fmt y := rn_ge onGrid_zero h

theorem grid_pow (k : ℕ) (hk : k ≤ 1074) : OnGrid (1 / 2 ^ k) := onGrid_pow k hk

theorem grid58 : OnGrid (5 / 8) := by
  have := onGrid_of_int_le 5 (-3) (by norm_num) (by norm_num)
  rw [show ((5 : ℤ) : ℝ) * 2 ^ (-3 : ℤ) = 5 / 8 by norm_num] at this
  exact this

theorem word_val {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q :=
  of_decodes h

theorem v_half : Fin64 (d64 wHalfI) ∧ val (d64 wHalfI) = 1 / 2 := by
  have := word_val (w := wHalfI) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem v_one : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := word_val (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## The arm below `0.79` -/

/-- `P` with the doubles of the program, and without its first coefficient. -/
def Pt : List ℚ := [Data.pd1, Data.pd2, Data.pd3, Data.pd4, Data.pd5, Data.pd6, Data.pd7, Data.pd8,
  Data.pd9, Data.pd10, Data.pd11, Data.pd12, Data.pd13, Data.pd14, Data.pd15]

private theorem Pc_lip : plip Pc (5 / 8) ≤ 64 / 1000 := by decide +kernel

private theorem Pc_abs : pabs Pc (5 / 8) ≤ 1999 / 10000 := by decide +kernel

private theorem Pd_Pc : pabs (psub (Data.pd0 :: Pt) Pc) (5 / 8) ≤ 1 / 10 / 2 ^ 53 := by decide +kernel

private theorem Pt_abs : pabs Pt (5 / 8) ≤ 55 / 1000 := by decide +kernel

private theorem pd0_le : |(Data.pd0 : ℝ)| ≤ 1667 / 10000 := by
  norm_num [Data.pd0, abs_of_nonneg]

private theorem cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

/-- A step `maF`: the bound of the two rounded operations holds for the fused one too. -/
theorem near_ma {a z b : Binary64} {va vz vb Ma Mz Mb ea ez eb : ℝ} (ha : Near a va Ma ea)
    (hz : Near z vz Mz ez) (hb : Near b vb Mb eb) (hMz : Mz + ez ≤ 2 ^ 32) (hMb : Mb + eb ≤ 2 ^ 32)
    (hM : Ma + ea + (Mz * Mb +
      (ez * Mb + (Mz * eb + ez * eb) + (Mz * Mb + (ez * Mb + (Mz * eb + ez * eb))) / 2 ^ 53 +
        1 / 2 ^ 200)) ≤ 2 ^ 32) :
    Near (maF fu z b a) (va + vz * vb) (Ma + Mz * Mb)
      (ea + (ez * Mb + (Mz * eb + ez * eb) + (Mz * Mb + (ez * Mb + (Mz * eb + ez * eb))) / 2 ^ 53 +
        1 / 2 ^ 200) + (Ma + Mz * Mb + (ea + (ez * Mb + (Mz * eb + ez * eb) +
        (Mz * Mb + (ez * Mb + (Mz * eb + ez * eb))) / 2 ^ 53 + 1 / 2 ^ 200))) / 2 ^ 53 +
        1 / 2 ^ 200) := by
  have hm := near_mul hz hb hMz hMb
  have hs := near_add ha hm hM
  cases fu
  · exact hs
  obtain ⟨fa, h1, h2⟩ := ha
  obtain ⟨fz, h3, h4⟩ := hz
  obtain ⟨fb, h5, h6⟩ := hb
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans h1
  have ez0 : 0 ≤ ez := (abs_nonneg _).trans h3
  have eb0 : 0 ≤ eb := (abs_nonneg _).trans h5
  have Ma0 : 0 ≤ Ma := (abs_nonneg _).trans h2
  have Mz0 : 0 ≤ Mz := (abs_nonneg _).trans h4
  have Mb0 : 0 ≤ Mb := (abs_nonneg _).trans h6
  set E := ez * Mb + (Mz * eb + ez * eb) with hE
  have E0 : 0 ≤ E := by positivity
  have hp : |val z * val b - vz * vb| ≤ E := by
    rw [show val z * val b - vz * vb = (val z - vz) * vb + (vz * (val b - vb) +
      (val z - vz) * (val b - vb)) by ring]
    refine (abs_add_le _ _).trans (add_le_add (pm h3 h6) ?_)
    exact (abs_add_le _ _).trans (add_le_add (pm h4 h5) (pm h3 h5))
  have hx : |val z * val b + val a - (va + vz * vb)| ≤ ea + E := by
    rw [show val z * val b + val a - (va + vz * vb) = (val a - va) + (val z * val b - vz * vb) by
      ring]
    exact (abs_add_le _ _).trans (add_le_add h1 hp)
  have hv : |va + vz * vb| ≤ Ma + Mz * Mb := (abs_add_le _ _).trans (add_le_add h2 (pm h4 h6))
  have P0 : 0 ≤ Mz * Mb := mul_nonneg Mz0 Mb0
  have q0 : (0 : ℝ) ≤ (Mz * Mb + E) / 2 ^ 53 + 1 / 2 ^ 200 := by positivity
  have big : |val z * val b + val a| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val z * val b + val a) (va + vz * vb)
    have k : |val z * val b + val a| ≤ 2 ^ 32 := by
      linarith only [this, hx, hv, hM, q0]
    refine k.trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hf : Fin64 (maF true z b a) := fma_fin fz fb fa big
  refine ⟨hf, ?_, hv⟩
  have e : val (maF true z b a) = Model.roundAt fmt (val z * val b + val a) := fma_val hf
  rw [e]
  refine (near_rn hv hx).trans ?_
  have q1 : (Ma + Mz * Mb + (ea + E)) / 2 ^ 53 ≤
      (Ma + Mz * Mb + (ea + (E + (Mz * Mb + E) / 2 ^ 53 + 1 / 2 ^ 200))) / 2 ^ 53 :=
    div_le_div_of_nonneg_right (by linarith only [q0]) (by positivity)
  linarith only [q0, q1]

private theorem estP_spec {z z2 z4 z8 : Binary64} {s : ℝ} (hz : Near z s (5 / 8) 0)
    (hz2 : Near z2 (s ^ 2) (25 / 64) (40 / 100 / 2 ^ 53))
    (hz4 : Near z4 (s ^ 4) (16 / 100) (48 / 100 / 2 ^ 53))
    (hz8 : Near z8 (s ^ 8) (24 / 1000) (42 / 100 / 2 ^ 53)) :
    Near (estP fu z z2 z4 z8) (pv Pt s) (1 / 10) (23 / 100 / 2 ^ 53) := by
  have c : ∀ {w : ℕ} {q : ℚ} (_ : decodes w q = true) {M : ℝ}, |(q : ℝ)| ≤ M → Near (d64 w) q M 0 :=
    fun h _ hM => (near_word h).mono hM le_rfl
  have c1 := c Data.pw1_ok (M := 417 / 10000) (by norm_num [Data.pd1, abs_of_nonneg])
  have c2 := c Data.pw2_ok (M := 122 / 10000) (by norm_num [Data.pd2, abs_of_nonneg])
  have c3 := c Data.pw3_ok (M := 39 / 10000) (by norm_num [Data.pd3, abs_of_nonneg])
  have c4 := c Data.pw4_ok (M := 13 / 10000) (by norm_num [Data.pd4, abs_of_nonneg])
  have c5 := c Data.pw5_ok (M := 5 / 10000) (by norm_num [Data.pd5, abs_of_nonneg, abs_of_neg])
  have c6 := c Data.pw6_ok (M := 2 / 10000) (by norm_num [Data.pd6, abs_of_nonneg, abs_of_neg])
  have c7 := c Data.pw7_ok (M := 1 / 10000) (by norm_num [Data.pd7, abs_of_nonneg, abs_of_neg])
  have c8 := c Data.pw8_ok (M := 1 / 10000) (by norm_num [Data.pd8, abs_of_nonneg, abs_of_neg])
  have c9 := c Data.pw9_ok (M := 1 / 10000) (by norm_num [Data.pd9, abs_of_nonneg, abs_of_neg])
  have c10 := c Data.pw10_ok (M := 1 / 10000) (by norm_num [Data.pd10, abs_of_nonneg, abs_of_neg])
  have c11 := c Data.pw11_ok (M := 1 / 10000) (by norm_num [Data.pd11, abs_of_nonneg, abs_of_neg])
  have c12 := c Data.pw12_ok (M := 1 / 10000) (by norm_num [Data.pd12, abs_of_nonneg, abs_of_neg])
  have c13 := c Data.pw13_ok (M := 1 / 10000) (by norm_num [Data.pd13, abs_of_nonneg, abs_of_neg])
  have c14 := c Data.pw14_ok (M := 1 / 10000) (by norm_num [Data.pd14, abs_of_nonneg, abs_of_neg])
  have c15 := c Data.pw15_ok (M := 1 / 10000) (by norm_num [Data.pd15, abs_of_nonneg, abs_of_neg])
  have t0 := (near_ma (fu := fu) c1 hz c2 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 494 / 10000) (e' := 60 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t1 := (near_ma (fu := fu) c3 hz c4 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 48 / 10000) (e' := 6 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t2 := (near_ma (fu := fu) c5 hz c6 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 7 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t3 := (near_ma (fu := fu) c7 hz c8 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t4 := (near_ma (fu := fu) c9 hz c10 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t5 := (near_ma (fu := fu) c11 hz c12 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have t6 := (near_ma (fu := fu) c13 hz c14 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 2 / 10000) (e' := 1 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u0 := (near_ma (fu := fu) t0 hz2 t1 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 514 / 10000) (e' := 118 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u1 := (near_ma (fu := fu) t2 hz2 t3 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 9 / 10000) (e' := 3 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u2 := (near_ma (fu := fu) t4 hz2 t5 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 3 / 10000) (e' := 3 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have u3 := (near_ma (fu := fu) t6 hz2 c15 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 3 / 10000) (e' := 3 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have v0 := (near_ma (fu := fu) u0 hz4 u1 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 517 / 10000) (e' := 174 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have v1 := (near_ma (fu := fu) u2 hz4 u3 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 4 / 10000) (e' := 5 / 1000 / 2 ^ 53) (by norm_num) (by norm_num)
  have r := (near_ma (fu := fu) v0 hz8 v1 (by norm_num) (by norm_num) (by norm_num)).mono
    (M' := 1 / 10) (e' := 23 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
  have e : pv Pt s =
      ((((Data.pd1 : ℝ) + s * Data.pd2) + s ^ 2 * (Data.pd3 + s * Data.pd4)) +
          s ^ 4 * ((Data.pd5 + s * Data.pd6) + s ^ 2 * (Data.pd7 + s * Data.pd8))) +
        s ^ 8 * (((Data.pd9 + s * Data.pd10) + s ^ 2 * (Data.pd11 + s * Data.pd12)) +
          s ^ 4 * ((Data.pd13 + s * Data.pd14) + s ^ 2 * Data.pd15)) := by
    simp only [Pt, pv_cons, pv_nil]; ring
  rw [e]; exact r

/-- What the arm computes: `Z ≈ a²`, `P ≈ P(a²)`, `G ≈ a³` and `T ≈ a³P(a²)`. -/
private theorem small_parts {A : Binary64} (fa : Fin64 A) (h0 : 0 ≤ val A) (h1 : val A ≤ 79001 / 100000) :
    ∃ Z P G T : Binary64, smallF fu A = A + T ∧ T = G * P ∧ G = A * Z ∧
      Fin64 T ∧ Fin64 G ∧ Fin64 P ∧
      val Z = Model.roundAt fmt (val A * val A) ∧ val G = Model.roundAt fmt (val A * val Z) ∧
      val T = Model.roundAt fmt (val G * val P) ∧ 0 ≤ val Z ∧ val Z ≤ 5 / 8 ∧
      0 ≤ val P ∧ val P ≤ 1 / 5 ∧
      |val P - pv Pc (val Z)| ≤ 42 / 100 / 2 ^ 53 ∧ 1 / 6 - 1 / 2 ^ 20 ≤ val P := by
  set a := val A with ha
  have s1 : a * a ≤ 5 / 8 := by
    have := mul_le_mul h1 h1 h0 (by norm_num); linarith only [this]
  have s0 : 0 ≤ a * a := mul_self_nonneg _
  obtain ⟨fz, vz⟩ := mul_ok fa fa (by
    rw [← ha, abs_of_nonneg s0]; exact s1.trans (by norm_num))
  rw [← ha] at vz
  set Z := A * A with hZ
  set s := val Z with hs
  have z0 : 0 ≤ s := by rw [vz]; exact rn_nonneg s0
  have z1 : s ≤ 5 / 8 := by rw [vz]; exact rn_le grid58 s1
  have nz : Near Z s (5 / 8) 0 := ⟨fz, by rw [← hs, sub_self, abs_zero], by rw [abs_of_nonneg z0]; exact z1⟩
  have n2 : Near (Z * Z) (s ^ 2) (25 / 64) (40 / 100 / 2 ^ 53) := by
    rw [pow_two]
    exact (near_mul nz nz (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have n4 : Near (Z * Z * (Z * Z)) (s ^ 4) (16 / 100) (48 / 100 / 2 ^ 53) := by
    rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
    exact (near_mul n2 n2 (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have n8 : Near (Z * Z * (Z * Z) * (Z * Z * (Z * Z))) (s ^ 8) (27 / 1000) (42 / 100 / 2 ^ 53) := by
    rw [show s ^ 8 = s ^ 4 * s ^ 4 by ring]
    exact (near_mul n4 n4 (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num)
  have n8' : Near (Z * Z * (Z * Z) * (Z * Z * (Z * Z))) (s ^ 8) (24 / 1000) (42 / 100 / 2 ^ 53) := by
    refine ⟨n8.1, n8.2.1, ?_⟩
    rw [abs_of_nonneg (pow_nonneg z0 8)]
    exact (pow_le_pow_left₀ z0 z1 8).trans (by norm_num)
  have E := estP_spec (fu := fu) nz n2 n4 n8'
  set R := estP fu Z (Z * Z) (Z * Z * (Z * Z)) (Z * Z * (Z * Z) * (Z * Z * (Z * Z))) with hR
  obtain ⟨fr, er, -⟩ := E
  have hsabs : |s| ≤ ((5 / 8 : ℚ) : ℝ) := by rw [abs_of_nonneg z0]; push_cast; exact z1
  have pt := (abs_pv_le hsabs Pt).trans (cast_le Pt_abs)
  push_cast at pt
  have rb : |val R| ≤ 56 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val R) (pv Pt s)
    have n : (23 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 1000 := by norm_num
    linarith only [this, er, pt, n]
  have zr : |s * val R| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg z0]
    exact (mul_le_mul z1 rb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨ft, vt⟩ := mul_ok fz fr (by rw [← hs]; exact zr.trans (by norm_num))
  rw [← hs] at vt
  have et : |val (Z * R) - s * val R| ≤ 2 ^ (-58 : ℤ) := by
    rw [vt]; exact rn_half (-4) (by norm_num) (zr.trans_eq (by norm_num))
  rw [show (2 : ℝ) ^ (-58 : ℤ) = 1 / 2 ^ 58 by norm_num] at et
  obtain ⟨f0, v0⟩ := word_val Data.pw0_ok
  have d0 := pd0_le
  have tb : |val (Z * R)| ≤ 1 / 16 := by
    rw [vt]
    have g : OnGrid (1 / 16) := by
      have := grid_pow 4 (by norm_num); norm_num at this ⊢; exact this
    rw [abs_le]; exact ⟨rn_ge (onGrid_neg g) (abs_le.1 zr).1, rn_le g (abs_le.1 zr).2⟩
  have sum : |val (d64 Data.pw0) + val (Z * R)| ≤ 1 / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [v0]; linarith only [d0, tb]
  obtain ⟨fp, vp⟩ := add_ok f0 ft (sum.trans (by norm_num))
  set P := d64 Data.pw0 + Z * R with hP
  have ep : |val P - (val (d64 Data.pw0) + val (Z * R))| ≤ 2 ^ (-56 : ℤ) := by
    rw [vp]; exact rn_half (-2) (by norm_num) (sum.trans_eq (by norm_num))
  rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num, v0] at ep
  have dif := (abs_pv_le hsabs (psub (Data.pd0 :: Pt) Pc)).trans (cast_le Pd_Pc)
  rw [pv_psub, pv_cons] at dif
  push_cast at dif
  have zer : |s * (val R - pv Pt s)| ≤ 5 / 8 * (23 / 100 / 2 ^ 53) := by
    rw [abs_mul, abs_of_nonneg z0]; exact mul_le_mul z1 er (abs_nonneg _) (by norm_num)
  have err : |val P - pv Pc s| ≤ 42 / 100 / 2 ^ 53 := by
    have e : val P - pv Pc s = (val P - (Data.pd0 + val (Z * R))) + (val (Z * R) - s * val R) +
        s * (val R - pv Pt s) + (Data.pd0 + s * pv Pt s - pv Pc s) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ep et)) zer)) dif) ?_)
    norm_num
  have pc0 : |pv Pc s - (Data.pq0 : ℝ)| ≤ 5 / 8 * (64 / 1000) := by
    have h := abs_pv_sub_le (R := 5 / 8) (x := s) (y := 0) hsabs (by norm_num) Pc
    have l := cast_le Pc_lip
    push_cast at l
    rw [show pv Pc 0 = (Data.pq0 : ℝ) by simp [Pc], sub_zero, abs_of_nonneg z0] at h
    exact h.trans ((mul_le_mul l z1 z0 (by norm_num)).trans_eq (by ring))
  have pup := (abs_pv_le hsabs Pc).trans (cast_le Pc_abs)
  push_cast at pup
  have plo : 1 / 6 - 1 / 2 ^ 20 ≤ val P := by
    have tnn : -(1 / 2 ^ 57 : ℝ) ≤ val (Z * R) - s * (val R - pv Pt s) - s * pv Pt s := by
      have := (abs_le.1 et).1
      have n : (1 : ℝ) / 2 ^ 58 ≤ 1 / 2 ^ 57 := by norm_num
      linarith only [this, n]
    have pos : 0 ≤ pv Pt s := by
      have c : ∀ x ∈ Pt, 0 ≤ x ∨ True := fun _ _ => Or.inr trivial
      have := (abs_le.1 ((abs_pv_sub_le (R := 5 / 8) (x := s) (y := 0) hsabs (by norm_num) Pt))).1
      have l : plip Pt (5 / 8) ≤ 2 / 100 := by decide +kernel
      have l' := cast_le l
      push_cast at l'
      have p0 : pv Pt 0 = (Data.pd1 : ℝ) := by simp [Pt]
      have d1 : 4 / 100 ≤ (Data.pd1 : ℝ) := by norm_num [Data.pd1]
      rw [p0, sub_zero, abs_of_nonneg z0] at this
      have m := mul_le_mul l' z1 z0 (by norm_num : (0 : ℝ) ≤ 2 / 100)
      linarith only [this, d1, m]
    have d00 : 1 / 6 - 1 / 2 ^ 50 ≤ (Data.pd0 : ℝ) := by norm_num [Data.pd0]
    have zs : 0 ≤ s * pv Pt s := mul_nonneg z0 pos
    have a1 := (abs_le.1 ep).1
    have a2 := (abs_le.1 zer).1
    have n : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 56 + 5 / 8 * (23 / 100 / 2 ^ 53) + 1 / 2 ^ 57 ≤ 1 / 2 ^ 20 := by
      norm_num
    linarith only [a1, a2, tnn, d00, zs, n]
  have phi : val P ≤ 1 / 5 := by
    have h := (abs_le.1 err).2
    have q := (abs_le.1 pup).2
    have n : (1999 : ℝ) / 10000 + 42 / 100 / 2 ^ 53 ≤ 1 / 5 := by norm_num
    linarith only [h, q, n]
  have p0 : 0 ≤ val P := le_trans (by norm_num) plo
  have az0 : 0 ≤ a * s := mul_nonneg h0 z0
  have az1 : a * s ≤ 1 / 2 := (mul_le_mul h1 z1 z0 (by norm_num)).trans (by norm_num)
  obtain ⟨fg, vg⟩ := mul_ok fa fz (by rw [← ha, ← hs, abs_of_nonneg az0]; exact az1.trans (by norm_num))
  rw [← ha, ← hs] at vg
  have g0 : 0 ≤ val (A * Z) := by rw [vg]; exact rn_nonneg az0
  have g1 : val (A * Z) ≤ 1 / 2 := by
    rw [vg]
    have g : OnGrid (1 / 2) := by
      have := grid_pow 1 (by norm_num); norm_num at this ⊢; exact this
    exact rn_le g az1
  have gp : |val (A * Z) * val P| ≤ 1 / 8 := by
    rw [abs_of_nonneg (mul_nonneg g0 p0)]
    exact (mul_le_mul g1 phi p0 (by norm_num)).trans (by norm_num)
  obtain ⟨fT, vT⟩ := mul_ok fg fp (gp.trans (by norm_num))
  exact ⟨Z, P, A * Z, A * Z * P, rfl, rfl, rfl, fT, fg, fp, vz, vg, vT, z0, z1, p0, phi, err, plo⟩

/-- **The arm below `0.79` is faithful.** -/
theorem small_spec {A : Binary64} (fa : Fin64 A) (h0 : 0 ≤ val A) (h1 : val A ≤ 79001 / 100000) :
    Fin64 (smallF fu A) ∧ |val (smallF fu A) - invgd (val A)| ≤ ulp (invgd (val A)) := by
  obtain ⟨Z, P, G, T, e, eT, eG, fT, fG, fP, vz, vg, vT, z0, z1, p0, p1, err, -⟩ := small_parts fa h0 h1
  set a := val A with ha
  have h2 : a ≤ 1581 / 2000 := h1.trans (by norm_num)
  have ap := approx h0 h2
  have fa0 := le_invgd h0 h2
  have ga0 : 0 ≤ val G := by rw [vg]; exact rn_nonneg (mul_nonneg h0 z0)
  have t0 : 0 ≤ val T := by rw [vT]; exact rn_nonneg (mul_nonneg ga0 p0)
  have gb := rn_abs_le (val G * val P)
  rw [← vT, abs_of_nonneg (mul_nonneg ga0 p0), abs_le] at gb
  have gp : val G * val P ≤ val G * (1 / 5) := mul_le_mul_of_nonneg_left p1 ga0
  have hsum : |a + val T| ≤ 2 ^ 64 := by
    have zz := rn_abs_le (a * val Z)
    have az : a * val Z ≤ 79001 / 100000 * (5 / 8) := mul_le_mul h1 z1 z0 (by norm_num)
    rw [← vg, abs_of_nonneg (mul_nonneg h0 z0), abs_le] at zz
    rw [abs_of_nonneg (add_nonneg h0 t0)]
    refine le_trans ?_ (show (4 : ℝ) ≤ 2 ^ 64 by norm_num)
    linarith only [gb.2, gp, zz.2, az, h1, ga0]
  obtain ⟨fr, vr⟩ := add_ok fa fT (by rw [← ha]; exact hsum)
  rw [← ha] at vr
  rw [e]
  refine ⟨fr, ?_⟩
  rw [vr]
  have ab := abs_le.1 ap
  by_cases hs : a < 1 / 2 ^ 30
  · have a2 : a * a ≤ 1 / 2 ^ 60 := by
      have := mul_le_mul hs.le hs.le h0 (by positivity)
      exact this.trans_eq (by norm_num)
    have zz := rn_abs_le (a * a)
    rw [← vz, abs_of_nonneg (mul_self_nonneg a), abs_le] at zz
    have zb : val Z ≤ 1 / 2 ^ 59 := by
      have n : (2 : ℝ) * (1 / 2 ^ 60) = 1 / 2 ^ 59 := by norm_num
      linarith only [zz.2, a2, n]
    have gz := rn_abs_le (a * val Z)
    rw [← vg, abs_of_nonneg (mul_nonneg h0 z0), abs_le] at gz
    have az : a * val Z ≤ a * (1 / 2 ^ 59) := mul_le_mul_of_nonneg_left zb h0
    have tb : val T ≤ a / 2 ^ 56 := by
      have n : (4 : ℝ) / 5 * (1 / 2 ^ 59) ≤ 1 / 2 ^ 56 := by norm_num
      have := mul_le_mul_of_nonneg_left n h0
      linarith only [gb.2, gp, gz.2, az, this]
    have pc := (abs_pv_le (r := 5 / 8) (s := a ^ 2) (by
      rw [abs_of_nonneg (sq_nonneg a), pow_two]; push_cast; exact a2.trans (by norm_num)) Pc).trans
      (cast_le Pc_abs)
    push_cast at pc
    have pc' := abs_le.1 pc
    have a3 : a ^ 3 ≤ a * (1 / 2 ^ 60) := by
      rw [show a ^ 3 = a * (a * a) by ring]; exact mul_le_mul_of_nonneg_left a2 h0
    have a30 : 0 ≤ a ^ 3 := pow_nonneg h0 3
    have up : a ^ 3 * pv Pc (a ^ 2) ≤ a * (1 / 2 ^ 60) := by
      have := mul_le_mul_of_nonneg_left pc'.2 a30
      linarith only [this, a3, a30]
    refine Mathri.Log1p.rn_faith ?_
    have ff : 0 ≤ invgd a := h0.trans fa0
    rw [abs_of_nonneg ff]
    have big : a / 2 ^ 54 ≤ invgd a / 2 ^ 54 := div_le_div_of_nonneg_right fa0 (by positivity)
    have n : (1 : ℝ) / 2 ^ 60 + 1 / 2 ^ 58 ≤ 1 / 2 ^ 54 ∧ (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 54 := by
      constructor <;> norm_num
    have n1 := mul_le_mul_of_nonneg_left n.1 h0
    have n2 := mul_le_mul_of_nonneg_left n.2 h0
    rw [abs_le]; constructor <;> linarith only [ab.1, ab.2, t0, tb, fa0, up, big, n1, n2]
  push Not at hs
  -- the computed `a³P` against `a³P(a²)`
  have key : ∀ {c d g : ℝ}, |val Z - a ^ 2| ≤ c → |val G - a ^ 3| ≤ g → |val T - val G * val P| ≤ d →
      c ≤ 1 / 2 ^ 53 → a ^ 2 ≤ 5 / 8 →
      |val T - a ^ 3 * pv Pc (a ^ 2)| ≤ d + g * (1 / 5) + a ^ 3 * (42 / 100 / 2 ^ 53 + 64 / 1000 * c) := by
    intro c d g hc hg hd _ hw
    have l := abs_pv_sub_le (R := 5 / 8) (x := val Z) (y := a ^ 2)
      (by rw [abs_of_nonneg z0]; push_cast; exact z1)
      (by rw [abs_of_nonneg (sq_nonneg a)]; push_cast; exact hw) Pc
    have ll := cast_le Pc_lip
    push_cast at ll
    have l' : |pv Pc (val Z) - pv Pc (a ^ 2)| ≤ 64 / 1000 * c :=
      l.trans (mul_le_mul ll hc (abs_nonneg _) (by norm_num))
    have pe : |val P - pv Pc (a ^ 2)| ≤ 42 / 100 / 2 ^ 53 + 64 / 1000 * c :=
      (abs_sub_le _ (pv Pc (val Z)) _).trans (add_le_add err l')
    have a30 : 0 ≤ a ^ 3 := pow_nonneg h0 3
    have id : val T - a ^ 3 * pv Pc (a ^ 2) = (val T - val G * val P) + (val G - a ^ 3) * val P +
        a ^ 3 * (val P - pv Pc (a ^ 2)) := by ring
    rw [id]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg p0]
      exact mul_le_mul hg p1 p0 ((abs_nonneg _).trans hg)
    · rw [abs_mul, abs_of_nonneg a30]; exact mul_le_mul_of_nonneg_left pe a30
  have gsplit : ∀ {c d : ℝ}, |val Z - a ^ 2| ≤ c → |val G - a * val Z| ≤ d → |val G - a ^ 3| ≤ d + a * c := by
    intro c d hc hd
    have id : val G - a ^ 3 = (val G - a * val Z) + a * (val Z - a ^ 2) := by ring
    rw [id]
    refine (abs_add_le _ _).trans (add_le_add hd ?_)
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hc h0
  by_cases hh : a < 1 / 2
  · have a2 : a * a ≤ 1 / 4 := by
      have := mul_le_mul hh.le hh.le h0 (by norm_num); exact this.trans_eq (by norm_num)
    have g4 : OnGrid (1 / 4) := by
      have := grid_pow 2 (by norm_num); norm_num at this ⊢; exact this
    have zb : val Z ≤ 1 / 4 := by rw [vz]; exact rn_le g4 a2
    have tiny : (1 : ℝ) / 2 ^ 200 ≤ a * (1 / 2 ^ 170) := by
      have n : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 30 * (1 / 2 ^ 170) := by norm_num
      rw [n]; exact mul_le_mul_of_nonneg_right hs (by positivity)
    have ez : |val Z - a ^ 2| ≤ 1 / 4 / 2 ^ 53 + 1 / 2 ^ 200 := by
      rw [vz, pow_two]; refine (rn_err _).trans ?_
      rw [abs_of_nonneg (mul_self_nonneg a)]
      exact add_le_add (div_le_div_of_nonneg_right a2 (by positivity)) le_rfl
    have az : a * val Z ≤ a * (1 / 4) := mul_le_mul_of_nonneg_left zb h0
    have eg : |val G - a * val Z| ≤ a * (1 / 4) / 2 ^ 53 + 1 / 2 ^ 200 := by
      rw [vg]; refine (rn_err _).trans ?_
      rw [abs_of_nonneg (mul_nonneg h0 z0)]
      exact add_le_add (div_le_div_of_nonneg_right az (by positivity)) le_rfl
    have gub : val G ≤ a * (1 / 2) := by
      have h := rn_abs_le (a * val Z)
      rw [← vg, abs_of_nonneg (mul_nonneg h0 z0), abs_le] at h
      linarith only [h.2, az]
    have et : |val T - val G * val P| ≤ a * (1 / 10) / 2 ^ 53 + 1 / 2 ^ 200 := by
      rw [vT]; refine (rn_err _).trans ?_
      rw [abs_of_nonneg (mul_nonneg ga0 p0)]
      refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
      exact (mul_le_mul gub p1 p0 (mul_nonneg h0 (by norm_num))).trans_eq (by ring)
    have k := key ez (gsplit ez eg) et (by norm_num) (by rw [pow_two]; exact a2.trans (by norm_num))
    have a3 : a ^ 3 ≤ a * (1 / 4) := by
      rw [show a ^ 3 = a * (a * a) by ring]; exact mul_le_mul_of_nonneg_left a2 h0
    have m3 := mul_le_mul_of_nonneg_right a3 (show (0 : ℝ) ≤ 42 / 100 / 2 ^ 53 +
      64 / 1000 * (1 / 4 / 2 ^ 53 + 1 / 2 ^ 200) by positivity)
    refine Mathri.Log1p.rn_faith ?_
    have ff : 0 ≤ invgd a := h0.trans fa0
    rw [abs_of_nonneg ff]
    have big : a / 2 ^ 54 ≤ invgd a / 2 ^ 54 := div_le_div_of_nonneg_right fa0 (by positivity)
    have n : (1 : ℝ) / 10 / 2 ^ 53 + 1 / 2 ^ 170 + (1 / 4 / 2 ^ 53 + 1 / 2 ^ 170 +
        (1 / 4 / 2 ^ 53 + 1 / 2 ^ 170)) * (1 / 5) +
        1 / 4 * (42 / 100 / 2 ^ 53 + 64 / 1000 * (1 / 4 / 2 ^ 53 + 1 / 2 ^ 200)) + 1 / 2 ^ 58 ≤
        1 / 2 ^ 54 := by norm_num
    have n' := mul_le_mul_of_nonneg_left n h0
    have k' := abs_le.1 k
    rw [abs_le]; constructor <;> linarith only [k'.1, k'.2, ab.1, ab.2, m3, tiny, big, n']
  · push Not at hh
    have a2 : a * a ≤ 5 / 8 := by
      have := mul_le_mul h1 h1 h0 (by norm_num); exact this.trans (by norm_num)
    have ez : |val Z - a ^ 2| ≤ 1 / 2 ^ 54 := by
      have := rn_half (z := a * a) 0 (by norm_num) (by
        rw [abs_of_nonneg (mul_self_nonneg a), zpow_zero]; exact a2.trans (by norm_num))
      rw [← vz, ← pow_two] at this
      exact this.trans_eq (by norm_num)
    have az : a * val Z ≤ 1 / 2 := (mul_le_mul h1 z1 z0 (by norm_num)).trans (by norm_num)
    have eg : |val G - a * val Z| ≤ 1 / 2 ^ 55 := by
      have := rn_half (z := a * val Z) (-1) (by norm_num) (by
        rw [abs_of_nonneg (mul_nonneg h0 z0)]; exact az.trans (by norm_num))
      rw [← vg] at this
      exact this.trans_eq (by norm_num)
    have gub : val G ≤ 1 / 2 := by
      rw [vg]
      have g : OnGrid (1 / 2) := by
        have := grid_pow 1 (by norm_num); norm_num at this ⊢; exact this
      exact rn_le g az
    have et : |val T - val G * val P| ≤ 1 / 2 ^ 57 := by
      have := rn_half (z := val G * val P) (-3) (by norm_num) (by
        rw [abs_of_nonneg (mul_nonneg ga0 p0)]
        exact (mul_le_mul gub p1 p0 (by norm_num)).trans (by norm_num))
      rw [← vT] at this
      exact this.trans_eq (by norm_num)
    have k := key ez (gsplit ez eg) et (by norm_num) (by rw [pow_two]; exact a2)
    have g2 : (1 : ℝ) / 2 ^ 55 + a * (1 / 2 ^ 54) ≤ 1 / 2 ^ 55 + 79001 / 100000 * (1 / 2 ^ 54) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 (by positivity))
    have a3 : a ^ 3 ≤ (79001 / 100000) ^ 3 := pow_le_pow_left₀ h0 h1 3
    have m3 := mul_le_mul_of_nonneg_right a3 (show (0 : ℝ) ≤ 42 / 100 / 2 ^ 53 +
      64 / 1000 * (1 / 2 ^ 54) by positivity)
    have n : (1 : ℝ) / 2 ^ 57 + (1 / 2 ^ 55 + 79001 / 100000 * (1 / 2 ^ 54)) * (1 / 5) +
        (79001 / 100000) ^ 3 * (42 / 100 / 2 ^ 53 + 64 / 1000 * (1 / 2 ^ 54)) +
        79001 / 100000 / 2 ^ 58 ≤ 1 / 2 ^ 54 := by norm_num
    have a58 : a / 2 ^ 58 ≤ 79001 / 100000 / 2 ^ 58 := div_le_div_of_nonneg_right h1 (by positivity)
    have u : (1 : ℝ) / 2 ^ 53 ≤ ulp (invgd a) := by
      have := ulp_ge_pow (v := invgd a) (E := -1) (by
        rw [zpow_neg_one, abs_of_nonneg (h0.trans fa0)]; exact le_trans (by norm_num) (hh.trans fa0))
      exact le_trans (le_of_eq (by norm_num)) this
    refine faithful ?_
    have half : (1 : ℝ) / 2 ^ 54 ≤ ulp (invgd a) / 2 :=
      le_trans (le_of_eq (by norm_num)) (div_le_div_of_nonneg_right u (by norm_num))
    refine le_trans ?_ half
    have k' := abs_le.1 k
    rw [abs_le]; constructor <;> linarith only [k'.1, k'.2, ab.1, ab.2, m3, g2, a58, n]

end Mathri.Special.Invgd.F64
