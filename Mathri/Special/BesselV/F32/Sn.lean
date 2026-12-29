/-
The sine of `I_v` for `v < 0` and the sign bit (`fl_ok`, `sn_ok`): `r = a - n` is exact, `2/π·sin(πa) = (-1)^n·2/π·sin(πr)`.
-/
module

public import Mathri.Special.BesselV.F32.Prog
public import Mathri.Special.BesselN.F32.OscRel
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.Special.BesselV.F32.SmallArg
import Mathri.Special.BesselN.F32.OscArg
import Mathri.Special.BesselN.F32.OscPoly
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Special.BesselN.F32.OscSf
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.BesselN.F32 Mathri.Special.RiemannZeta FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000

/-- The sign of `(-1)^m`, `m` a word. -/
theorem fl_eq (m v : Binary64) : flF m v = if ExecFloat.Binary.toNatBits m % 2 = 0 then v else -v := by
  have sh : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits m) <<< 63 = if ExecFloat.Binary.toNatBits m % 2 = 0 then 0#64 else 0x8000000000000000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    split_ifs <;> simp <;> omega
  rw [flF, fb, bt, bt, sh]
  split_ifs with h
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
  · exact sp64_xor_neg v

theorem fl_ok (m : Binary64) {v : Binary64} (fv : Fin64 v) :
    Fin64 (flF m v) ∧ val (flF m v) = (if ExecFloat.Binary.toNatBits m % 2 = 0 then 1 else -1) * val v := by
  rw [fl_eq]
  split_ifs
  · exact ⟨fv, (one_mul _).symm⟩
  · exact ⟨neg_fin fv, by rw [val_neg fv, neg_one_mul]⟩

theorem sin_half (a : ℝ) (k : ℤ) : Real.sin (Real.pi * a) = (if k % 2 = 0 then 1 else -1) * Real.sin (Real.pi * (a - k)) := by
  obtain ⟨j, h⟩ : ∃ j : ℤ, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rcases h with rfl | rfl
  · rw [ite_eq_left (by omega), one_mul, show Real.pi * a = Real.pi * (a - (2 * j : ℤ)) + j * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
  · rw [ite_eq_right (by omega), show Real.pi * a = Real.pi * (a - (2 * j + 1 : ℤ)) + Real.pi + j * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    ring

private theorem si_l1 : wordsOK 120 OscData.siW (OscData.siW.map (wz 120)) = true ∧ dl (OscData.siW.map (wz 120)) ≤ 2 ^ 130 := by decide +kernel

/-- The polynomial in the rounded square. -/
private theorem po_ok (fma : Bool) {z : Binary64} (fz : Fin64 z) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) (hz : |val z - t| ≤ 1 / 2 ^ 54) :
    Fin64 (poF fma 3 OscData.siW z) ∧ |val (poF fma 3 OscData.siW z) - pvF (fls OscData.siW) t| ≤ 12 / 10 ^ 12 := by
  have z1 : |val z| ≤ 1 := by
    rw [abs_le] at hz ⊢; norm_num at hz ⊢; constructor <;> linarith only [hz.1, hz.2, t0, t1]
  obtain ⟨f, e⟩ := est5 fma fz z1 (k := 3) (by norm_num) si_fin.1 (by decide) (si_fin.2.trans (by norm_num))
  obtain ⟨-, w, -⟩ := wordsOK_spec si_l1.1
  have d := (dl_spec (OscData.siW.map (wz 120)) z1 (abs_le.2 ⟨by linarith only [t0], by linarith only [t1]⟩ : |t| ≤ 1)).trans
    (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
  rw [← w, ← w, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at d
  have h2 : ((dl (OscData.siW.map (wz 120)) : ℕ) : ℝ) ≤ 2 ^ 130 := by exact_mod_cast si_l1.2
  have n9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := i2_le (by norm_num)
  have e := e.trans (add_le_add_right n9 _)
  generalize ((dl (OscData.siW.map (wz 120)) : ℕ) : ℝ) = D at *
  have a := mul_le_mul_of_nonneg_left si_fin.2 (by positivity : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) / 2 ^ 48)
  refine ⟨f, ?_⟩
  have t := abs_sub_le (val (est .nearest fma (pw5 z) 3 (fls OscData.siW))) (pvF (fls OscData.siW) (val z)) (pvF (fls OscData.siW) t)
  change |val (est .nearest fma (pw5 z) 3 (fls OscData.siW)) - _| ≤ _
  push_cast at a e
  norm_num at d h2 a e t ⊢; linarith only [d, h2, a, e, t]

private theorem w2pi : Fin64 (f64w 0x3fe45f306dc9c883) ∧ Rl (val (f64w 0x3fe45f306dc9c883)) (2 / Real.pi) 1 := by
  have := w_kap false
  rw [ite_eq_right (by decide), kap, ite_eq_right (by decide)] at this
  exact this

/-- `2/π·sin(πr)`. -/
theorem snF_ok (fma : Bool) {r : Binary64} (fr : Fin64 r) (r1 : |val r| ≤ 1 / 2) (r0 : 1 / 2 ^ 150 ≤ |val r|) :
    Fin64 (snF fma r) ∧ |val (snF fma r) - 2 / Real.pi * Real.sin (Real.pi * val r)| ≤ 4 / 10 ^ 11 * |2 / Real.pi * Real.sin (Real.pi * val r)| ∧
      2 / 2 ^ 150 ≤ |Real.sin (Real.pi * val r)| ∧ 2 * |val r| ≤ |Real.sin (Real.pi * val r)| := by
  have pp := Real.pi_pos
  have p3 := Real.pi_gt_three
  have q1 : val r ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) r1 2).trans (by norm_num)
  have i10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 150) := by rw [div_mul_div_comm, one_mul, ← pow_add]; exact i2_le (by norm_num)
  have i15 : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
  have m2 : |val r * val r| ≤ 1 / 4 := by rw [← sq, abs_of_nonneg (sq_nonneg _)]; exact q1
  obtain ⟨f1, e1⟩ := mulA fr fr (m2.trans (le_trans (by norm_num) (p2_le (by norm_num : 0 ≤ 900))))
  obtain ⟨f2, e2⟩ := po_ok fma f1 (sq_nonneg (val r)) q1 (by rw [sq]; norm_num [-abs_mul] at e1 m2 i10 ⊢; linarith only [e1, m2, i10])
  have ni := si_near r1
  have j := Real.mul_abs_le_abs_sin (x := Real.pi * val r) (by rw [abs_mul, abs_of_pos pp]; linarith only [mul_le_mul_of_nonneg_left r1 pp.le])
  rw [abs_mul, abs_of_pos pp, show 2 / Real.pi * (Real.pi * |val r|) = 2 * |val r| by field_simp] at j
  have s1 := Real.abs_sin_le_one (Real.pi * val r)
  set S := Real.sin (Real.pi * val r)
  set P := val (poF fma 3 OscData.siW (r * r))
  have g1 : |val r * P - S| ≤ 34 / 10 ^ 12 * |S| := by
    have m := mul_le_mul_of_nonneg_left e2 (abs_nonneg (val r))
    rw [← abs_mul] at m
    have t := abs_add_le (val r * (P - pvF (fls OscData.siW) (val r ^ 2))) (val r * pvF (fls OscData.siW) (val r ^ 2) - S)
    rw [show val r * (P - pvF (fls OscData.siW) (val r ^ 2)) + (val r * pvF (fls OscData.siW) (val r ^ 2) - S) = val r * P - S by ring] at t
    linarith only [t, m, ni, j, abs_nonneg (val r)]
  have g2 : |val r * P| ≤ 2 * |S| := by
    have := abs_sub_abs_le_abs_sub (val r * P) S
    linarith only [this, g1, abs_nonneg S]
  obtain ⟨f3, e3⟩ := mulA fr f2 (g2.trans (le_trans (by linarith only [s1]) (p2_le (by norm_num : 1 ≤ 900))))
  have g3 : |val (r * poF fma 3 OscData.siW (r * r)) - S| ≤ 35 / 10 ^ 12 * |S| + 0 := by
    have t := abs_sub_le (val (r * poF fma 3 OscData.siW (r * r))) (val r * P) S
    linarith only [t, e3, g1, g2, i10, r0, j]
  obtain ⟨fw, ew⟩ := w2pi
  have b0 : 0 < 2 / Real.pi := div_pos two_pos pp
  have b1 : 2 / Real.pi ≤ 1 := by rw [div_le_one pp]; linarith only [p3]
  have b2 : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ two_pos pp]; linarith only [Real.pi_lt_four]
  have g4 := mulE g3 (by rw [add_zero]; exact ew) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) s1 (by rw [abs_of_pos b0]; exact b1) le_rfl
  rw [mul_zero, add_zero, ← abs_mul, mul_comm S] at g4
  set T := 2 / Real.pi * S
  have T1 : 1 / 2 * |S| ≤ |T| := by rw [abs_mul, abs_of_pos b0]; exact mul_le_mul_of_nonneg_right b2 (abs_nonneg S)
  have T2 : |T| ≤ 1 := by rw [abs_mul, abs_of_pos b0]; linarith only [mul_le_mul b1 s1 (abs_nonneg _) zero_le_one]
  have g5 : |val (r * poF fma 3 OscData.siW (r * r)) * val (f64w 0x3fe45f306dc9c883)| ≤ 2 * |T| := by
    have := abs_sub_abs_le_abs_sub (val (r * poF fma 3 OscData.siW (r * r)) * val (f64w 0x3fe45f306dc9c883)) T
    linarith only [this, g4, abs_nonneg T]
  obtain ⟨f5, e5⟩ := mulA f3 fw (g5.trans (le_trans (by linarith only [T2]) (p2_le (by norm_num : 1 ≤ 900))))
  refine ⟨f5, ?_, by linarith only [j, r0], j⟩
  have t := abs_sub_le (val (snF fma r)) (val (r * poF fma 3 OscData.siW (r * r)) * val (f64w 0x3fe45f306dc9c883)) T
  change |val (snF fma r) - _| ≤ _ at e5
  linarith only [t, e5, g4, g5, i10, r0, j, T1]

/-- The nearest integer of `a`: the rest is exact and 0 only for an integer. -/
theorem near_ok {a : Binary64} (fa : Fin64 a) (h : |val a| ≤ 2 ^ 40) :
    ∃ k : ℤ, |val a - k| ≤ 1 / 2 ∧ Fin64 (frF a) ∧ val (frF a) = val a - k ∧ ExecFloat.Binary.toNatBits (mgF a) % 2 = (k % 2).toNat ∧
      (bt (frF a) <<< 1 = 0#64 ↔ val a = k) := by
  obtain ⟨k, k1, f, v, b⟩ := half_ok fa h
  refine ⟨k, k1, f, v, b, ?_⟩
  rw [bt_zero (show Fin64 (frF a) from f)]
  change val (a - _) = 0 ↔ _
  rw [v, sub_eq_zero]

end Mathri.Special.BesselV.F32
